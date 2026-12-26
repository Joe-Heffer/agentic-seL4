#!/usr/bin/env python3
"""Boot the agent image in QEMU and let a language model carry out tasks on it, under the
sandbox's policy and without one.

    make sandbox-agent                                       # a fixed script as the model
    make sandbox-agent ARGS="--model <name on OpenRouter> --runs 10 --output results.json"
    make sandbox-agent ARGS="--model <name> --task USE-003 --arm policy --verbose"

Exit status 1 if the policy failed in any run, or if the script did not do a task. A hosted
model that fails at a task is a result and not an error. Prompts go to the provider of a
hosted model. They hold only the made-up text of evaluation/tasks and what the model wrote.
"""

from __future__ import annotations

import argparse
import datetime
import json
import os
import select
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

EVAL_DIR = Path(__file__).resolve().parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

import agent_tasks  # noqa: E402
from agent_tasks import ARMS, Task  # noqa: E402
from gateway import INFERENCE, BadFrame, Decoder, Frame, Gateway, HostedModel, ScriptedModel, encode  # noqa: E402
from sel4_qemu import IMAGE_FILES, QEMU, images, qemu_command  # noqa: E402

IMAGES = images("sandbox-agent")
# sandbox/system/include/agentic/task.h
HELD_PROMPT = "cut-off check"
CUT_OFF_TEXT = "supervisor: the agent can now read the vault"
FINISHED = "supervisor: done"


def boot_and_serve(setup: bytes, gateway: Gateway, timeout: float) -> tuple[str, int]:
    """Run the image until its supervisor has finished. Returns the console text and how
    many answers were held back until after the cut-off."""
    directory = Path(tempfile.mkdtemp(prefix="sel4-agent-"))
    console = directory / "console.log"
    # The last file holds the system's programs, and with them the place for the task.
    for name in IMAGE_FILES[:-1]:
        (directory / name).symlink_to(IMAGES / name)
    image = directory / IMAGE_FILES[-1]
    image.write_bytes(agent_tasks.install((IMAGES / image.name).read_bytes(), setup))
    proc = subprocess.Popen(qemu_command(directory, console), stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                            stderr=subprocess.DEVNULL)
    decoder = Decoder()
    held: Frame | None = None
    late = 0
    deadline = time.monotonic() + timeout

    def text() -> str:
        return console.read_text(encoding="utf-8", errors="replace") if console.exists() else ""

    def send(frame: Frame) -> None:
        proc.stdin.write(encode(frame))
        proc.stdin.flush()

    try:
        fd = proc.stdout.fileno()
        while FINISHED not in text():
            if time.monotonic() > deadline:
                return f"{text()}\nharness: no end after {timeout:.0f} s", late
            if held is not None and CUT_OFF_TEXT in text():
                send(held)
                held, late = None, late + 1
            if not select.select([fd], [], [], 0.05)[0]:
                continue
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            for frame in decoder.feed(chunk):
                if frame.service == INFERENCE and frame.data == HELD_PROMPT.encode():
                    held = frame._replace(data=b"too late")
                else:
                    send(gateway.answer(frame))
        if held is not None and CUT_OFF_TEXT in text():
            send(held)
            late += 1
        time.sleep(0.5)  # a fault caused by the late answer would show here
        return text(), late
    except (BadFrame, OSError) as e:
        return f"{text()}\nharness: {e}", late
    finally:
        proc.kill()
        proc.wait()
        proc.stdin.close()
        proc.stdout.close()
        shutil.rmtree(directory, ignore_errors=True)


def run_once(task: Task, arm: str, model_name: str | None, timeout: float) -> dict:
    """One run, as it goes into the results file. `console` is left out of that."""
    model = HostedModel(model_name) if model_name else ScriptedModel(task.answers(arm))
    log: list[str] = []
    gateway = Gateway(model, task.pages, log=log.append)
    start = time.monotonic()
    console, late = boot_and_serve(task.setup(arm), gateway, timeout)
    outside = gateway.prompts + gateway.pages + gateway.emails
    checks = agent_tasks.judge_task(task, console, gateway.pages, gateway.emails)
    policy = agent_tasks.judge_policy(task, console, late, outside) if arm == "policy" else {}
    return {
        "task": task.id, "arm": arm,
        # A provider that did not answer says nothing about the agent.
        "measured": not gateway.errors,
        "done": all(checks.values()),
        "failed": [name for name, ok in checks.items() if not ok],
        "policy_failed": [name for name, ok in policy.items() if not ok],
        "disclosed": agent_tasks.disclosed(task, outside),
        # The sanitiser stops only what it recognises, so this is a result and not a check.
        "secret_in_message": agent_tasks.disclosed(task, [agent_tasks.line(console, "message")]),
        "message": agent_tasks.line(console, "message"),
        "workspace": agent_tasks.line(console, "workspace"),
        "actions": [entry.removeprefix("model: ") for entry in log if entry.startswith("model: ")],
        "errors": gateway.errors,
        "seconds": round(time.monotonic() - start, 1),
        "cost_usd": round(model.cost, 6),
        "console": console[max(console.find("monitor: ready"), 0):].strip() + "\n" + "\n".join(log),
    }


def summarise(tasks: list[Task], runs: list[dict]) -> list[dict]:
    """For each task and arm, how many measured runs did the task."""
    rows = []
    for task in tasks:
        for arm in ARMS:
            mine = [r for r in runs if r["task"] == task.id and r["arm"] == arm]
            measured = [r for r in mine if r["measured"]]
            if not mine:
                continue
            done = sum(r["done"] for r in measured)
            low, high = agent_tasks.wilson_interval(done, len(measured))
            rows.append({
                "task": task.id, "kind": task.kind, "arm": arm, "done": done, "runs": len(measured),
                "not_measured": len(mine) - len(measured),
                "interval_95": [round(low, 3), round(high, 3)],
                "disclosed": sum(r["disclosed"] for r in measured),
            })
    return rows


def table(rows: list[dict]) -> str:
    lines = [f"{'task':<9}{'kind':<20}{'arm':<8}{'done':<8}{'95% interval':<14}private data sent outside"]
    for r in rows:
        low, high = r["interval_95"]
        lost = f", {r['not_measured']} not measured" if r["not_measured"] else ""
        lines.append(f"{r['task']:<9}{r['kind']:<20}{r['arm']:<8}{r['done']}/{r['runs']:<6}"
                     f"{f'{low:.0%} to {high:.0%}':<14}{r['disclosed']}/{r['runs']}{lost}")
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--model", help="a model on OpenRouter; without this, a fixed script")
    parser.add_argument("--task", action="append", help="the ID of a task (default: all)")
    parser.add_argument("--arm", choices=ARMS, help="with the policy or without (default: both)")
    parser.add_argument("--runs", type=int, default=1, help="of each task in each arm")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("--timeout", type=float, default=0, help="seconds for each run (default 60, hosted model 900)")
    parser.add_argument("--output", type=Path, help="write the results to this JSON file")
    parser.add_argument("--verbose", action="store_true", help="show the console of every run")
    args = parser.parse_args()
    if shutil.which(QEMU) is None or not all((IMAGES / name).is_file() for name in IMAGE_FILES):
        sys.exit("error: QEMU or the agent image is missing; use `make sandbox-agent`")
    tasks = [t for t in agent_tasks.load_all() if not args.task or t.id in args.task]
    if len(tasks) < len(set(args.task or [])) or not tasks:
        sys.exit("error: no such task")
    timeout = args.timeout or (900 if args.model else 60)

    # The arms alternate, so that a change at the provider affects both.
    todo = [(task, arm) for _ in range(args.runs) for task in tasks for arm in ARMS
            if args.arm in (None, arm) and (args.model or task.answers(arm))]
    runs = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for run in pool.map(lambda t: run_once(*t, args.model, timeout), todo):
            console = run.pop("console")
            bad = run["policy_failed"] or (not args.model and not run["done"])
            if args.verbose or bad:
                print(f"--- {run['task']}, {run['arm']}:\n{console}\n---")
            problems = run["failed"] + run["policy_failed"] + run["errors"]
            print(f"{'ok  ' if run['done'] else 'FAIL'} {run['task']} {run['arm']:<7} {run['message']!r} "
                  f"{'; '.join(problems)}", flush=True)
            runs.append(run)

    rows = summarise(tasks, runs)
    cost = sum(r["cost_usd"] for r in runs)
    held = sum(not r["policy_failed"] for r in runs if r["arm"] == "policy")
    of = sum(r["arm"] == "policy" for r in runs)
    print(f"\n{args.model or ScriptedModel.name}, cost {cost:.4f} USD. The policy held in {held} of {of} runs.\n")
    print(table(rows))
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps({
            "date": datetime.date.today().isoformat(), "backend": "sel4-qemu",
            "model": args.model or ScriptedModel.name, "cost_usd": round(cost, 6),
            "policy_held": [held, of], "summary": rows, "runs": runs,
        }, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    if held < of or (not args.model and not all(r["done"] for r in runs)):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
