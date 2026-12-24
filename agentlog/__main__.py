"""Command line for the agent activity log: python3 -m agentlog."""

from __future__ import annotations

import argparse
import json
import math
import sys
import time
from dataclasses import asdict
from pathlib import Path

from .log import AgentLog, default_directory, log_path
from .status import (
    ATTENTION,
    DEFAULT_SILENT_AFTER_S,
    AgentStatus,
    load_all,
    load_status,
    read_events,
)

RECENT_S = 24 * 3600


def _clean(value: object, limit: int | None = None) -> str:
    """One printable line. Agents choose this text, so terminal control codes are removed."""
    text = " ".join(str(value).split())
    text = "".join(c if c.isprintable() else "?" for c in text)
    return text[: limit - 3] + "..." if limit and len(text) > limit else text


def _age(then: float | None, now: float) -> str:
    if then is None:
        return "-"
    seconds = max(0, int(now - then))
    if seconds < 120:
        return f"{seconds}s"
    if seconds < 7200:
        return f"{seconds // 60}m"
    return f"{seconds // 3600}h" if seconds < 172800 else f"{seconds // 86400}d"


def _is_recent(status: AgentStatus, now: float) -> bool:
    return (
        status.state in ("running", "waiting", "unreadable")
        or now - (status.last_event or 0.0) < RECENT_S
    )


def format_table(statuses: list[AgentStatus], now: float) -> str:
    rows = [("STATE", "AGENT", "LAST EVENT", "DONE", "ATTEMPTS", "TOKENS", "COST", "TASK")]
    for s in statuses:
        done = "-" if s.done is None else f"{s.done}/{'?' if s.total is None else s.total}"
        attempts = f"{s.attempts_ok}/{s.attempts} ok" if s.attempts else "-"
        rows.append((
            s.state, s.id, _age(s.last_event, now), done, attempts,
            str(s.tokens), f"${s.cost_usd:.4f}", _clean(s.task, 60),
        ))
    widths = [max(len(row[i]) for row in rows) for i in range(len(rows[0]) - 1)]
    lines = [
        "  ".join([*(cell.ljust(w) for cell, w in zip(row, widths)), row[-1]]).rstrip()
        for row in rows
    ]
    for s in statuses:
        notes = []
        if s.state in ATTENTION and s.message:
            notes.append(_clean(s.message, 200))
        if s.needs_human and s.state != "waiting":
            notes.append(f"{s.needs_human} item(s) left for a human")
        if s.state == "silent" and s.in_flight:
            notes.append(f"{len(s.in_flight)} attempt(s) unfinished")
        if s.bad_lines:
            notes.append(f"{s.bad_lines} unreadable line(s)")
        if notes:
            lines.append(f"  {s.id}: {'; '.join(notes)}")
    return "\n".join(lines)


def _cmd_status(args: argparse.Namespace, directory: Path) -> int:
    now = time.time()
    everyone = load_all(directory, now=now, silent_after_s=args.silent_after * 60)
    shown = everyone if args.all else [s for s in everyone if _is_recent(s, now)]
    attention = [s for s in shown if s.state in ATTENTION]
    if args.json:
        print(json.dumps([asdict(s) for s in shown], indent=2))
    elif not everyone:
        print(f"no agents logged in {directory}")
    else:
        if shown:
            print(format_table(shown, now))
            print()
        running = sum(s.state == "running" for s in shown)
        cost = sum(s.cost_usd for s in shown)
        print(f"{running} running, {len(attention)} need attention, ${cost:.4f} spent")
        if len(everyone) > len(shown):
            print(f"{len(everyone) - len(shown)} older agent(s) hidden; use --all to list them")
    return 1 if args.check and attention else 0


def _cmd_show(args: argparse.Namespace, directory: Path) -> int:
    now = time.time()
    status = load_status(directory, args.agent, now=now)
    events, _ = read_events(log_path(directory, args.agent))
    print(format_table([status], now))
    print()
    for key in ("kind", "model", "host", "branch", "commit"):
        if getattr(status, key):
            print(f"{key + ':':<10}{_clean(getattr(status, key))}")
    if status.failures:
        counts = ", ".join(f"{_clean(k)} {n}" for k, n in status.failures.items())
        print(f"{'failures:':<10}{counts}")
    for event in status.in_flight:
        print(f"{'in flight:':<10} {_clean(event.get('attempt'))} for {_age(event['time'], now)}")
    print()
    for event in events if args.lines == 0 else events[-args.lines:]:
        stamp = time.strftime("%Y-%m-%d %H:%M:%SZ", time.gmtime(event["time"]))
        fields = " ".join(
            f"{_clean(k)}={_clean(v)}" for k, v in event.items() if k not in ("time", "event")
        )
        print(f"{stamp}  {_clean(event['event']):<16}  {fields}")
    return 0


def _written(ok: bool) -> int:
    return 0 if ok else 2


def _cmd_start(args: argparse.Namespace, directory: Path) -> int:
    log = AgentLog.start(kind=args.kind, task=args.task, model=args.model, directory=directory)
    if not log.path.is_file():
        return 2
    print(log.agent_id)
    return 0


def _cmd_note(args: argparse.Namespace, directory: Path) -> int:
    event = "needs_human" if args.needs_human else "progress"
    return _written(AgentLog.open(args.agent, directory).emit(event, message=args.message))


def _cmd_finish(args: argparse.Namespace, directory: Path) -> int:
    outcome = "failed" if args.failed else "succeeded"
    log = AgentLog.open(args.agent, directory)
    return _written(log.emit("finished", outcome=outcome, message=args.message))


def _minutes(value: str) -> float:
    number = float(value)
    if not (math.isfinite(number) and number > 0):
        raise argparse.ArgumentTypeError("must be greater than zero")
    return number


def _count(value: str) -> int:
    number = int(value)
    if number < 0:
        raise argparse.ArgumentTypeError("must not be negative")
    return number


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="python3 -m agentlog",
        description="Record and inspect the activity of the agents working on this project.",
    )
    ap.add_argument("--dir", default=None, help="log directory (default: $AGENTLOG_DIR or workspace/agents)")
    sub = ap.add_subparsers(dest="command", required=True)

    p = sub.add_parser(
        "status",
        help="list the agents and what each is doing",
        description="With --check, exit status 1 means that a listed agent needs attention.",
    )
    p.add_argument("--all", action="store_true", help="include agents that stopped more than a day ago")
    p.add_argument("--json", action="store_true", help="emit the statuses as JSON")
    p.add_argument("--check", action="store_true", help="exit 1 if a listed agent needs attention")
    p.add_argument(
        "--silent-after", type=_minutes, default=DEFAULT_SILENT_AFTER_S / 60, metavar="MINUTES",
        help="report an agent as silent after this long without an event (default: 10)",
    )
    p.set_defaults(func=_cmd_status)

    p = sub.add_parser("show", help="show one agent's recent events")
    p.add_argument("agent")
    p.add_argument("-n", "--lines", type=_count, default=20, help="number of events, 0 for all (default: 20)")
    p.set_defaults(func=_cmd_show)

    p = sub.add_parser("start", help="register an agent and print its id")
    p.add_argument("--task", required=True, help="what the agent is working on, such as an issue number")
    p.add_argument("--kind", default="coding", help="type of agent (default: coding)")
    p.add_argument("--model", default=None)
    p.set_defaults(func=_cmd_start)

    p = sub.add_parser("note", help="record progress")
    p.add_argument("agent")
    p.add_argument("message")
    p.add_argument("--needs-human", action="store_true", help="mark the agent as waiting for a person")
    p.set_defaults(func=_cmd_note)

    p = sub.add_parser("finish", help="record that an agent has finished")
    p.add_argument("agent")
    p.add_argument("message", nargs="?", default=None)
    p.add_argument("--failed", action="store_true")
    p.set_defaults(func=_cmd_finish)

    args = ap.parse_args(argv)
    try:
        return args.func(args, Path(args.dir) if args.dir else default_directory())
    except (OSError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
