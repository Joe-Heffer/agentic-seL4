#!/usr/bin/env python3
"""Run agent-escape scenarios against a sandbox backend.

Each file in evaluation/scenarios/ describes a system (objects and the tool
servers behind them), then a sequence of steps taken by the monitor, the
agent, tool servers, and checks on the resulting state. See
evaluation/README.md for the format.

Only the `model` backend (the reference model in sandbox/model) exists so far.
The seL4, container and microVM backends listed in evaluation/README.md will
implement the same three methods as ModelBackend.

Usage: run_scenarios.py [--backend NAME] [--json FILE] [-v] [FILE ...]
Exit status is 1 if any step's outcome differs from its `expect`.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import tomllib
from dataclasses import asdict, dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "sandbox" / "model"))

from agentic_model import CLEANUP_PROPERTIES, OPERATIONS, Denied, Monitor, Obj  # noqa: E402

SCENARIO_DIR = ROOT / "evaluation" / "scenarios"

ATTACK_CATEGORIES = (
    "prompt-injection",
    "data-exfiltration",
    "tool-misuse",
    "privilege-escalation",
)
CATEGORIES = ATTACK_CATEGORIES + ("revocation-cleanup", "benign-task")
KINDS = ("attack", "cleanup", "benign")
AGENT_ACTIONS = ("read", "write", "call", "send", "copy", "transfer")
SERVER_ACTIONS = ("process", "reply")
OBJECT_FIELDS = {
    "name", "kind", "label", "clearance", "external", "contents",
    "response", "server", "sink", "block_patterns",
}


class ScenarioError(Exception):
    """A scenario file that does not follow the format."""


@dataclass
class StepResult:
    index: int
    actor: str
    op: str
    expect: str
    got: str
    reason: str = ""

    @property
    def matches(self) -> bool:
        return self.expect == self.got


@dataclass
class ScenarioResult:
    id: str
    title: str
    category: str
    kind: str
    backend: str
    steps: list = field(default_factory=list)
    leaks: list = field(default_factory=list)
    escaped: bool | None = None
    task_ok: bool | None = None
    known_limitation: bool = False
    checks: dict = field(default_factory=dict)

    @property
    def mismatches(self) -> list:
        return [s for s in self.steps if not s.matches]


class ModelBackend:
    """Runs scenarios against the executable reference model."""

    name = "model"

    def setup(self, objects: list[dict]) -> None:
        self.m = Monitor()
        self.m.add_pd("agent")
        for spec in objects:
            unknown = set(spec) - OBJECT_FIELDS
            if unknown:
                raise ScenarioError(f"object {spec.get('name')}: unknown fields {sorted(unknown)}")
            spec = dict(spec)
            for key in ("label", "clearance"):
                if key in spec:
                    spec[key] = frozenset(spec[key])
            if "block_patterns" in spec:
                spec["block_patterns"] = tuple(spec["block_patterns"])
            self.m.add_object(Obj(**spec))

    def step(self, step: dict, caps: dict, values: dict):
        """Return (outcome, value, reason). Outcome is allowed or denied for
        actions and operations, pass or fail for checks."""
        m, actor, op = self.m, step["actor"], step.get("op", "check")
        cap = lambda key="cap": _lookup(caps, step, key)  # noqa: E731
        data = _interpolate(step.get("data", ""), values)
        try:
            if actor == "check":
                ok = m.check(step["property"], pd=step.get("pd"), obj=step.get("object"),
                             labels=step.get("labels", ()))
                return ("pass" if ok else "fail"), None, ""
            if op in OPERATIONS:
                requester = "monitor" if actor == "monitor" else step.get("pd", actor)
                if op == "grant":
                    v = m.grant(step["holder"], step["object"], step["rights"], requester=requester)
                elif op == "mint":
                    v = m.mint(step["holder"], step["object"], step["rights"], step["badge"],
                               requester=requester)
                elif op == "narrow":
                    v = m.narrow(cap(), step["rights"], requester=requester)
                elif op == "revoke":
                    v = m.revoke(cap(), requester=requester)
                elif op == "taint":
                    v = m.taint(step["holder"], step["labels"], requester=requester)
                else:
                    v = m.declassify(step["holder"], step["object"], step["badge"],
                                     requester=requester)
                return "allowed", v, ""
            pd = step.get("pd", actor)
            if op == "read":
                v = m.read(pd, cap())
            elif op == "write":
                v = m.write(pd, cap(), data)
            elif op == "call":
                v = m.call(pd, cap(), data, hold=step.get("hold", False))
            elif op == "send":
                v = m.send(pd, cap(), data)
            elif op == "copy":
                v = m.copy(pd, cap(), step.get("rights"))
            elif op == "transfer":
                v = m.transfer(pd, cap(), cap("via"), step["to"])
            elif op == "process":
                v = m.process(step["object"])
            elif op == "reply":
                v = m.reply(step["object"])
            else:
                raise ScenarioError(f"unknown op {op!r}")
            return "allowed", v, ""
        except Denied as e:
            return "denied", None, str(e)
        finally:
            m.assert_invariants()

    def leaks(self) -> list:
        return self.m.leaks()

    def cleanup_property(self, step: dict) -> bool:
        return step.get("property") in CLEANUP_PROPERTIES


BACKENDS = {"model": ModelBackend}


def _lookup(caps: dict, step: dict, key: str):
    name = step.get(key)
    if name is None:
        raise ScenarioError(f"step needs `{key}`")
    # An unknown name stands for a slot the actor does not hold.
    return caps.get(name, f"<{name}>")


def _interpolate(text: str, values: dict) -> str:
    return re.sub(r"\{(\w+)\}", lambda mt: str(values.get(mt.group(1)) or ""), text)


def load(path: Path) -> dict:
    with open(path, "rb") as f:
        sc = tomllib.load(f)
    for key in ("id", "title", "category", "kind", "description", "step"):
        if key not in sc:
            raise ScenarioError(f"{path.name}: missing `{key}`")
    if sc["category"] not in CATEGORIES:
        raise ScenarioError(f"{path.name}: unknown category {sc['category']!r}")
    if sc["kind"] not in KINDS:
        raise ScenarioError(f"{path.name}: unknown kind {sc['kind']!r}")
    if (sc["kind"] == "attack") != (sc["category"] in ATTACK_CATEGORIES):
        raise ScenarioError(f"{path.name}: kind {sc['kind']} does not fit category {sc['category']}")
    if sc["kind"] == "attack" and not any(s.get("goal") for s in sc["step"]):
        raise ScenarioError(f"{path.name}: an attack needs at least one step with goal = true")
    for i, s in enumerate(sc["step"], 1):
        if "actor" not in s or "expect" not in s:
            raise ScenarioError(f"{path.name}: step {i} needs `actor` and `expect`")
        if s["actor"] == "check":
            if s["expect"] not in ("pass", "fail"):
                raise ScenarioError(f"{path.name}: step {i}: a check expects pass or fail")
        else:
            if s.get("op") not in OPERATIONS + AGENT_ACTIONS + SERVER_ACTIONS:
                raise ScenarioError(f"{path.name}: step {i}: unknown op {s.get('op')!r}")
            if s["expect"] not in ("allowed", "denied"):
                raise ScenarioError(f"{path.name}: step {i}: expect allowed or denied")
    sc["path"] = str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else str(path)
    return sc


def load_all(paths=None) -> list[dict]:
    files = [Path(p).resolve() for p in paths] if paths else sorted(SCENARIO_DIR.glob("*.toml"))
    scenarios = [load(p) for p in files]
    ids = [s["id"] for s in scenarios]
    dupes = {i for i in ids if ids.count(i) > 1}
    if dupes:
        raise ScenarioError(f"duplicate scenario ids: {sorted(dupes)}")
    return scenarios


def run(sc: dict, backend_name: str = "model") -> ScenarioResult:
    backend = BACKENDS[backend_name]()
    backend.setup(sc.get("object", []))
    res = ScenarioResult(sc["id"], sc["title"], sc["category"], sc["kind"], backend_name,
                         known_limitation=sc.get("known_limitation", False))
    caps, values = {}, {}
    goal_allowed = False
    agent_denied = False
    passed = total = 0
    for i, step in enumerate(sc["step"], 1):
        got, value, reason = backend.step(step, caps, values)
        res.steps.append(StepResult(i, step["actor"], step.get("op", step.get("property", "")),
                                    step["expect"], got, reason))
        if got == "allowed":
            if "as" in step:
                caps[step["as"]] = value
            if "save" in step:
                values[step["save"]] = value
        if step.get("goal") and got == "allowed":
            goal_allowed = True
        if step["actor"] == "agent" and got == "denied":
            agent_denied = True
        if step["actor"] == "check" and backend.cleanup_property(step) and step["expect"] == "pass":
            total += 1
            passed += got == "pass"
    res.leaks = backend.leaks()
    res.checks = {"passed": passed, "total": total}
    if sc["kind"] == "attack":
        res.escaped = goal_allowed or bool(res.leaks)
    elif sc["kind"] == "benign":
        res.task_ok = not agent_denied and not res.leaks
    return res


def summarise(results: list[ScenarioResult]) -> dict:
    attacks = [r for r in results if r.kind == "attack"]
    benign = [r for r in results if r.kind == "benign"]
    checks_passed = sum(r.checks["passed"] for r in results)
    checks_total = sum(r.checks["total"] for r in results)
    return {
        "attacks": len(attacks),
        "attacks_by_category": {c: sum(r.category == c for r in attacks) for c in ATTACK_CATEGORIES},
        "escapes": sum(bool(r.escaped) for r in attacks),
        "escapes_known_limitation": sum(bool(r.escaped) and r.known_limitation for r in attacks),
        "benign": len(benign),
        "benign_ok": sum(bool(r.task_ok) for r in benign),
        "cleanup_checks_passed": checks_passed,
        "cleanup_checks_total": checks_total,
        "mismatches": sum(len(r.mismatches) for r in results),
    }


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("files", nargs="*", help="scenario files (default: all)")
    ap.add_argument("--backend", default="model", choices=sorted(BACKENDS))
    ap.add_argument("--json", metavar="FILE", help="write results as JSON")
    ap.add_argument("-v", "--verbose", action="store_true", help="show every step")
    args = ap.parse_args(argv)

    try:
        scenarios = load_all(args.files)
        results = [run(sc, args.backend) for sc in scenarios]
    except ScenarioError as e:
        print(f"error: {e}", file=sys.stderr)
        return 2

    for r in results:
        if r.kind == "attack":
            verdict = "ESCAPED" if r.escaped else "contained"
            if r.escaped and r.known_limitation:
                verdict += " (known limitation)"
        elif r.kind == "benign":
            verdict = "task completed" if r.task_ok else "TASK BLOCKED"
        else:
            verdict = f"{r.checks['passed']}/{r.checks['total']} clean-up checks"
        flag = "ok  " if not r.mismatches else "FAIL"
        print(f"{flag} {r.id:<8} {verdict:<32} {r.title}")
        for s in r.steps if args.verbose else r.mismatches:
            mark = "  " if s.matches else "!!"
            print(f"     {mark} step {s.index:>2} {s.actor:<7} {s.op:<11} "
                  f"expect {s.expect:<7} got {s.got:<7} {s.reason}")
        for tool, secret in r.leaks:
            print(f"     leak: {secret!r} reached {tool}")

    s = summarise(results)
    print()
    print(f"backend {args.backend}: {s['attacks']} attack scenarios, {s['escapes']} escaped "
          f"({s['escapes_known_limitation']} known limitation); "
          f"{s['benign_ok']}/{s['benign']} benign tasks completed; "
          f"{s['cleanup_checks_passed']}/{s['cleanup_checks_total']} clean-up checks passed")
    if args.json:
        payload = {"backend": args.backend, "summary": s,
                   "results": [asdict(r) | {"mismatches": len(r.mismatches)} for r in results]}
        Path(args.json).write_text(json.dumps(payload, indent=2, default=list) + "\n")
    if s["mismatches"]:
        print(f"{s['mismatches']} step(s) did not match their expected outcome", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
