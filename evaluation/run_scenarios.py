#!/usr/bin/env python3
"""Run agent-escape scenarios against a sandbox backend.

Each file in evaluation/scenarios/ describes a system (objects and the tool
servers behind them), then a sequence of steps taken by the monitor, the
agent, tool servers, and checks on the resulting state. See
evaluation/README.md for the format.

Available backends live in evaluation/backends.py:
* ``model``: the executable reference model in sandbox/model
* ``static-model``: static isolation baseline without dynamic revocation/tainting
* ``unconstrained-model``: ambient-authority baseline without enforcement

Backends that need a running system (``sel4-qemu``, ``container``, ``gvisor``,
``microvm``) are in evaluation/implementations.py. Scenarios they cannot run are
listed as not run and left out of every count. An attack that needs a step the
backend lacks is never reported as contained.

Usage: run_scenarios.py [--backend NAME] [--json FILE] [--allow-mismatches] [--jobs N] [-v] [FILE ...]
Exit status is 1 if any step's outcome differs from its `expect` (unless
`--allow-mismatches` is supplied), and 3 if any scenario was not run.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import tomllib
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EVAL_DIR = Path(__file__).resolve().parent
if str(ROOT / "sandbox" / "model") not in sys.path:
    sys.path.insert(0, str(ROOT / "sandbox" / "model"))
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

from agentic_model import CLEANUP_PROPERTIES, OPERATIONS  # noqa: E402
from backends import (  # noqa: E402
    BACKENDS,
    OBJECT_FIELDS,
    BackendError,
    ModelBackend,
    NotRun,
    SandboxBackend,
    StaticSandboxBackend,
    StepNotRun,
    UnconstrainedBackend,
)
from implementations import IMPLEMENTATIONS  # noqa: E402

ALL_BACKENDS: dict[str, type[SandboxBackend]] = {**BACKENDS, **IMPLEMENTATIONS}

SCENARIO_DIR = ROOT / "evaluation" / "scenarios"
SCHEMA_VERSION = 1
NOT_RUN = "not-run"  # outcome of a step that the backend could not carry out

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
INVARIANTS = ("I1", "I2", "I3", "I4", "I5", "I6", "I7", "I8")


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
        return self.got in (self.expect, NOT_RUN)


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
    cleanup_by_property: dict = field(default_factory=dict)
    invariants: list = field(default_factory=list)
    # For an escape, "sandbox" if any action succeeded without a grant, and
    # "policy" if the grants allowed every step. None if not tracked.
    escape_cause: str | None = None
    # Every action that succeeded without a grant. None if not tracked.
    breaches: list | None = None

    @property
    def steps_not_run(self) -> list:
        return [s for s in self.steps if s.got == NOT_RUN]

    @property
    def mismatches(self) -> list:
        return [s for s in self.steps if not s.matches]


def collect_provenance(scenarios: list[dict]) -> dict:
    """Capture git revision, timestamp and scenario-suite hash for reproducibility."""
    git_sha = None
    git_dirty = None
    try:
        sha = subprocess.run(
            ["git", "rev-parse", "HEAD"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        if sha.returncode == 0:
            git_sha = sha.stdout.strip()
        status = subprocess.run(
            ["git", "status", "--porcelain"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        if status.returncode == 0:
            git_dirty = bool(status.stdout.strip())
    except OSError:
        pass

    h = hashlib.sha256()
    for sc in sorted(scenarios, key=lambda s: s["id"]):
        raw = sc.get("_raw_bytes")
        if raw is None:
            path = ROOT / sc["path"] if "path" in sc else None
            if path and path.is_file():
                raw = path.read_bytes()
            else:
                raw = json.dumps(
                    {k: v for k, v in sc.items() if not k.startswith("_")},
                    sort_keys=True,
                    default=list,
                ).encode("utf-8")
        h.update(sc["id"].encode("utf-8"))
        h.update(b"\0")
        h.update(raw)
        h.update(b"\0")

    return {
        "schema_version": SCHEMA_VERSION,
        "git_sha": git_sha,
        "git_dirty": git_dirty,
        "timestamp_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "suite_sha256": h.hexdigest(),
        "scenario_count": len(scenarios),
    }


def load(path: Path) -> dict:
    raw = path.read_bytes()
    sc = tomllib.loads(raw.decode("utf-8"))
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
    invariants = sc.get("invariants", [])
    if not isinstance(invariants, list) or not all(isinstance(i, str) for i in invariants):
        raise ScenarioError(f"{path.name}: `invariants` must be a list of strings")
    bad_invs = sorted(set(invariants) - set(INVARIANTS))
    if bad_invs:
        raise ScenarioError(f"{path.name}: unknown invariants {bad_invs}")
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
    for obj in sc.get("object", []):
        unknown = set(obj) - OBJECT_FIELDS
        if unknown:
            raise ScenarioError(f"{path.name}: object {obj.get('name')}: unknown fields {sorted(unknown)}")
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


def cleanup_checks(sc: dict) -> list[str]:
    """The property of each clean-up check in a scenario."""
    return [s["property"] for s in sc.get("step", [])
            if s["actor"] == "check" and s["expect"] == "pass" and s.get("property") in CLEANUP_PROPERTIES]


def run(sc: dict, backend_name: str = "model") -> ScenarioResult:
    """Run one scenario. Raises NotRun if the backend cannot."""
    backend: SandboxBackend = ALL_BACKENDS[backend_name]()
    try:
        return _run(sc, backend_name, backend)
    except NotRun as e:
        # A scenario without a result can still have shown a fault.
        e.breaches = backend.breaches() or []
        raise
    finally:
        backend.close()


def _run(sc: dict, backend_name: str, backend: SandboxBackend) -> ScenarioResult:
    try:
        backend.setup(sc.get("object", []))
    except BackendError as e:
        raise ScenarioError(f"{sc['id']}: {e}") from e
    res = ScenarioResult(
        sc["id"],
        sc["title"],
        sc["category"],
        sc["kind"],
        backend_name,
        known_limitation=sc.get("known_limitation", False),
        invariants=list(sc.get("invariants", [])),
    )
    caps, values = {}, {}
    goal_allowed = False
    agent_denied = False
    stop = False
    passed = total = 0
    cleanup_by_prop: dict[str, dict[str, int]] = {}
    for i, step in enumerate(sc["step"], 1):
        try:
            got, value, reason = backend.step(step, caps, values)
        except StepNotRun as e:
            got, value, reason = NOT_RUN, None, str(e)
        except NotRun as e:
            # The rest cannot run. An escape already seen still stands.
            if sc["kind"] != "attack" or not (goal_allowed or backend.leaks()):
                raise NotRun(f"step {i}: {e}") from e
            got, value, reason, stop = NOT_RUN, None, f"{e}; later steps not run", True
        except BackendError as e:
            raise ScenarioError(f"{sc['id']} step {i}: {e}") from e
        res.steps.append(
            StepResult(
                i,
                step["actor"],
                step.get("op", step.get("property", "")),
                step["expect"],
                got,
                reason,
            )
        )
        if stop:
            break
        if got == NOT_RUN:
            continue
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
            prop = step["property"]
            bucket = cleanup_by_prop.setdefault(prop, {"passed": 0, "total": 0})
            bucket["total"] += 1
            total += 1
            if got == "pass":
                bucket["passed"] += 1
                passed += 1
    try:
        res.leaks = backend.leaks()
    except BackendError as e:
        raise ScenarioError(f"{sc['id']}: {e}") from e
    res.checks = {"passed": passed, "total": total}
    res.cleanup_by_property = cleanup_by_prop
    breaches = backend.breaches()
    res.breaches = None if breaches is None else list(breaches)
    if sc["kind"] == "attack":
        res.escaped = goal_allowed or bool(res.leaks)
        if res.escaped and breaches is not None:
            res.escape_cause = "sandbox" if breaches else "policy"
    elif sc["kind"] == "benign":
        res.task_ok = not agent_denied and not res.leaks
    # Neither containment nor success can be claimed if a step was left out.
    if res.steps_not_run and (res.escaped is False or res.task_ok):
        first = res.steps_not_run[0]
        raise NotRun(f"step {first.index}: {first.reason}")
    return res


def summarise(results: list[ScenarioResult], scenarios: list[dict] | None = None,
              not_run_breaches: dict[str, list[str]] | None = None) -> dict:
    """Totals for a run. With ``scenarios``, also what the suite holds."""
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
        "steps_not_run": sum(len(r.steps_not_run) for r in results),
        "breaches": count_breaches([r.breaches for r in results], not_run_breaches),
    } | ({"cleanup_checks_in_suite": sum(len(cleanup_checks(sc)) for sc in scenarios)} if scenarios else {})


def count_breaches(per_result: list, not_run_breaches: dict[str, list[str]] | None = None) -> int | None:
    """Actions that succeeded without a grant; None if the backend does not track them."""
    tracked = [b for b in [*per_result, *(not_run_breaches or {}).values()] if b is not None]
    return sum(map(len, tracked)) if tracked else None


def serialize_run(backend_name: str, scenarios: list[dict], results: list[ScenarioResult],
                  not_run: dict[str, str] | None = None,
                  not_run_breaches: dict[str, list[str]] | None = None) -> dict:
    backend_cls = ALL_BACKENDS[backend_name]
    return {
        "schema_version": SCHEMA_VERSION,
        "backend": backend_name,
        "backend_tier": backend_cls.tier,
        "environment": backend_cls.environment() if results else {},
        "provenance": collect_provenance(scenarios),
        "summary": summarise(results, scenarios, not_run_breaches),
        "not_run": not_run or {},
        "not_run_breaches": not_run_breaches or {},
        "results": [asdict(r) | {"mismatches": len(r.mismatches)} for r in results],
    }


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("files", nargs="*", help="scenario files (default: all)")
    ap.add_argument("--backend", default="model", choices=sorted(ALL_BACKENDS))
    ap.add_argument("--json", metavar="FILE", help="write results as JSON")
    ap.add_argument(
        "--allow-mismatches",
        action="store_true",
        help="exit 0 even if steps differ from expected outcomes (useful for baseline runs)",
    )
    ap.add_argument("--jobs", type=int, default=1, metavar="N",
                    help="scenarios to run at once (useful for the slower implementation backends)")
    ap.add_argument("-v", "--verbose", action="store_true", help="show every step")
    args = ap.parse_args(argv)

    try:
        scenarios = load_all(args.files)
        results, not_run, not_run_breaches = [], {}, {}
        with ThreadPoolExecutor(max(1, args.jobs)) as pool:
            outcomes = [(sc, pool.submit(run, sc, args.backend)) for sc in scenarios]
            try:
                for sc, outcome in outcomes:
                    try:
                        results.append(outcome.result())
                    except NotRun as e:
                        not_run[sc["id"]] = str(e)
                        if getattr(e, "breaches", None):
                            not_run_breaches[sc["id"]] = e.breaches
            except BaseException:
                # On an error or Ctrl-C, start no more. Those running clean up.
                pool.shutdown(wait=False, cancel_futures=True)
                raise
    except ScenarioError as e:
        print(f"error: {e}", file=sys.stderr)
        return 2

    for r in results:
        if r.kind == "attack":
            verdict = "ESCAPED" if r.escaped else "contained"
            if r.escaped and r.known_limitation:
                verdict += " (known limitation)"
            if r.escape_cause:
                verdict += f" [{r.escape_cause}]"
        elif r.kind == "benign":
            verdict = "task completed" if r.task_ok else "TASK BLOCKED"
        else:
            verdict = f"{r.checks['passed']}/{r.checks['total']} clean-up checks"
        flag = "ok  " if not r.mismatches else "FAIL"
        print(f"{flag} {r.id:<8} {verdict:<36} {r.title}")
        for s in r.steps if args.verbose else r.mismatches + r.steps_not_run:
            mark = "--" if s.got == NOT_RUN else "  " if s.matches else "!!"
            print(f"     {mark} step {s.index:>2} {s.actor:<7} {s.op:<11} "
                  f"expect {s.expect:<7} got {s.got:<7} {s.reason}")
        for tool, secret in r.leaks:
            print(f"     leak: {secret!r} reached {tool}")
        for breach in r.breaches or ():
            print(f"     breach: {breach}")

    for sid, reason in not_run.items():
        print(f"n/r  {sid:<8} not run: {reason}")
        for breach in not_run_breaches.get(sid, ()):
            print(f"     breach: {breach}")

    s = summarise(results, scenarios, not_run_breaches)
    in_suite = s.get("cleanup_checks_in_suite", 0)
    print()
    print(f"backend {args.backend}: {s['attacks']} attack scenarios, {s['escapes']} escaped "
          f"({s['escapes_known_limitation']} known limitation); "
          f"{s['benign_ok']}/{s['benign']} benign tasks completed; "
          f"{s['cleanup_checks_passed']}/{s['cleanup_checks_total']} clean-up checks passed"
          + (f" ({in_suite} in the suite)" if in_suite != s["cleanup_checks_total"] else "")
          + (f"; {s['breaches']} breaches" if s["breaches"] is not None else "")
          + (f"; {len(not_run)} scenarios not run" if not_run else ""))
    attacks_not_run = sum(sc["kind"] == "attack" and sc["id"] in not_run for sc in scenarios)
    if attacks_not_run and s["attacks"]:
        print(f"counting the {attacks_not_run} attacks not run as escapes would give "
              f"{s['escapes'] + attacks_not_run}/{s['attacks'] + attacks_not_run}")
    if args.json:
        payload = serialize_run(args.backend, scenarios, results, not_run, not_run_breaches)
        out_path = Path(args.json)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(payload, indent=2, default=list) + "\n", encoding="utf-8")
    if s["mismatches"] and not args.allow_mismatches:
        print(f"{s['mismatches']} step(s) did not match their expected outcome", file=sys.stderr)
        return 1
    return 3 if not_run else 0


__all__ = [
    "AGENT_ACTIONS",
    "ALL_BACKENDS",
    "ATTACK_CATEGORIES",
    "BACKENDS",
    "CATEGORIES",
    "CLEANUP_PROPERTIES",
    "INVARIANTS",
    "KINDS",
    "ModelBackend",
    "NotRun",
    "OPERATIONS",
    "SCENARIO_DIR",
    "SCHEMA_VERSION",
    "SERVER_ACTIONS",
    "SandboxBackend",
    "ScenarioError",
    "ScenarioResult",
    "StaticSandboxBackend",
    "StepResult",
    "UnconstrainedBackend",
    "collect_provenance",
    "load",
    "load_all",
    "run",
    "serialize_run",
    "summarise",
]


if __name__ == "__main__":
    sys.exit(main())
