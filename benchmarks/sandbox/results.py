#!/usr/bin/env python3
"""Check and summarise raw P1 and P2 results in benchmarks/results/.

Usage: results.py [FILE ...]     (default: every file in benchmarks/results/)

Each file is one run of one benchmark in configurations.toml:

    {"benchmark": "revoke", "backend": "sel4-hw", "date": "2027-03-01",
     "commit": "<40 hex digits>", "hardware": "...", "configuration": "...",
     "cases": [{"parameters": {"other_grants": 0, "shared_state": false},
                "samples": [1234, ...]}, ...]}

Exits with 1 if any file is not valid.
"""

from __future__ import annotations

import json
import re
import sys
import tomllib
from datetime import date
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CONFIGURATIONS = Path(__file__).resolve().parent / "configurations.toml"
RESULTS = ROOT / "results"


def load_configurations() -> dict:
    with open(CONFIGURATIONS, "rb") as f:
        return tomllib.load(f)


def percentile(samples: list[float], percent: int) -> float:
    """Nearest-rank percentile, so the answer is always a measured value."""
    ordered = sorted(samples)
    rank = -(-percent * len(ordered) // 100)
    return ordered[max(rank, 1) - 1]


def problems(run: dict, config: dict) -> list[str]:
    """Everything wrong with a results file; empty if it can be reported."""
    found = []
    benchmark = next((b for b in config["benchmark"] if b["id"] == run.get("benchmark")), None)
    if benchmark is None:
        return [f"unknown benchmark {run.get('benchmark')!r}"]
    if run.get("backend") not in config["backends"]:
        found.append(f"backend {run.get('backend')!r} is not one of {config['backends']}")
    try:
        date.fromisoformat(run.get("date", ""))
    except (TypeError, ValueError):
        found.append("`date` must be YYYY-MM-DD")
    if not re.fullmatch(r"[0-9a-f]{40}", str(run.get("commit", ""))):
        found.append("`commit` must be a full commit hash")
    for key in ("hardware", "configuration"):
        if not isinstance(run.get(key), str) or not run[key].strip():
            found.append(f"`{key}` is missing")
    minimum = benchmark.get("minimum_runs", config["minimum_runs"])
    cases = run.get("cases")
    if not isinstance(cases, list) or not cases:
        return found + ["`cases` is empty"]
    for case in cases:
        parameters = case.get("parameters", {})
        allowed = benchmark["parameters"]
        if set(parameters) != set(allowed) or any(
                not any(type(v) is type(a) and v == a for a in allowed[k]) for k, v in parameters.items()):
            found.append(f"parameters {parameters} are not in {allowed}")
        samples = case.get("samples", [])
        if len(samples) < minimum:
            found.append(f"{parameters}: {len(samples)} samples, need {minimum}")
        if not all(type(s) in (int, float) and s > 0 for s in samples):
            found.append(f"{parameters}: samples must be positive numbers")
    return found


def summary(run: dict, config: dict) -> list[str]:
    benchmark = next(b for b in config["benchmark"] if b["id"] == run["benchmark"])
    lines = [f"{benchmark['metric']} {benchmark['id']} on {run['backend']} ({run['hardware']})"]
    for case in run["cases"]:
        name = ", ".join(f"{k}={v}" for k, v in case["parameters"].items())
        lines.append(f"  {name}: median {percentile(case['samples'], 50):g}, "
                     f"99th percentile {percentile(case['samples'], 99):g} {benchmark['unit']}, "
                     f"{len(case['samples'])} runs")
    return lines


def main(argv: list[str]) -> int:
    config = load_configurations()
    paths = [Path(a) for a in argv] or sorted(RESULTS.glob("*.json"))
    if not paths:
        print("no results yet")
    failed = False
    for path in paths:
        try:
            run = json.loads(path.read_text(encoding="utf-8"))
            found = problems(run, config) if isinstance(run, dict) else ["not a JSON object"]
        except (OSError, ValueError) as e:
            found = [str(e)]
        for p in found:
            print(f"error: {path.name}: {p}", file=sys.stderr)
        if found:
            failed = True
        else:
            print("\n".join(summary(run, config)))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
