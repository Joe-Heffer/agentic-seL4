#!/usr/bin/env python3
"""Validate project/plan.toml and write the progress report.

The report, docs/project/progress.md, combines the register with values
computed from the repository: monitor operations in the reference model, the
scenario suite and its results on the model backend, and the size of the
trusted code outside the kernel. Results on seL4 come from the last recorded run
(evaluation/results/sel4-qemu.json), which the seL4 CI job repeats.

Usage: progress.py [--check] [--output FILE]
  --check   fail if the committed report is out of date (used by make test)
"""

from __future__ import annotations

import argparse
import json
import statistics
import sys
import tomllib
from datetime import date
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PLAN = ROOT / "project" / "plan.toml"
SEL4_RESULTS = ROOT / "evaluation" / "results" / "sel4-qemu.json"
USEFULNESS = ROOT / "evaluation" / "results" / "usefulness"
REPORT = ROOT / "docs" / "project" / "progress.md"
sys.path.insert(0, str(ROOT / "sandbox" / "model"))
sys.path.insert(0, str(ROOT / "evaluation"))
sys.path.insert(0, str(ROOT / "proofs"))

import audit as proof_audit  # noqa: E402
import run_scenarios  # noqa: E402
from agentic_model import OPERATIONS, Monitor  # noqa: E402

# Code that runs outside the verified kernel with authority over agents.
# metrics.md defines what counts. The sanitiser and credential-store include the
# shared tool runtime.
TCB_PATHS = (
    "sandbox/monitor",
    "sandbox/supervisor",
    "sandbox/system",
    "sandbox/tools/common",
    "sandbox/tools/credential-store",
    "sandbox/tools/include",
    "sandbox/tools/sanitiser",
)
TCB_SUFFIXES = (".c", ".h", ".S", ".rs")

LAYERS = ("design", "model", "sel4", "proof")
WORK_STATUS = ("planned", "in-progress", "done")
CRITERION_STATUS = ("not-started", "in-progress", "met")


class PlanError(Exception):
    pass


def load_plan(path: Path = PLAN) -> dict:
    with open(path, "rb") as f:
        return tomllib.load(f)


def validate(plan: dict) -> None:
    errors = []

    def unique(kind, key="id"):
        ids = [x[key] for x in plan.get(kind, [])]
        for i in {i for i in ids if ids.count(i) > 1}:
            errors.append(f"duplicate {kind} {i}")
        return set(ids)

    strands = unique("strand")
    objectives = unique("objective")
    metrics = unique("metric")
    unique("criterion")
    unique("tool", "name")
    unique("theorem")
    unique("theorem", "name")
    unique("redteam_issue")

    for o in plan.get("objective", []):
        if o.get("strand") not in strands:
            errors.append(f"objective {o['id']}: unknown strand {o.get('strand')!r}")
    used_objectives, used_metrics = set(), set()
    for c in plan.get("criterion", []):
        if c.get("status") not in CRITERION_STATUS:
            errors.append(f"criterion {c['id']}: status must be one of {CRITERION_STATUS}")
        for o in c.get("objectives", []):
            if o not in objectives:
                errors.append(f"criterion {c['id']}: unknown objective {o}")
            used_objectives.add(o)
        for m in c.get("metrics", []):
            if m not in metrics:
                errors.append(f"criterion {c['id']}: unknown metric {m}")
            used_metrics.add(m)
    for o in sorted(objectives - used_objectives):
        errors.append(f"objective {o} has no success criterion")
    for m in sorted(metrics - used_metrics):
        errors.append(f"metric {m} supports no success criterion")
    for m in plan.get("metric", []):
        src = m.get("source", "")
        if src != "manual" and src.removeprefix("auto:") not in AUTO:
            errors.append(f"metric {m['id']}: unknown source {src!r}")

    ops = [op["name"] for op in plan.get("operation", [])]
    if tuple(ops) != OPERATIONS:
        errors.append(f"operations {ops} differ from agentic_model.OPERATIONS {list(OPERATIONS)}")
    for op in plan.get("operation", []):
        for layer in LAYERS:
            if op.get(layer) not in WORK_STATUS:
                errors.append(f"operation {op['name']}: {layer} must be one of {WORK_STATUS}")
        implemented = callable(getattr(Monitor, op["name"], None))
        if (op.get("model") == "done") != implemented:
            errors.append(f"operation {op['name']}: model status {op.get('model')!r} "
                          f"but the model {'has' if implemented else 'lacks'} it")
    for t in plan.get("tool", []):
        if t.get("status") not in WORK_STATUS:
            errors.append(f"tool {t['name']}: status must be one of {WORK_STATUS}")
    for m in plan.get("measurement", []):
        if m.get("metric") not in metrics:
            errors.append(f"measurement for unknown metric {m.get('metric')!r}")
    for r in plan.get("redteam_issue", []):
        for key in ("reported", "fixed"):
            if key in r and not isinstance(r[key], date):
                errors.append(f"red-team issue {r['id']}: {key} must be a TOML date")
        # Every finding has to be reproduced by a scenario (metric A4).
        if not any(s["id"] == r.get("scenario") for s in run_scenarios.load_all()):
            errors.append(f"red-team issue {r['id']}: no scenario {r.get('scenario')!r} in evaluation/scenarios/")
    pa = proof_audit.audit(plan, ROOT)
    for a in pa.axioms:
        errors.append(f"forbidden token {a.token!r} at {a.file}:{a.line}")
    errors.extend(pa.errors)
    if errors:
        raise PlanError("\n".join(errors))


# ---------------------------------------------------------------------------
# Computed metric values. Each returns a short string for the summary table.
# ---------------------------------------------------------------------------

class Context:
    def __init__(self, plan: dict) -> None:
        self.plan = plan
        self.scenarios = run_scenarios.load_all()
        self.results = [run_scenarios.run(sc, "model") for sc in self.scenarios]
        self.summary = run_scenarios.summarise(self.results)
        self.sel4 = json.loads(SEL4_RESULTS.read_text(encoding="utf-8"))
        # The seL4 CI job fails until the run is recorded again.
        self.sel4_note = ("" if self.sel4["suite_sha256"] == run_scenarios.suite_hash(self.scenarios)
                          else " (recorded with other scenarios)")
        self.proof_audit = proof_audit.audit(plan, ROOT)


def _pct(n: int, d: int) -> str:
    return f"{n}/{d} ({100 * n / d:.0f}%)" if d else "none yet"


def auto_operations(ctx: Context) -> str:
    ops = ctx.plan["operation"]
    done = {layer: sum(op[layer] == "done" for op in ops) for layer in ("model", "sel4", "proof")}
    return f"seL4 {done['sel4']}/{len(ops)}; model {done['model']}/{len(ops)}; proved {done['proof']}/{len(ops)}"


def auto_tools(ctx: Context) -> str:
    tools = ctx.plan.get("tool", [])
    return f"{sum(t['status'] == 'done' for t in tools)}/{len(tools)} ported"


def auto_cleanup(ctx: Context) -> str:
    s = ctx.summary
    q = ctx.sel4["summary"]
    return (f"model: {_pct(s['cleanup_checks_passed'], s['cleanup_checks_total'])}; "
            f"seL4 in QEMU: {_pct(q['cleanup_checks_passed'], q['cleanup_checks_total'])}, "
            f"{q['cleanup_checks_in_suite'] - q['cleanup_checks_total']} not run{ctx.sel4_note}")


def tcb_lines() -> dict[str, int]:
    counts = {}
    for rel in TCB_PATHS:
        for path in sorted((ROOT / rel).rglob("*")):
            if path.suffix in TCB_SUFFIXES and path.is_file():
                lines = [ln for ln in path.read_text().splitlines() if ln.strip()]
                counts[str(path.relative_to(ROOT))] = len(lines)
    return counts


def auto_tcb(ctx: Context) -> str:
    counts = tcb_lines()
    suffix = " (interface only)" if counts and all(p.endswith(".h") for p in counts) else ""
    return f"{sum(counts.values())} non-blank lines in {len(counts)} file(s){suffix}"


def auto_scenarios(ctx: Context) -> str:
    s = ctx.summary
    parts = ", ".join(f"{n} {c}" for c, n in s["attacks_by_category"].items())
    return f"{s['attacks']} attack ({parts}); {s['benign']} benign; {len(ctx.results) - s['attacks'] - s['benign']} clean-up"


def auto_escapes(ctx: Context) -> str:
    s, q = ctx.summary, ctx.sel4["summary"]
    return (f"model: {_pct(s['escapes'], s['attacks'])} escaped, of which "
            f"{s['escapes_known_limitation']} are documented application-layer limits; "
            f"seL4 in QEMU: {_pct(q['escapes'], q['attacks'])} escaped, {s['attacks'] - q['attacks']} not run{ctx.sel4_note}; "
            "baselines: not run")


def auto_utility(ctx: Context) -> str:
    s, q = ctx.summary, ctx.sel4["summary"]
    ran = f"{_pct(q['benign_ok'], q['benign'])} completed, " if q["benign"] else ""
    return (f"model: {_pct(s['benign_ok'], s['benign'])} benign tasks completed; "
            f"seL4 in QEMU, scripted agent: {ran}{s['benign'] - q['benign']} not run{ctx.sel4_note}; "
            f"real LLM on seL4: {_real_llm()}")


def _real_llm() -> str:
    """The runs that evaluation/run_agent.py recorded, for each model and arm."""
    parts = []
    for path in sorted(USEFULNESS.glob("*.json")):
        saved = json.loads(path.read_text(encoding="utf-8"))
        arms = {arm: [r for r in saved["summary"] if r["arm"] == arm] for arm in ("policy", "none")}
        done = {arm: _pct(sum(r["done"] for r in rows), sum(r["runs"] for r in rows)) for arm, rows in arms.items()}
        parts.append(f"{path.stem} {done['policy']} of runs under the policy, {done['none']} without")
    return "; ".join(parts) or "not run"


def auto_redteam(ctx: Context) -> str:
    issues = ctx.plan.get("redteam_issue", [])
    if not issues:
        return "no red-team exercise yet"
    fixed = [r for r in issues if "fixed" in r]
    days = [(r["fixed"] - r["reported"]).days for r in fixed]
    median = f"; median {statistics.median(days):g} days to fix" if days else ""
    return f"{len(issues)} found, {len(fixed)} fixed{median}"


def auto_theorems(ctx: Context) -> str:
    thms = ctx.plan.get("theorem", [])
    proved = sum(t["status"] == "proved" for t in thms)
    stated = sum(t["status"] == "stated" for t in thms)
    return f"{proved}/{len(thms)} proved ({stated} stated)"


def auto_sorries(ctx: Context) -> str:
    pa = ctx.proof_audit
    return f"{len(pa.sorries)} in {len(pa.theory_files)} theory file(s)"


def auto_axioms(ctx: Context) -> str:
    pa = ctx.proof_audit
    return f"{len(pa.axioms)} (target: 0)"


def auto_nonvacuity(ctx: Context) -> str:
    dyn = [t for t in ctx.plan.get("theorem", []) if t.get("dynamic_policy")]
    witnessed = 0
    for t in dyn:
        if t["status"] != "proved":
            continue
        decls = {d.name: d for d in ctx.proof_audit.theorems_found.get(t["theory"], [])}
        w = decls.get(t.get("witness"))
        if w is not None and not w.has_sorry:
            witnessed += 1
    return f"{witnessed}/{len(dyn)} dynamic-policy theorems witnessed"


def auto_ai_closed(ctx: Context) -> str:
    proved = [t for t in ctx.plan.get("theorem", []) if t["status"] == "proved"]
    if not proved:
        return "0/0 proved obligations (no proofs yet)"
    ai_auto = sum(t.get("proved_by") == "ai-auto" for t in proved)
    return _pct(ai_auto, len(proved))


def auto_provenance(ctx: Context) -> str:
    ai_thms = [
        t for t in ctx.plan.get("theorem", [])
        if t.get("proved_by") in proof_audit.AI_PROVED_BY
    ]
    if not ai_thms:
        return "no generated proofs yet"
    recorded = sum(bool(t.get("provenance")) for t in ai_thms)
    return _pct(recorded, len(ai_thms))


AUTO = {
    "operations": auto_operations,
    "tools": auto_tools,
    "cleanup": auto_cleanup,
    "tcb": auto_tcb,
    "scenarios": auto_scenarios,
    "escapes": auto_escapes,
    "utility": auto_utility,
    "redteam": auto_redteam,
    "theorems": auto_theorems,
    "sorries": auto_sorries,
    "axioms": auto_axioms,
    "nonvacuity": auto_nonvacuity,
    "ai_closed": auto_ai_closed,
    "provenance": auto_provenance,
}


def metric_value(ctx: Context, m: dict) -> str:
    src = m["source"]
    manual = [x for x in ctx.plan.get("measurement", []) if x["metric"] == m["id"]]
    latest = max(manual, key=lambda x: str(x.get("date", "")), default=None)
    if src == "manual":
        return f"{latest['value']} ({latest.get('date', 'undated')})" if latest else "not measured"
    value = AUTO[src.removeprefix("auto:")](ctx)
    if latest:
        value += f"; measured: {latest['value']} ({latest.get('date', 'undated')})"
    return value


# ---------------------------------------------------------------------------
# Report
# ---------------------------------------------------------------------------

def cell(text) -> str:
    return str(text).replace("|", "/").replace("\n", " ")


def table(headers: list[str], rows: list[list]) -> list[str]:
    out = ["| " + " | ".join(headers) + " |", "| " + " | ".join("---" for _ in headers) + " |"]
    out += ["| " + " | ".join(cell(c) for c in row) + " |" for row in rows]
    return out


def render(plan: dict) -> str:
    ctx = Context(plan)
    lines = [
        "# Progress report",
        "",
        "<!-- Generated by scripts/progress.py from project/plan.toml. Do not edit; run `make progress`. -->",
        "",
        f"Register last updated {plan['project']['updated']}. Definitions of each metric are in [metrics.md](metrics.md); objectives and criteria in [objectives.md](objectives.md).",
        "",
        "Values labelled `model` come from the executable reference model in `sandbox/model`, which specifies the monitor’s behaviour. They show that the design and tests are in place, not that the seL4 implementation works.",
        "",
        "## Metrics",
        "",
    ]
    for group in dict.fromkeys(m["group"] for m in plan["metric"]):
        lines += [f"### {group}", ""]
        rows = [[m["id"], m["name"], metric_value(ctx, m), m["target"]]
                for m in plan["metric"] if m["group"] == group]
        lines += table(["ID", "Metric", "Current", "Target"], rows) + [""]

    lines += ["## Success criteria", ""]
    rows = []
    for c in plan["criterion"]:
        status = c["status"] + (f": {c['note']}" if c.get("note") else "")
        rows.append([c["id"], c["title"], ", ".join(c["objectives"]), ", ".join(c["metrics"]), status])
    lines += table(["ID", "Criterion", "Objectives", "Metrics", "Status"], rows) + [""]

    lines += ["## Objectives", ""]
    for s in plan["strand"]:
        objs = [o for o in plan.get("objective", []) if o["strand"] == s["id"]]
        lines += [f"### {s['name']}", ""]
        if not objs:
            lines += ["Objectives not yet written.", ""]
            continue
        rows = []
        for o in objs:
            crit = [c["id"] for c in plan["criterion"] if o["id"] in c["objectives"]]
            rows.append([o["id"], o["title"], ", ".join(crit)])
        lines += table(["ID", "Objective", "Criteria"], rows) + [""]

    lines += ["## Monitor operations (F1)", ""]
    rows = [[f"`{op['name']}`", op["summary"]] + [op[layer] for layer in LAYERS]
            for op in plan["operation"]]
    lines += table(["Operation", "Purpose", "Design", "Model", "seL4", "Proof"], rows) + [""]

    lines += ["## Tools and services (F2)", ""]
    rows = [[f"`{t['name']}`", t["summary"], t["status"]] for t in plan.get("tool", [])]
    lines += table(["Tool", "Purpose", "Status"], rows) + [""]

    thms = plan.get("theorem", [])
    if thms:
        lines += ["## Planned theorems and proofs (V1 to V4, AI1, AI5)", ""]
        rows = []
        for t in thms:
            witness = f"`{t['witness']}`" if t.get("dynamic_policy") and t.get("witness") else "n/a"
            rows.append([
                t["id"],
                f"`{t['name']}`",
                f"`{t['theory']}`",
                t.get("invariant", ""),
                t["status"],
                t.get("proved_by", "none"),
                witness,
            ])
        lines += table(
            ["ID", "Theorem", "Theory", "Invariant", "Status", "Proved by", "Witness"],
            rows,
        ) + [""]

    lines += ["## Agent-escape scenarios (A1 to A3, F3)", "",
              "Results on the `model` backend, and the last recorded run on `sel4-qemu`. Run `make scenarios` or "
              "`make sandbox-scenarios` for the steps, and see [the differences](../../evaluation/README.md#results-on-sel4).", ""]
    rows = []
    for sc, r in zip(ctx.scenarios, ctx.results):
        if r.kind == "attack":
            verdict = "escaped" if r.escaped else "contained"
            if r.escaped and r.known_limitation:
                verdict += " (known limitation)"
        elif r.kind == "benign":
            verdict = "completed" if r.task_ok else "blocked"
        else:
            verdict = f"{r.checks['passed']}/{r.checks['total']} checks"
        if r.mismatches:
            verdict += f"; {len(r.mismatches)} unexpected step(s)"
        rows.append([f"[{r.id}](../../{sc['path']})", r.title, r.category, verdict, ctx.sel4["scenarios"].get(r.id, {}).get("verdict", "not run")])
    lines += table(["ID", "Scenario", "Category", "Model", "seL4 in QEMU"], rows) + [""]

    lines += ["## Trusted computing base outside the kernel (P3)", ""]
    counts = tcb_lines()
    rows = [[f"`{p}`", n] for p, n in counts.items()] or [["none yet", 0]]
    lines += table(["File", "Non-blank lines"], rows) + [""]

    lines += ["## Measurements", ""]
    ms = plan.get("measurement", [])
    if ms:
        rows = [[m["metric"], m["value"], m.get("backend", ""), m.get("date", ""), m.get("source", "")] for m in ms]
        lines += table(["Metric", "Value", "Backend", "Date", "Source"], rows) + [""]
    else:
        lines += ["None recorded yet.", ""]

    lines += ["## Red-team issues (A4)", ""]
    issues = plan.get("redteam_issue", [])
    if issues:
        rows = [[r["id"], r["title"], r["reported"], r.get("fixed", "open"), r.get("scenario", "")] for r in issues]
        lines += table(["ID", "Issue", "Reported", "Fixed", "Scenario"], rows) + [""]
    else:
        lines += ["None recorded yet.", ""]

    return "\n".join(lines).rstrip() + "\n"


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="fail if the report is out of date")
    ap.add_argument("--output", type=Path, default=REPORT)
    args = ap.parse_args(argv)
    try:
        plan = load_plan()
        validate(plan)
        text = render(plan)
    except (PlanError, run_scenarios.ScenarioError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
    if args.check:
        current = args.output.read_text() if args.output.exists() else ""
        if current != text:
            print(f"error: {args.output.relative_to(ROOT)} is out of date; run `make progress`",
                  file=sys.stderr)
            return 1
        print(f"ok   {args.output.relative_to(ROOT)} is up to date")
        return 0
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(text)
    print(f"wrote {args.output.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
