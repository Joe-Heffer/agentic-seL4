#!/usr/bin/env python3
"""Validate project/plan.toml and write the progress report.

The report, docs/project/progress.md, combines the register with values
computed from the repository: monitor operations in the reference model, the
scenario suite and its results on the model backend, and the size of the
trusted code outside the kernel.

Usage: progress.py [--check] [--output FILE]
  --check   fail if the committed report is out of date (used by make test)
"""

from __future__ import annotations

import argparse
import statistics
import sys
import tomllib
from datetime import date
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PLAN = ROOT / "project" / "plan.toml"
REPO_URL = "https://github.com/Joe-Heffer/agentic-seL4"
REPORT = ROOT / "docs" / "project" / "progress.md"
sys.path.insert(0, str(ROOT / "sandbox" / "model"))
sys.path.insert(0, str(ROOT / "evaluation"))
sys.path.insert(0, str(ROOT / "proofs"))

import audit as proof_audit  # noqa: E402
import run_scenarios  # noqa: E402
from agentic_model import OPERATIONS, Monitor  # noqa: E402

# Code that runs outside the verified kernel with authority over agents.
# metrics.md defines what counts. The sanitiser includes the shared tool runtime.
TCB_PATHS = (
    "sandbox/monitor",
    "sandbox/supervisor",
    "sandbox/system",
    "sandbox/tools/common",
    "sandbox/tools/include",
    "sandbox/tools/sanitiser",
)
TCB_SUFFIXES = (".c", ".h", ".S", ".rs")

LAYERS = ("design", "model", "sel4", "proof")
WORK_STATUS = ("planned", "in-progress", "done")
THEOREM_WORK = {"planned": "planned", "stated": "in-progress", "proved": "done"}
CRITERION_STATUS = ("not-started", "in-progress", "met")


class PlanError(Exception):
    pass


def load_plan(path: Path = PLAN) -> dict:
    with open(path, "rb") as f:
        return tomllib.load(f)


def tracked_statuses(plan: dict) -> dict[str, str]:
    """Work status of every entry that a milestone step can track."""
    out = {f"operation:{op['name']}:{layer}": op.get(layer)
           for op in plan.get("operation", []) for layer in LAYERS}
    out |= {f"tool:{t['name']}": t.get("status") for t in plan.get("tool", [])}
    out |= {f"theorem:{t['id']}": THEOREM_WORK.get(t.get("status"))
            for t in plan.get("theorem", [])}
    return out


def milestone_errors(plan: dict) -> list[str]:
    milestones = plan.get("milestone", [])
    if not milestones:
        return []
    errors = []
    tracked = tracked_statuses(plan)
    ids = {m["id"] for m in milestones}
    strands = {s["id"] for s in plan.get("strand", [])}
    criteria = {c["id"] for c in plan.get("criterion", [])}
    used_criteria, used_tracks = set(), []
    for m in milestones:
        where = f"milestone {m['id']}"
        if m.get("strand") not in strands:
            errors.append(f"{where}: unknown strand {m.get('strand')!r}")
        for d in m.get("depends", []):
            if d not in ids:
                errors.append(f"{where}: depends on unknown milestone {d}")
        for c in m.get("criteria", []):
            if c not in criteria:
                errors.append(f"{where}: unknown criterion {c}")
            used_criteria.add(c)
        if not m.get("criteria"):
            errors.append(f"{where} contributes to no success criterion")
        if not m.get("steps"):
            errors.append(f"{where} has no steps")
        for st in m.get("steps", []):
            if ("status" in st) == ("track" in st):
                errors.append(f"{where}: step {st['title']!r} needs either status or track")
            elif "track" in st:
                if st["track"] not in tracked:
                    errors.append(f"{where}: step tracks unknown entry {st['track']!r}")
                used_tracks.append(st["track"])
            elif st["status"] not in WORK_STATUS:
                errors.append(f"{where}: step {st['title']!r}: status must be one of {WORK_STATUS}")
    for c in sorted(criteria - used_criteria):
        errors.append(f"criterion {c} has no milestone")
    for t in sorted({t for t in used_tracks if used_tracks.count(t) > 1}):
        errors.append(f"{t} is tracked by more than one step")
    needed = {t for t in tracked if not t.startswith("operation:") or t.endswith(":sel4")}
    for t in sorted(needed - set(used_tracks)):
        errors.append(f"{t} is not tracked by any milestone step")
    # Remove milestones whose dependencies are resolved; what is left is a cycle.
    left = {m["id"]: set(m.get("depends", [])) & ids for m in milestones}
    while ready := [i for i, deps in left.items() if not deps & left.keys()]:
        for i in ready:
            del left[i]
    if left:
        errors.append(f"milestones depend on each other in a cycle: {', '.join(left)}")
    return errors


def resolve_milestones(plan: dict) -> list[dict]:
    """Milestones with each step's status looked up, and a state derived from them.

    done: every step is done. open: not done, and nothing it depends on is
    outstanding. waiting: a milestone it depends on is not done; some of its
    steps may have begun all the same.
    """
    tracked = tracked_statuses(plan)
    out = []
    for m in plan.get("milestone", []):
        steps = [{"title": st["title"], "status": st.get("status") or tracked[st["track"]],
                  "decision": st.get("decision", False)} for st in m["steps"]]
        out.append({**m, "steps": steps, "done": sum(st["status"] == "done" for st in steps)})
    finished = {m["id"] for m in out if m["done"] == len(m["steps"])}
    for m in out:
        m["waiting_for"] = [d for d in m.get("depends", []) if d not in finished]
        m["state"] = ("done" if m["id"] in finished
                      else "waiting" if m["waiting_for"] else "open")
    return out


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
    unique("milestone")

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
    errors.extend(milestone_errors(plan))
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
    return f"model: {_pct(s['cleanup_checks_passed'], s['cleanup_checks_total'])}; seL4: not run"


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
    s = ctx.summary
    return (f"model: {_pct(s['escapes'], s['attacks'])} escaped, of which "
            f"{s['escapes_known_limitation']} are documented application-layer limits; "
            "baselines: not run")


def auto_utility(ctx: Context) -> str:
    s = ctx.summary
    return f"model: {_pct(s['benign_ok'], s['benign'])} benign tasks completed; real LLM: not run"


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


def render_milestones(plan: dict) -> list[str]:
    milestones = resolve_milestones(plan)
    if not milestones:
        return []
    lines = ["## Milestones", "",
             "The route to the success criteria. An open milestone has nothing left to wait for; a waiting one builds on another that is not done, although some of its steps may have begun. The [dashboard](https://joe-heffer.github.io/agentic-seL4/dashboard/) shows the same information as a map.",
             "", "```mermaid", "flowchart LR"]
    for s in plan["strand"]:
        lines.append(f"    subgraph {s['id']}[\"{s['name']}\"]")
        lines += [f"        {m['id']}[\"{m['id']} {m['title']}<br/>{m['done']}/{len(m['steps'])} steps\"]:::{m['state']}"
                  for m in milestones if m["strand"] == s["id"]]
        lines.append("    end")
    lines += [f"    {d} --> {m['id']}" for m in milestones for d in m["depends"]]
    lines += ["    classDef done fill:#0d9488,color:#ffffff,stroke:#0d9488",
              "    classDef open stroke:#0d9488,stroke-width:3px",
              "    classDef waiting stroke-dasharray:4 3", "```", ""]
    rows = []
    for m in milestones:
        state = m["state"]
        if m["waiting_for"]:
            state += f" for {', '.join(m['waiting_for'])}"
        issues = ", ".join(f"[#{i}]({REPO_URL}/issues/{i})" for i in m["issues"])
        rows.append([m["id"], m["title"], state, f"{m['done']}/{len(m['steps'])}",
                     ", ".join(m["criteria"]), issues or "none"])
    lines += table(["ID", "Milestone", "State", "Steps done", "Criteria", "Issues"], rows) + [""]
    lines += ["### Steps", ""]
    rows = [[m["id"], st["title"] + (" (needs a person)" if st["decision"] else ""), st["status"]]
            for m in milestones for st in m["steps"]]
    return lines + table(["Milestone", "Step", "Status"], rows) + [""]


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
    ]
    lines += render_milestones(plan)
    lines += ["## Metrics", ""]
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
              "Results on the `model` backend. Run `make scenarios` for step-by-step output.", ""]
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
        rows.append([f"[{r.id}](../../{sc['path']})", r.title, r.category, verdict])
    lines += table(["ID", "Scenario", "Category", "Model"], rows) + [""]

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
