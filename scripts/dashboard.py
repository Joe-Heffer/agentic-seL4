#!/usr/bin/env python3
"""Write the project dashboard, one HTML file generated from project/plan.toml.

The page shows the same facts as docs/project/progress.md, arranged around the
milestones. scripts/build_docs.py adds it to the documentation site. The layout
and behaviour are in docs-site/dashboard.html; this script supplies the data.

Usage: dashboard.py [--output FILE] [--pulls FILE]
  --pulls   JSON list of open pull requests (GitHub REST format), shown when
            the page cannot reach GitHub itself
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import progress  # noqa: E402

TEMPLATE = progress.ROOT / "docs-site" / "dashboard.html"
OUTPUT = progress.ROOT / ".docs-build" / "dashboard.html"
PLACEHOLDER = "/*DATA*/null"


def place(milestones: list[dict], strands: list[str]) -> dict[str, tuple[int, int]]:
    """Return a (column, row) for each milestone, so that arrows run rightwards.

    The column is the longest chain of dependencies behind the milestone. Each
    strand has its own rows, and so does each unconnected group within it.
    """
    by_id = {m["id"]: m for m in milestones}
    column: dict[str, int] = {}

    def col(i: str) -> int:
        if i not in column:
            column[i] = max((col(d) + 1 for d in by_id[i]["depends"]), default=0)
        return column[i]

    group: dict[str, str] = {i: i for i in by_id}

    def root(i: str) -> str:
        while group[i] != i:
            i = group[i]
        return i

    for m in milestones:
        for d in m["depends"]:
            if by_id[d]["strand"] == m["strand"]:
                group[root(m["id"])] = root(d)

    placed: dict[str, tuple[int, int]] = {}
    first_row = 0
    for strand in strands:
        members = [m for m in milestones if m["strand"] == strand]
        for g in dict.fromkeys(root(m["id"]) for m in members):
            taken: set[tuple[int, int]] = set()
            for m in sorted((m for m in members if root(m["id"]) == g), key=lambda m: col(m["id"])):
                rows = [placed[d][1] for d in m["depends"] if d in placed and by_id[d]["strand"] == strand]
                row = min(rows, default=first_row)
                while (col(m["id"]), row) in taken:
                    row += 1
                taken.add((col(m["id"]), row))
                placed[m["id"]] = (col(m["id"]), row)
            first_row = max(r for _, r in taken) + 1
    return placed


def build_data(plan: dict, pulls: list[dict] | None = None) -> dict:
    ctx = progress.Context(plan)
    milestones = progress.resolve_milestones(plan)
    places = place(milestones, [s["id"] for s in plan["strand"]])
    s = ctx.summary
    return {
        "updated": str(plan["project"]["updated"]),
        "repo": progress.REPO_URL,
        "strands": [{"id": x["id"], "name": x["name"]} for x in plan["strand"]],
        "milestones": [
            {k: m[k] for k in ("id", "strand", "title", "outcome", "depends", "criteria",
                               "issues", "steps", "done", "state", "waiting_for")}
            | {"col": places[m["id"]][0], "row": places[m["id"]][1]}
            for m in milestones
        ],
        "criteria": [{"id": c["id"], "title": c["title"], "status": c["status"],
                      "metrics": c["metrics"]} for c in plan["criterion"]],
        "operations": [{"name": o["name"]} | {layer: o[layer] for layer in progress.LAYERS}
                       for o in plan["operation"]],
        "tools": [{"name": t["name"], "status": t["status"]} for t in plan.get("tool", [])],
        "theorems": [{"id": t["id"], "name": t["name"], "summary": t.get("summary", ""),
                      "status": t["status"]} for t in plan.get("theorem", [])],
        "scenarios": {k: s[k] for k in ("attacks", "escapes", "escapes_known_limitation", "benign",
                                        "benign_ok", "cleanup_checks_passed", "cleanup_checks_total")},
        "sorries": len(ctx.proof_audit.sorries),
        "metrics": [{"id": m["id"], "group": m["group"], "name": m["name"],
                     "value": progress.metric_value(ctx, m), "target": m["target"]}
                    for m in plan["metric"]],
        "pulls": [{"number": p["number"], "title": p["title"], "body": p.get("body") or "",
                   "draft": bool(p.get("draft"))} for p in pulls or []],
    }


def render(data: dict, template: str) -> str:
    if template.count(PLACEHOLDER) != 1:
        raise ValueError(f"the template must contain {PLACEHOLDER!r} exactly once")
    # "<" is escaped so that no value can close the script element.
    text = json.dumps(data, ensure_ascii=False, sort_keys=True).replace("<", "\\u003c")
    return template.replace(PLACEHOLDER, text)


def write(output: Path = OUTPUT, pulls: list[dict] | None = None) -> None:
    plan = progress.load_plan()
    progress.validate(plan)
    html = render(build_data(plan, pulls), TEMPLATE.read_text(encoding="utf-8"))
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(html, encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--output", type=Path, default=OUTPUT)
    ap.add_argument("--pulls", type=Path)
    args = ap.parse_args(argv)
    try:
        write(args.output, json.loads(args.pulls.read_text(encoding="utf-8")) if args.pulls else None)
    except (progress.PlanError, progress.run_scenarios.ScenarioError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
    print(f"wrote {args.output}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
