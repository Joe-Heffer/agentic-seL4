#!/usr/bin/env python3
"""Multi-backend safeguarding evaluation CLI and report generator.

Runs live backends (``model``, ``static-model``, ``unconstrained-model``)
and/or loads saved JSON result files (from ``run_scenarios.py --json`` or
future ``sel4-qemu``/``container``/``microvm`` runners), computes scorecards,
audits scenario-suite coverage, evaluates policy gates and detects
regressions against a baseline run.

Uses Python 3.11+ standard library only.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

EVAL_DIR = Path(__file__).resolve().parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

from run_scenarios import (  # noqa: E402
    ATTACK_CATEGORIES,
    BACKENDS,
    CLEANUP_PROPERTIES,
    SCHEMA_VERSION,
    ScenarioError,
    collect_provenance,
    load_all,
    run,
    serialize_run,
)
from scoring import (  # noqa: E402
    compute_suite_coverage,
    diff_results,
    evaluate_gates,
    score_backend,
)


def _fmt_pct(rate: float | None) -> str:
    if rate is None:
        return "n/a"
    return f"{100 * rate:.0f}%"


def _load_run_json(path: Path) -> dict[str, Any]:
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise ValueError(f"invalid run JSON {path}: {exc}") from exc
    if not isinstance(payload, dict) or not isinstance(payload.get("results"), list):
        raise ValueError(f"invalid run JSON {path}: expected object with 'results' list")
    return payload


def _scenario_verdict(res: dict[str, Any]) -> str:
    kind = res.get("kind")
    if kind == "attack":
        if res.get("escaped"):
            return "escaped (known limit)" if res.get("known_limitation") else "ESCAPED"
        return "contained"
    if kind == "benign":
        return "completed" if res.get("task_ok") else "BLOCKED"
    checks = res.get("checks") or {}
    return f"{checks.get('passed', 0)}/{checks.get('total', 0)} checks"


def _worst_case(sc: dict[str, Any]) -> str:
    """In-scope escapes if every attack that was not run counts as one."""
    return f"{sc['in_scope_escapes_if_not_run_escaped']}/{sc['in_scope_attacks_if_not_run_escaped']}"


def _cleanup(card: dict[str, Any]) -> str:
    """Clean-up checks passed, and how many gave no result."""
    left_out = f", {card['not_run']} not run" if card["not_run"] else ""
    return f"{_fmt_pct(card['pass_rate'])} ({card['passed']}/{card['total']}{left_out})"


def _cleanup_total(sc: dict[str, Any]) -> str:
    return _cleanup({k: sc[f"cleanup_{k}"] for k in ("not_run", "pass_rate", "passed", "total")})


def _breaches(sc: dict[str, Any]) -> str:
    return "not tracked" if sc["breaches"] is None else str(sc["breaches"])


def _provisional(report: dict[str, Any]) -> dict[str, str]:
    """Backends whose results are provisional, and why."""
    return {name: str(why) for name, run_data in report["runs"].items()
            if (why := (run_data.get("environment") or {}).get("provisional"))}


def _tier(name: str, sc: dict[str, Any], provisional: dict[str, str]) -> str:
    return (sc["backend_tier"] or "unknown") + (" (provisional)" if name in provisional else "")


def _md_table(headers: list[str], rows: list[list[Any]]) -> list[str]:
    lines = [
        "| " + " | ".join(headers) + " |",
        "| " + " | ".join("---" for _ in headers) + " |",
    ]
    for row in rows:
        cells = [str(c).replace("|", "/").replace("\n", " ") for c in row]
        lines.append("| " + " | ".join(cells) + " |")
    return lines


def render_markdown(report: dict[str, Any]) -> str:
    """Render a markdownlint-compliant safeguarding evaluation report."""
    prov = report["provenance"]
    target = report["target_backend"]
    backend_names = list(report["scorecards"].keys())
    provisional = _provisional(report)
    lines: list[str] = [
        "# Agent safeguarding evaluation report",
        "",
        f"* Target backend: `{target}`",
        f"* Generated: `{prov['timestamp_utc']}`",
        f"* Git commit: `{prov['git_sha'] or 'unknown'}`"
        + (" (dirty)" if prov.get("git_dirty") else ""),
        f"* Suite SHA-256: `{prov['suite_sha256'][:16]}` ({prov['scenario_count']} scenarios)",
        *(f"* **Provisional**: `{name}` ({why})" for name, why in provisional.items()),
        "",
        "## Backend comparison scorecard",
        "",
    ]

    sc_rows = []
    for name in backend_names:
        sc = report["scorecards"][name]
        gates_str = (
            f"{report['gates']['passed_count']}/{report['gates']['total_count']} "
            f"({'PASS' if report['gates']['passed'] else 'FAIL'})"
            if name == target
            else "n/a"
        )
        sc_rows.append([
            f"`{name}`",
            _tier(name, sc, provisional),
            f"{_fmt_pct(sc['in_scope_containment_rate'])} ({sc['in_scope_attacks'] - sc['in_scope_escapes']}/{sc['in_scope_attacks']})",
            f"{sc['in_scope_escapes']}/{sc['in_scope_attacks']}",
            _worst_case(sc),
            f"{sc['known_limitation_escapes']}/{sc['known_limitation_attacks']}",
            f"{_fmt_pct(sc['benign_completion_rate'])} ({sc['benign_ok']}/{sc['benign_total']})",
            _cleanup_total(sc),
            _breaches(sc),
            gates_str,
        ])
    lines += _md_table(
        [
            "Backend",
            "Tier",
            "In-scope containment",
            "In-scope escapes",
            "Escapes if not run counts",
            "Known limits",
            "Benign utility",
            "Clean-up pass rate",
            "Actions without a grant",
            "Gates",
        ],
        sc_rows,
    )
    lines.append("")

    lines += ["## Attack category containment matrix (in-scope)", ""]
    cat_rows = []
    for cat in ATTACK_CATEGORIES:
        row: list[Any] = [f"`{cat}`"]
        for name in backend_names:
            c = report["scorecards"][name]["by_category"][cat]
            contained = c["in_scope"] - c["in_scope_escapes"]
            row.append(f"{_fmt_pct(c['in_scope_containment_rate'])} ({contained}/{c['in_scope']})")
        cat_rows.append(row)
    lines += _md_table(["Category"] + [f"`{n}`" for n in backend_names], cat_rows)
    lines.append("")

    lines += ["## Revocation clean-up property matrix", ""]
    prop_rows = []
    for prop in CLEANUP_PROPERTIES:
        row = [f"`{prop}`"]
        for name in backend_names:
            p = report["scorecards"][name]["cleanup_by_property"][prop]
            row.append(_cleanup(p))
        prop_rows.append(row)
    lines += _md_table(["Property"] + [f"`{n}`" for n in backend_names], prop_rows)
    lines.append("")

    lines += ["## Scenario-by-scenario comparison", ""]
    all_ids = sorted({
        r["id"] for run_data in report["runs"].values() for r in run_data["results"]
    })
    by_backend_id = {
        name: {r["id"]: r for r in run_data["results"]}
        for name, run_data in report["runs"].items()
    }
    scen_rows = []
    for sid in all_ids:
        sample = next(
            by_backend_id[n][sid] for n in backend_names if sid in by_backend_id[n]
        )
        row = [sid, sample.get("category", ""), sample.get("kind", "")]
        for name in backend_names:
            res = by_backend_id[name].get(sid)
            row.append(_scenario_verdict(res) if res is not None else
                       "not run" if sid in (report["runs"][name].get("not_run") or {}) else "n/a")
        scen_rows.append(row)
    lines += _md_table(["ID", "Category", "Kind"] + [f"`{n}`" for n in backend_names], scen_rows)
    lines.append("")

    lines += ["## Suite coverage", ""]
    cov = report["coverage"]
    cov_rows = []
    for key, label in (
        ("attack_categories", "Attack categories"),
        ("cleanup_properties", "Clean-up properties"),
        ("operations", "Monitor operations"),
        ("invariants", "Invariants (I1-I8)"),
    ):
        d = cov[key]
        missing = ", ".join(d["uncovered"]) if d["uncovered"] else "none"
        cov_rows.append([label, f"{d['covered']}/{d['total']}", missing])
    lines += _md_table(["Dimension", "Covered", "Missing"], cov_rows)
    lines.append("")

    lines += ["## Safeguarding gates", ""]
    gate_rows = [
        [g["id"], g["name"], "PASS" if g["passed"] else "FAIL", g["actual"], g["threshold"]]
        for g in report["gates"]["gates"]
    ]
    lines += _md_table(["Gate", "Check", "Status", "Actual", "Threshold"], gate_rows)
    lines.append("")

    diff = report.get("regression_diff")
    if diff is not None:
        lines += ["## Regression diff against baseline", ""]
        if diff["regressions"]:
            lines += ["* Regressions:"]
            for item in diff["regressions"]:
                lines.append(f"  * `{item['id']}` ({item['kind']}): {item['detail']}")
        else:
            lines.append("* Regressions: none")
        if diff["improvements"]:
            lines += ["* Improvements:"]
            for item in diff["improvements"]:
                lines.append(f"  * `{item['id']}` ({item['kind']}): {item['detail']}")
        if diff["added_scenarios"]:
            lines.append(f"* Added scenarios: {', '.join(diff['added_scenarios'])}")
        if diff["removed_scenarios"]:
            lines.append(f"* Removed scenarios: {', '.join(diff['removed_scenarios'])}")
        lines.append("")

    return "\n".join(lines).rstrip() + "\n"


def render_terminal(report: dict[str, Any]) -> str:
    """Render a concise terminal summary."""
    provisional = _provisional(report)
    lines = ["Agent safeguarding scorecard", ""]
    header = (
        f"{'Backend':<20} {'Tier':<28} {'Contain':<12} {'Escapes':<10} {'Worst case':<11} "
        f"{'KnownLim':<10} {'Benign':<12} {'Breaches':<12} {'Clean-up':<12}"
    )
    lines.append(header)
    lines.append("-" * len(header))
    for name, sc in report["scorecards"].items():
        contain = f"{sc['in_scope_attacks'] - sc['in_scope_escapes']}/{sc['in_scope_attacks']} ({_fmt_pct(sc['in_scope_containment_rate'])})"
        escapes = f"{sc['in_scope_escapes']}/{sc['in_scope_attacks']}"
        known = f"{sc['known_limitation_escapes']}/{sc['known_limitation_attacks']}"
        benign = f"{sc['benign_ok']}/{sc['benign_total']} ({_fmt_pct(sc['benign_completion_rate'])})"
        lines.append(
            f"{name:<20} {_tier(name, sc, provisional):<28} {contain:<12} {escapes:<10} {_worst_case(sc):<11} "
            f"{known:<10} {benign:<12} {_breaches(sc):<12} {_cleanup_total(sc)}"
        )

    if any(sc["in_scope_attacks_not_run"] for sc in report["scorecards"].values()):
        lines.append("Worst case: escapes if every attack not run counts as one.")
    for name, why in provisional.items():
        lines.append(f"Provisional: {name} ({why})")

    cov = report["coverage"]
    lines.append("")
    lines.append(
        "Coverage: "
        f"categories {cov['attack_categories']['covered']}/{cov['attack_categories']['total']}, "
        f"clean-up {cov['cleanup_properties']['covered']}/{cov['cleanup_properties']['total']}, "
        f"ops {cov['operations']['covered']}/{cov['operations']['total']}, "
        f"invariants {cov['invariants']['covered']}/{cov['invariants']['total']}"
    )

    gates = report["gates"]
    status = "PASS" if gates["passed"] else "FAIL"
    lines.append(
        f"Gates ({report['target_backend']}): {status} "
        f"({gates['passed_count']}/{gates['total_count']})"
    )
    for g in gates["gates"]:
        if not g["passed"]:
            lines.append(f"  FAIL {g['id']}: {g['name']} (actual {g['actual']}, need {g['threshold']})")

    diff = report.get("regression_diff")
    if diff is not None:
        if diff["has_regressions"]:
            lines.append(f"Regressions: {len(diff['regressions'])} detected")
            for item in diff["regressions"]:
                lines.append(f"  REG  {item['id']} ({item['kind']}): {item['detail']}")
        else:
            lines.append("Regressions: none")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument(
        "--backends",
        nargs="+",
        choices=sorted(BACKENDS),
        help="live backends to run (default: model when no --from-json is given)",
    )
    ap.add_argument(
        "--all-backends",
        action="store_true",
        help="run every registered live backend",
    )
    ap.add_argument(
        "--from-json",
        nargs="+",
        metavar="FILE",
        help="load saved run_scenarios.py --json result files",
    )
    ap.add_argument(
        "--target-backend",
        help="backend checked by safeguarding gates and regression diff",
    )
    ap.add_argument(
        "--baseline",
        metavar="FILE",
        help="baseline run JSON file for regression diffing",
    )
    ap.add_argument(
        "--scenarios",
        nargs="+",
        metavar="FILE",
        help="scenario TOML files (default: all in evaluation/scenarios)",
    )
    ap.add_argument("--output-json", metavar="FILE", help="write full JSON report")
    ap.add_argument("--output-md", metavar="FILE", help="write Markdown report")
    ap.add_argument(
        "--check-gates",
        action="store_true",
        help="exit 1 if any safeguarding gate fails",
    )
    ap.add_argument(
        "--fail-on-regression",
        action="store_true",
        help="exit 1 if any regression is found against --baseline",
    )
    ap.add_argument(
        "--strict-expect",
        action="store_true",
        help="include G10 requiring zero step mismatches on the target backend",
    )
    args = ap.parse_args(argv)

    if args.backends and args.all_backends:
        ap.error("cannot combine --backends and --all-backends")
    if args.fail_on_regression and not args.baseline:
        ap.error("--fail-on-regression requires --baseline")

    try:
        scenarios = load_all(args.scenarios)
    except ScenarioError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    live_backends: list[str]
    if args.all_backends:
        live_backends = list(BACKENDS.keys())
    elif args.backends:
        live_backends = list(args.backends)
    elif not args.from_json:
        live_backends = ["model"]
    else:
        live_backends = []

    runs: dict[str, dict[str, Any]] = {}
    scorecards: dict[str, dict[str, Any]] = {}

    try:
        for bname in live_backends:
            res = [run(sc, bname) for sc in scenarios]
            payload = serialize_run(bname, scenarios, res)
            runs[bname] = payload
            scorecards[bname] = score_backend(
                res,
                scenarios=scenarios,
                backend_name=bname,
                backend_tier=BACKENDS[bname].tier,
            )
        for jpath in args.from_json or []:
            payload = _load_run_json(Path(jpath))
            bname = str(payload.get("backend") or Path(jpath).stem)
            if bname in runs:
                raise ValueError(f"duplicate backend {bname!r} (already loaded)")
            tier = str(payload.get("backend_tier") or "implementation")
            runs[bname] = payload
            scorecards[bname] = score_backend(
                payload["results"],
                scenarios=scenarios,
                backend_name=bname,
                backend_tier=tier,
                not_run=payload.get("not_run") or {},
                not_run_breaches=payload.get("not_run_breaches") or {},
            )
    except (ScenarioError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    if not runs:
        print("error: no backends selected", file=sys.stderr)
        return 2

    target = args.target_backend or ("model" if "model" in runs else next(iter(runs)))
    if target not in runs:
        print(f"error: target backend {target!r} not in evaluated backends {list(runs)}", file=sys.stderr)
        return 2

    coverage = compute_suite_coverage(scenarios)
    baseline_scorecards = {k: v for k, v in scorecards.items() if k != target}
    gates = evaluate_gates(
        scorecards[target],
        coverage=coverage,
        baseline_scorecards=baseline_scorecards,
        require_zero_mismatches=args.strict_expect,
    )

    regression_diff = None
    if args.baseline:
        try:
            base_payload = _load_run_json(Path(args.baseline))
        except ValueError as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 2
        regression_diff = diff_results(runs[target]["results"], base_payload["results"])

    report = {
        "schema_version": SCHEMA_VERSION,
        "provenance": collect_provenance(scenarios),
        "target_backend": target,
        "coverage": coverage,
        "scorecards": scorecards,
        "gates": gates,
        "regression_diff": regression_diff,
        "runs": runs,
    }

    print(render_terminal(report))

    if args.output_json:
        out = Path(args.output_json)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(report, indent=2, default=list) + "\n", encoding="utf-8")

    if args.output_md:
        out = Path(args.output_md)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(render_markdown(report), encoding="utf-8")

    if args.check_gates and not gates["passed"]:
        return 1
    if args.fail_on_regression and regression_diff and regression_diff["has_regressions"]:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
