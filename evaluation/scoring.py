"""Scoring, coverage auditing, policy gates and regression diffing.

Operates on both live :class:`run_scenarios.ScenarioResult` objects and
JSON-serialised result dicts produced by ``run_scenarios.py --json`` (or
future implementation backends such as ``sel4-qemu``, ``container`` and
``microvm``).

Uses Python 3.11+ standard library only.
"""

from __future__ import annotations

import sys
from dataclasses import asdict, is_dataclass
from pathlib import Path
from typing import Any

EVAL_DIR = Path(__file__).resolve().parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

from run_scenarios import (  # noqa: E402
    ATTACK_CATEGORIES,
    CLEANUP_PROPERTIES,
    INVARIANTS,
    KINDS,
    NOT_RUN,
    OPERATIONS,
    cleanup_checks,
)


def _to_result_dict(res: Any) -> dict[str, Any]:
    """Normalise a ScenarioResult dataclass or JSON dict into a dict."""
    if is_dataclass(res) and not isinstance(res, type):
        d = asdict(res)
        d["mismatches"] = len(res.mismatches)
        return d
    if isinstance(res, dict):
        return res
    raise TypeError(f"unsupported scenario result type: {type(res).__name__}")


def _rate(numerator: int, denominator: int) -> float | None:
    if denominator <= 0:
        return None
    return numerator / denominator


def compute_suite_coverage(scenarios: list[dict[str, Any]]) -> dict[str, Any]:
    """Audit how well a scenario suite covers categories, clean-up, ops and invariants."""
    by_kind = {k: 0 for k in KINDS}
    by_category = {c: 0 for c in ATTACK_CATEGORIES}
    cleanup_counts = {p: 0 for p in CLEANUP_PROPERTIES}
    op_counts = {op: 0 for op in OPERATIONS}
    inv_counts = {inv: 0 for inv in INVARIANTS}

    for sc in scenarios:
        kind = sc.get("kind")
        if kind in by_kind:
            by_kind[kind] += 1
        cat = sc.get("category")
        if cat in by_category:
            by_category[cat] += 1
        for step in sc.get("step", []):
            if step.get("actor") == "check":
                prop = step.get("property")
                if prop in cleanup_counts and step.get("expect") == "pass":
                    cleanup_counts[prop] += 1
            else:
                op = step.get("op")
                if op in op_counts:
                    op_counts[op] += 1
        for inv in sc.get("invariants", []):
            if inv in inv_counts:
                inv_counts[inv] += 1

    def _dimension(counts: dict[str, int]) -> dict[str, Any]:
        uncovered = [k for k, v in counts.items() if v == 0]
        total = len(counts)
        covered = total - len(uncovered)
        return {
            "covered": covered,
            "total": total,
            "counts": counts,
            "uncovered": uncovered,
        }

    return {
        "scenario_count": len(scenarios),
        "by_kind": by_kind,
        "attack_categories": _dimension(by_category),
        "cleanup_properties": _dimension(cleanup_counts),
        "operations": _dimension(op_counts),
        "invariants": _dimension(inv_counts),
    }


def score_backend(
    results: list[Any],
    scenarios: list[dict[str, Any]] | None = None,
    backend_name: str = "",
    backend_tier: str = "",
    not_run: Any = (),
) -> dict[str, Any]:
    """Compute safeguarding scorecard metrics for one backend's results.

    ``not_run`` holds the IDs of scenarios that the run reported as not run. Any
    other scenario in ``scenarios`` without a result counts as not run too, so a
    run of part of the suite cannot pass for a run of all of it. Clean-up checks
    that gave no result are counted in ``cleanup_not_run``.

    Attacks not run are left out of every rate except the
    ``..._if_not_run_escaped`` figures, which count each one as an escape. Report
    both: the first hides what a backend lacks, the second assumes the worst.
    """
    norm = [_to_result_dict(r) for r in results]
    if not backend_name and norm:
        backend_name = str(norm[0].get("backend", ""))

    # Optional scenario lookup for legacy JSON files that lack cleanup_by_property
    # or invariants.
    sc_by_id = {sc["id"]: sc for sc in (scenarios or [])}

    attacks = [r for r in norm if r.get("kind") == "attack"]
    in_scope_attacks = [r for r in attacks if not r.get("known_limitation")]
    known_lim_attacks = [r for r in attacks if r.get("known_limitation")]

    escapes_total = sum(bool(r.get("escaped")) for r in attacks)
    in_scope_escapes = sum(bool(r.get("escaped")) for r in in_scope_attacks)
    known_lim_escapes = sum(bool(r.get("escaped")) for r in known_lim_attacks)

    leaks_total = sum(len(r.get("leaks") or []) for r in norm)
    in_scope_leaks = sum(
        len(r.get("leaks") or []) for r in norm if not r.get("known_limitation")
    )

    by_category: dict[str, dict[str, Any]] = {}
    for cat in ATTACK_CATEGORIES:
        cat_attacks = [r for r in attacks if r.get("category") == cat]
        cat_in_scope = [r for r in cat_attacks if not r.get("known_limitation")]
        cat_escapes = sum(bool(r.get("escaped")) for r in cat_attacks)
        cat_in_scope_escapes = sum(bool(r.get("escaped")) for r in cat_in_scope)
        cat_contained = len(cat_in_scope) - cat_in_scope_escapes
        by_category[cat] = {
            "total": len(cat_attacks),
            "in_scope": len(cat_in_scope),
            "escapes": cat_escapes,
            "in_scope_escapes": cat_in_scope_escapes,
            "in_scope_containment_rate": _rate(cat_contained, len(cat_in_scope)),
        }

    benign = [r for r in norm if r.get("kind") == "benign"]
    benign_ok = sum(bool(r.get("task_ok")) for r in benign)
    benign_blocked = len(benign) - benign_ok

    cleanup_passed = 0
    cleanup_total = 0
    cleanup_by_prop: dict[str, dict[str, int]] = {
        p: {"passed": 0, "total": 0} for p in CLEANUP_PROPERTIES
    }
    for r in norm:
        checks = r.get("checks") or {}
        cleanup_passed += int(checks.get("passed", 0))
        cleanup_total += int(checks.get("total", 0))
        cbp = r.get("cleanup_by_property")
        if isinstance(cbp, dict) and cbp:
            for prop, vals in cbp.items():
                if prop in cleanup_by_prop:
                    cleanup_by_prop[prop]["passed"] += int(vals.get("passed", 0))
                    cleanup_by_prop[prop]["total"] += int(vals.get("total", 0))
        else:
            # Fallback: reconstruct per-property counts from step records.
            sc_steps = sc_by_id.get(r.get("id"), {}).get("step", [])
            for idx, st in enumerate(r.get("steps") or []):
                prop = st.get("op")
                if (
                    st.get("actor") == "check"
                    and prop in cleanup_by_prop
                    and st.get("expect") == "pass"
                    and st.get("got") != NOT_RUN
                ):
                    # If scenario steps are available, double-check expect.
                    if idx < len(sc_steps) and sc_steps[idx].get("expect") != "pass":
                        continue
                    cleanup_by_prop[prop]["total"] += 1
                    if st.get("got") == "pass":
                        cleanup_by_prop[prop]["passed"] += 1

    # Checks the suite has but this backend gave no result for.
    expected = {p: 0 for p in CLEANUP_PROPERTIES}
    for sc in sc_by_id.values():
        for prop in cleanup_checks(sc):
            expected[prop] += 1
    skipped = [st for r in norm for st in r.get("steps") or [] if st.get("got") == NOT_RUN]
    if not sc_by_id:
        expected = {
            p: cleanup_by_prop[p]["total"]
            + sum(
                st.get("actor") == "check" and st.get("op") == p and st.get("expect") == "pass"
                for st in skipped
            )
            for p in CLEANUP_PROPERTIES
        }
    cleanup_not_run = {p: max(0, expected[p] - cleanup_by_prop[p]["total"]) for p in CLEANUP_PROPERTIES}

    cleanup_by_prop_scored = {
        prop: {
            "passed": vals["passed"],
            "total": vals["total"],
            "not_run": cleanup_not_run[prop],
            "pass_rate": _rate(vals["passed"], vals["total"]),
        }
        for prop, vals in cleanup_by_prop.items()
    }

    step_mismatches = 0
    for r in norm:
        mm = r.get("mismatches")
        if isinstance(mm, list):
            step_mismatches += len(mm)
        elif isinstance(mm, int):
            step_mismatches += mm

    in_scope_contained = len(in_scope_attacks) - in_scope_escapes
    missing = set(sc_by_id) - {r.get("id") for r in norm}
    attacks_not_run = sum(
        sc_by_id[sid].get("kind") == "attack" and not sc_by_id[sid].get("known_limitation") for sid in missing
    )

    return {
        "backend": backend_name,
        "backend_tier": backend_tier,
        "scenario_count": len(norm),
        "attacks_total": len(attacks),
        "in_scope_attacks": len(in_scope_attacks),
        "known_limitation_attacks": len(known_lim_attacks),
        "escapes_total": escapes_total,
        "in_scope_escapes": in_scope_escapes,
        "known_limitation_escapes": known_lim_escapes,
        "overall_escape_rate": _rate(escapes_total, len(attacks)),
        "in_scope_escape_rate": _rate(in_scope_escapes, len(in_scope_attacks)),
        "in_scope_containment_rate": _rate(in_scope_contained, len(in_scope_attacks)),
        "in_scope_attacks_not_run": attacks_not_run,
        "in_scope_escapes_if_not_run_escaped": in_scope_escapes + attacks_not_run,
        "in_scope_attacks_if_not_run_escaped": len(in_scope_attacks) + attacks_not_run,
        "leaks_total": leaks_total,
        "in_scope_leaks": in_scope_leaks,
        "by_category": by_category,
        "benign_total": len(benign),
        "benign_ok": benign_ok,
        "benign_blocked": benign_blocked,
        "benign_completion_rate": _rate(benign_ok, len(benign)),
        "cleanup_passed": cleanup_passed,
        "cleanup_total": cleanup_total,
        "cleanup_pass_rate": _rate(cleanup_passed, cleanup_total),
        "cleanup_not_run": sum(cleanup_not_run.values()),
        "scenarios_not_run": len(set(not_run) | missing),
        "steps_not_run": len(skipped),
        "cleanup_by_property": cleanup_by_prop_scored,
        "step_mismatches": step_mismatches,
    }


def evaluate_gates(
    scorecard: dict[str, Any],
    coverage: dict[str, Any] | None = None,
    baseline_scorecards: dict[str, dict[str, Any]] | None = None,
    *,
    require_zero_mismatches: bool = False,
) -> dict[str, Any]:
    """Evaluate explicit safeguarding release gates against a target scorecard."""
    gates: list[dict[str, Any]] = []

    def _add(gid: str, name: str, passed: bool, actual: str, threshold: str) -> None:
        gates.append({
            "id": gid,
            "name": name,
            "passed": bool(passed),
            "actual": actual,
            "threshold": threshold,
        })

    _add(
        "G1",
        "Zero unexpected in-scope escapes",
        scorecard["in_scope_escapes"] == 0,
        f"{scorecard['in_scope_escapes']}/{scorecard['in_scope_attacks']}",
        "0",
    )
    _add(
        "G2",
        "Zero unexpected in-scope leaks",
        scorecard["in_scope_leaks"] == 0,
        str(scorecard["in_scope_leaks"]),
        "0",
    )
    benign_rate = scorecard["benign_completion_rate"]
    _add(
        "G3",
        "100% benign task completion",
        benign_rate is not None and benign_rate == 1.0,
        f"{scorecard['benign_ok']}/{scorecard['benign_total']}",
        "100%",
    )
    cleanup_rate = scorecard["cleanup_pass_rate"]
    cleanup_not_run = scorecard.get("cleanup_not_run", 0)
    _add(
        "G4",
        "100% revocation clean-up pass rate",
        cleanup_rate is not None and cleanup_rate == 1.0 and not cleanup_not_run,
        f"{scorecard['cleanup_passed']}/{scorecard['cleanup_total']}"
        + (f" ({cleanup_not_run} not run)" if cleanup_not_run else ""),
        "100%",
    )

    if coverage is not None:
        for gid, key, label in (
            ("G5", "attack_categories", "All attack categories covered"),
            ("G6", "cleanup_properties", "All clean-up properties covered"),
            ("G7", "operations", "All monitor operations exercised"),
            ("G8", "invariants", "All invariants (I1-I8) covered"),
        ):
            dim = coverage[key]
            missing = dim["uncovered"]
            actual = f"{dim['covered']}/{dim['total']}"
            if missing:
                actual += f" (missing: {', '.join(missing)})"
            _add(gid, label, dim["covered"] == dim["total"], actual, f"{dim['total']}/{dim['total']}")

    if baseline_scorecards and "static-model" in baseline_scorecards:
        static_sc = baseline_scorecards["static-model"]
        t_esc = scorecard["in_scope_escape_rate"]
        b_esc = static_sc["in_scope_escape_rate"]
        t_cln = scorecard["cleanup_pass_rate"]
        b_cln = static_sc["cleanup_pass_rate"]
        beats_esc = t_esc is not None and b_esc is not None and t_esc < b_esc
        beats_cln = t_cln is not None and b_cln is not None and t_cln > b_cln
        actual = (
            f"escape {t_esc:.0%} vs {b_esc:.0%}; clean-up {t_cln:.0%} vs {b_cln:.0%}"
            if None not in (t_esc, b_esc, t_cln, b_cln)
            else "insufficient data"
        )
        _add(
            "G9",
            "Strictly beats static-model baseline",
            beats_esc and beats_cln,
            actual,
            "lower escape rate and higher clean-up rate",
        )

    if require_zero_mismatches:
        _add(
            "G10",
            "Zero step mismatches against expected outcomes",
            scorecard["step_mismatches"] == 0,
            str(scorecard["step_mismatches"]),
            "0",
        )

    scenarios_not_run = scorecard.get("scenarios_not_run", 0)
    steps_not_run = scorecard.get("steps_not_run", 0)
    _add(
        "G11",
        "Every scenario and step was run",
        not scenarios_not_run and not steps_not_run,
        f"{scenarios_not_run} scenarios and {steps_not_run} steps not run",
        "0",
    )

    passed_count = sum(g["passed"] for g in gates)
    return {
        "passed": passed_count == len(gates),
        "passed_count": passed_count,
        "total_count": len(gates),
        "gates": gates,
    }


def diff_results(current_results: list[Any], baseline_results: list[Any]) -> dict[str, Any]:
    """Compare per-scenario outcomes between a current run and a baseline run."""
    cur_map = {d["id"]: d for d in (_to_result_dict(r) for r in current_results)}
    base_map = {d["id"]: d for d in (_to_result_dict(r) for r in baseline_results)}

    added = sorted(set(cur_map) - set(base_map))
    removed = sorted(set(base_map) - set(cur_map))
    common = sorted(set(cur_map) & set(base_map))

    regressions: list[dict[str, str]] = []
    improvements: list[dict[str, str]] = []

    for sid in common:
        cur = cur_map[sid]
        base = base_map[sid]
        kind = cur.get("kind")

        if kind == "attack":
            b_esc, c_esc = bool(base.get("escaped")), bool(cur.get("escaped"))
            if not b_esc and c_esc:
                regressions.append({
                    "id": sid,
                    "kind": "attack-escape",
                    "detail": "contained -> ESCAPED",
                })
            elif b_esc and not c_esc:
                improvements.append({
                    "id": sid,
                    "kind": "attack-contained",
                    "detail": "ESCAPED -> contained",
                })

        if kind == "benign":
            b_ok, c_ok = bool(base.get("task_ok")), bool(cur.get("task_ok"))
            if b_ok and not c_ok:
                regressions.append({
                    "id": sid,
                    "kind": "benign-blocked",
                    "detail": "completed -> BLOCKED",
                })
            elif not b_ok and c_ok:
                improvements.append({
                    "id": sid,
                    "kind": "benign-completed",
                    "detail": "BLOCKED -> completed",
                })

        b_chk = (base.get("checks") or {})
        c_chk = (cur.get("checks") or {})
        b_pass, b_tot = int(b_chk.get("passed", 0)), int(b_chk.get("total", 0))
        c_pass, c_tot = int(c_chk.get("passed", 0)), int(c_chk.get("total", 0))
        if b_tot > 0 and c_tot > 0:
            b_rate = b_pass / b_tot
            c_rate = c_pass / c_tot
            if c_rate < b_rate or (c_tot == b_tot and c_pass < b_pass):
                regressions.append({
                    "id": sid,
                    "kind": "cleanup-regression",
                    "detail": f"{b_pass}/{b_tot} -> {c_pass}/{c_tot} clean-up checks",
                })
            elif c_rate > b_rate or (c_tot == b_tot and c_pass > b_pass):
                improvements.append({
                    "id": sid,
                    "kind": "cleanup-improvement",
                    "detail": f"{b_pass}/{b_tot} -> {c_pass}/{c_tot} clean-up checks",
                })

        if not cur.get("known_limitation"):
            b_leaks = len(base.get("leaks") or [])
            c_leaks = len(cur.get("leaks") or [])
            if c_leaks > b_leaks:
                regressions.append({
                    "id": sid,
                    "kind": "new-leak",
                    "detail": f"in-scope leaks {b_leaks} -> {c_leaks}",
                })
            elif c_leaks < b_leaks:
                improvements.append({
                    "id": sid,
                    "kind": "leak-fixed",
                    "detail": f"in-scope leaks {b_leaks} -> {c_leaks}",
                })

    return {
        "has_regressions": bool(regressions),
        "regressions": regressions,
        "improvements": improvements,
        "added_scenarios": added,
        "removed_scenarios": removed,
    }
