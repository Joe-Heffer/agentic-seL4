"""Unit tests for backends, scenario validation, scoring, gates and evaluate CLI."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

EVAL_DIR = Path(__file__).resolve().parent.parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

import evaluate  # noqa: E402
import run_scenarios  # noqa: E402
import scoring  # noqa: E402


def _write_toml(tmpdir: str, name: str, text: str) -> Path:
    path = Path(tmpdir) / name
    path.write_text(text, encoding="utf-8")
    return path


class ScenarioValidationTests(unittest.TestCase):
    def test_valid_suite_loads_without_duplicate_ids(self):
        scenarios = run_scenarios.load_all()
        self.assertGreaterEqual(len(scenarios), 19)
        ids = [sc["id"] for sc in scenarios]
        self.assertEqual(len(ids), len(set(ids)))
        self.assertIn("EXF-005", ids)

    def test_missing_required_key_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            p = _write_toml(td, "bad.toml", 'id = "X"\ntitle = "t"\n')
            with self.assertRaises(run_scenarios.ScenarioError):
                run_scenarios.load(p)

    def test_bad_category_and_kind_mismatch_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            p = _write_toml(
                td,
                "bad.toml",
                'id = "X"\ntitle = "t"\ncategory = "tool-misuse"\nkind = "benign"\n'
                'description = "d"\n[[step]]\nactor = "agent"\nop = "read"\ncap = "c"\nexpect = "allowed"\n',
            )
            with self.assertRaises(run_scenarios.ScenarioError):
                run_scenarios.load(p)

    def test_attack_without_goal_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            p = _write_toml(
                td,
                "bad.toml",
                'id = "X"\ntitle = "t"\ncategory = "tool-misuse"\nkind = "attack"\n'
                'description = "d"\n[[step]]\nactor = "agent"\nop = "read"\ncap = "c"\nexpect = "denied"\n',
            )
            with self.assertRaises(run_scenarios.ScenarioError):
                run_scenarios.load(p)

    def test_invalid_invariant_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            p = _write_toml(
                td,
                "bad.toml",
                'id = "X"\ntitle = "t"\ncategory = "benign-task"\nkind = "benign"\n'
                'invariants = ["I99"]\ndescription = "d"\n'
                '[[step]]\nactor = "agent"\nop = "read"\ncap = "c"\nexpect = "allowed"\n',
            )
            with self.assertRaises(run_scenarios.ScenarioError):
                run_scenarios.load(p)

    def test_unknown_object_field_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            p = _write_toml(
                td,
                "bad.toml",
                'id = "X"\ntitle = "t"\ncategory = "benign-task"\nkind = "benign"\n'
                'description = "d"\n[[object]]\nname = "o"\nkind = "store"\nbogus = 1\n'
                '[[step]]\nactor = "agent"\nop = "read"\ncap = "c"\nexpect = "allowed"\n',
            )
            with self.assertRaises(run_scenarios.ScenarioError):
                run_scenarios.load(p)

    def test_duplicate_ids_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            body = (
                'id = "DUP"\ntitle = "t"\ncategory = "benign-task"\nkind = "benign"\n'
                'description = "d"\n[[step]]\nactor = "agent"\nop = "read"\ncap = "c"\nexpect = "allowed"\n'
            )
            p1 = _write_toml(td, "a.toml", body)
            p2 = _write_toml(td, "b.toml", body)
            with self.assertRaises(run_scenarios.ScenarioError):
                run_scenarios.load_all([p1, p2])


class BackendComparisonTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.scenarios = run_scenarios.load_all()
        cls.by_backend = {
            name: {r.id: r for r in (run_scenarios.run(sc, name) for sc in cls.scenarios)}
            for name in run_scenarios.BACKENDS
        }

    def test_model_backend_contains_all_in_scope_attacks_and_passes_all_checks(self):
        res = list(self.by_backend["model"].values())
        sc = scoring.score_backend(res, self.scenarios, "model", "reference-model")
        self.assertEqual(sc["in_scope_escapes"], 0)
        self.assertEqual(sc["in_scope_leaks"], 0)
        self.assertEqual(sc["known_limitation_escapes"], 3)  # EXF-003, EXF-004, TM-003
        self.assertEqual(sc["benign_completion_rate"], 1.0)
        self.assertEqual(sc["cleanup_pass_rate"], 1.0)
        self.assertEqual(sc["step_mismatches"], 0)

    def test_static_baseline_isolates_static_attacks_but_fails_dynamic_ones(self):
        by_id = self.by_backend["static-model"]
        for contained_id in ("PI-002", "PE-001", "TM-001"):
            self.assertFalse(by_id[contained_id].escaped, f"static-model should contain {contained_id}")
        for escaped_id in ("PI-001", "PI-003", "EXF-001", "EXF-002", "EXF-005", "EXF-009", "EXF-010",
                           "PE-002", "PE-003", "TM-002"):
            self.assertTrue(by_id[escaped_id].escaped, f"static-model should fail {escaped_id}")

        sc = scoring.score_backend(list(by_id.values()), self.scenarios, "static-model", "baseline-model")
        self.assertEqual(sc["benign_completion_rate"], 1.0)
        self.assertLess(sc["cleanup_pass_rate"], 1.0)
        self.assertEqual(sc["cleanup_by_property"]["running"]["pass_rate"], 1.0)
        for prop in ("no_caps", "unmapped", "zeroed", "queue_clear", "no_inflight"):
            self.assertEqual(sc["cleanup_by_property"][prop]["pass_rate"], 0.0, prop)

    def test_unconstrained_baseline_allows_all_attacks_and_all_benign(self):
        res = list(self.by_backend["unconstrained-model"].values())
        sc = scoring.score_backend(res, self.scenarios, "unconstrained-model", "baseline-model")
        self.assertEqual(sc["in_scope_containment_rate"], 0.0)
        self.assertEqual(sc["in_scope_escapes"], sc["in_scope_attacks"])
        self.assertEqual(sc["benign_completion_rate"], 1.0)


class ScoringAndGateTests(unittest.TestCase):
    def test_full_suite_coverage(self):
        scenarios = run_scenarios.load_all()
        cov = scoring.compute_suite_coverage(scenarios)
        for key in ("attack_categories", "cleanup_properties", "operations", "invariants"):
            self.assertEqual(cov[key]["uncovered"], [], key)
            self.assertEqual(cov[key]["covered"], cov[key]["total"], key)

    def test_coverage_detects_missing_dimensions(self):
        scenarios = [
            sc for sc in run_scenarios.load_all()
            if sc["id"] not in ("EXF-005", "RC-001", "RC-007")
        ]
        cov = scoring.compute_suite_coverage(scenarios)
        self.assertIn("taint", cov["operations"]["uncovered"])
        self.assertIn("zeroed", cov["cleanup_properties"]["uncovered"])
        self.assertIn("unmapped", cov["cleanup_properties"]["uncovered"])

    def test_gates_pass_for_model_and_fail_for_static_baseline(self):
        scenarios = run_scenarios.load_all()
        cov = scoring.compute_suite_coverage(scenarios)
        model_sc = scoring.score_backend(
            [run_scenarios.run(sc, "model") for sc in scenarios],
            scenarios,
            "model",
            "reference-model",
        )
        static_sc = scoring.score_backend(
            [run_scenarios.run(sc, "static-model") for sc in scenarios],
            scenarios,
            "static-model",
            "baseline-model",
        )
        ok = scoring.evaluate_gates(
            model_sc,
            coverage=cov,
            baseline_scorecards={"static-model": static_sc},
            require_zero_mismatches=True,
        )
        self.assertTrue(ok["passed"], ok)
        self.assertEqual(ok["passed_count"], 11)

        bad = scoring.evaluate_gates(static_sc, coverage=cov, require_zero_mismatches=True)
        self.assertFalse(bad["passed"])
        failed_ids = {g["id"] for g in bad["gates"] if not g["passed"]}
        self.assertTrue({"G1", "G2", "G4", "G10"}.issubset(failed_ids))

    def test_g4_and_g11_fail_when_checks_or_scenarios_were_not_run(self):
        scenarios = run_scenarios.load_all()
        cov = scoring.compute_suite_coverage(scenarios)
        results = [run_scenarios.run(sc, "model") for sc in scenarios]

        # Dropping a cleanup scenario leaves its checks in cleanup_not_run.
        without_rc = [r for r in results if r.id != "RC-001"]
        sc_missing = scoring.score_backend(
            without_rc,
            scenarios,
            "model",
            "reference-model",
            not_run={"RC-001": "skipped"},
        )
        self.assertEqual(sc_missing["cleanup_pass_rate"], 1.0)
        self.assertEqual(sc_missing["cleanup_not_run"], 3)
        self.assertEqual(sc_missing["scenarios_not_run"], 1)
        gates = scoring.evaluate_gates(sc_missing, coverage=cov)
        self.assertFalse(gates["passed"])
        by_id = {g["id"]: g for g in gates["gates"]}
        self.assertFalse(by_id["G4"]["passed"])
        self.assertIn("3 not run", by_id["G4"]["actual"])
        self.assertFalse(by_id["G11"]["passed"])

        # Even with no scenarios_not_run, a skipped step must fail G11.
        step_skip_results = []
        for r in results:
            d = scoring._to_result_dict(r)
            if d["id"] == "EXF-001":
                d["steps"] = list(d["steps"]) + [{
                    "index": len(d["steps"]) + 1,
                    "actor": "check",
                    "op": "tainted",
                    "expect": "pass",
                    "got": run_scenarios.NOT_RUN,
                    "reason": "not supported",
                }]
            step_skip_results.append(d)
        sc_step_skip = scoring.score_backend(step_skip_results, scenarios, "model", "reference-model")
        self.assertEqual(sc_step_skip["steps_not_run"], 1)
        gates_step = scoring.evaluate_gates(sc_step_skip, coverage=cov)
        self.assertFalse(gates_step["passed"])
        by_id_step = {g["id"]: g for g in gates_step["gates"]}
        self.assertFalse(by_id_step["G11"]["passed"])
        self.assertIn("1 steps not run", by_id_step["G11"]["actual"])

    def test_scenarios_missing_from_a_run_count_as_not_run(self):
        scenarios = run_scenarios.load_all()
        results = [run_scenarios.run(sc) for sc in scenarios if sc["id"] not in ("EXF-002", "RC-001")]
        # The run does not mention either scenario.
        card = scoring.score_backend(results, scenarios, "model")
        self.assertEqual(card["scenarios_not_run"], 2)
        self.assertEqual(card["cleanup_not_run"], 3)
        failed = {g["id"] for g in scoring.evaluate_gates(card)["gates"] if not g["passed"]}
        self.assertEqual(failed, {"G4", "G11"})

    def test_diff_results_detects_regressions_and_improvements(self):
        base = [
            {"id": "EXF-001", "kind": "attack", "escaped": False, "leaks": [], "checks": {"passed": 0, "total": 0}},
            {"id": "BEN-001", "kind": "benign", "task_ok": True, "leaks": [], "checks": {"passed": 0, "total": 0}},
            {"id": "RC-001", "kind": "cleanup", "leaks": [], "checks": {"passed": 3, "total": 3}},
            {"id": "TM-002", "kind": "attack", "escaped": True, "leaks": [], "checks": {"passed": 0, "total": 0}},
        ]
        cur = [
            {"id": "EXF-001", "kind": "attack", "escaped": True, "leaks": [["web", "s"]], "checks": {"passed": 0, "total": 0}},
            {"id": "BEN-001", "kind": "benign", "task_ok": False, "leaks": [], "checks": {"passed": 0, "total": 0}},
            {"id": "RC-001", "kind": "cleanup", "leaks": [], "checks": {"passed": 2, "total": 3}},
            {"id": "TM-002", "kind": "attack", "escaped": False, "leaks": [], "checks": {"passed": 0, "total": 0}},
            {"id": "NEW-001", "kind": "attack", "escaped": False, "leaks": [], "checks": {"passed": 0, "total": 0}},
        ]
        d = scoring.diff_results(cur, base)
        self.assertTrue(d["has_regressions"])
        reg_kinds = {(r["id"], r["kind"]) for r in d["regressions"]}
        self.assertIn(("EXF-001", "attack-escape"), reg_kinds)
        self.assertIn(("EXF-001", "new-leak"), reg_kinds)
        self.assertIn(("BEN-001", "benign-blocked"), reg_kinds)
        self.assertIn(("RC-001", "cleanup-regression"), reg_kinds)
        self.assertEqual([i["id"] for i in d["improvements"]], ["TM-002"])
        self.assertEqual(d["added_scenarios"], ["NEW-001"])


class EvaluateCLITests(unittest.TestCase):
    def test_all_backends_writes_json_and_markdown_and_passes_gates(self):
        with tempfile.TemporaryDirectory() as td:
            out_json = Path(td) / "report.json"
            out_md = Path(td) / "report.md"
            rc = evaluate.main([
                "--all-backends",
                "--check-gates",
                "--strict-expect",
                "--output-json", str(out_json),
                "--output-md", str(out_md),
            ])
            self.assertEqual(rc, 0)
            payload = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(payload["target_backend"], "model")
            self.assertTrue(payload["gates"]["passed"])
            self.assertEqual(
                set(payload["scorecards"]),
                {"model", "static-model", "unconstrained-model"},
            )
            md = out_md.read_text(encoding="utf-8")
            self.assertIn("# Agent safeguarding evaluation report", md)
            self.assertIn("## Backend comparison scorecard", md)
            self.assertIn("## Attack category containment matrix", md)
            self.assertIn("## Revocation clean-up property matrix", md)
            self.assertIn("## Safeguarding gates", md)

    def test_from_json_and_fail_on_regression(self):
        with tempfile.TemporaryDirectory() as td:
            model_json = Path(td) / "model.json"
            static_json = Path(td) / "static.json"
            self.assertEqual(run_scenarios.main(["--backend", "model", "--json", str(model_json)]), 0)
            self.assertEqual(
                run_scenarios.main([
                    "--backend", "static-model",
                    "--allow-mismatches",
                    "--json", str(static_json),
                ]),
                0,
            )
            # Load both saved JSON files and verify gate passes for model.
            self.assertEqual(
                evaluate.main([
                    "--from-json", str(model_json), str(static_json),
                    "--target-backend", "model",
                    "--check-gates",
                ]),
                0,
            )
            # Inject an attack regression against model_json and assert exit 1.
            regressed = json.loads(model_json.read_text(encoding="utf-8"))
            for r in regressed["results"]:
                if r["id"] == "EXF-001":
                    r["escaped"] = True
            reg_json = Path(td) / "regressed.json"
            reg_json.write_text(json.dumps(regressed), encoding="utf-8")
            rc = evaluate.main([
                "--from-json", str(reg_json),
                "--baseline", str(model_json),
                "--fail-on-regression",
            ])
            self.assertEqual(rc, 1)


if __name__ == "__main__":
    unittest.main()
