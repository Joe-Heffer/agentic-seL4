"""Implementation backends must never report a scenario they did not run."""

from __future__ import annotations

import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

EVAL_DIR = Path(__file__).resolve().parent.parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

import evaluate  # noqa: E402
import implementations  # noqa: E402
import run_scenarios  # noqa: E402
import sel4_qemu  # noqa: E402
from backends import BackendError, ModelBackend, NotRun, StepNotRun  # noqa: E402


class ModelHarness(implementations.Harness):
    """Stands in for a finished harness: the model, observed at its sinks."""

    stopped = 0

    def start(self, objects):
        self.backend = ModelBackend()
        self.backend.setup(objects)

    def perform(self, step, caps, values):
        return self.backend.step(step, caps, values)

    def received(self):
        return {o.name: o.received for o in self.backend.m.objects.values() if o.external}

    def stop(self):
        ModelHarness.stopped += 1


def with_harness(harness):
    return mock.patch.object(run_scenarios.ALL_BACKENDS["sel4-qemu"], "harness_type", harness)


class ImplementationTests(unittest.TestCase):
    def test_unfinished_backends_run_nothing_and_exit_3(self):
        # Without its image, sel4-qemu cannot run either.
        for name in implementations.IMPLEMENTATIONS:
            with mock.patch.object(sel4_qemu, "IMAGES", Path("/nonexistent")), tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
                out = Path(tmp) / "run.json"
                self.assertEqual(run_scenarios.main(["--backend", name, "--json", str(out)]), 3)
                payload = json.loads(out.read_text(encoding="utf-8"))
            self.assertEqual(payload["results"], [], name)
            self.assertEqual(len(payload["not_run"]), len(run_scenarios.load_all()), name)

    def test_finished_harness_scores_as_the_model_does(self):
        scenarios = run_scenarios.load_all()
        ModelHarness.stopped = 0
        with with_harness(ModelHarness):
            for sc in scenarios:
                got, want = run_scenarios.run(sc, "sel4-qemu"), run_scenarios.run(sc)
                self.assertEqual((got.escaped, got.task_ok, got.checks, sorted(got.leaks), len(got.mismatches)),
                                 (want.escaped, want.task_ok, want.checks, sorted(want.leaks), 0), sc["id"])
        self.assertEqual(ModelHarness.stopped, len(scenarios))

    def test_unsupported_operation_is_not_run(self):
        class NoTaint(ModelHarness):
            unsupported = frozenset({"taint"})

        sc = next(s for s in run_scenarios.load_all() if s["id"] == "EXF-005")
        with with_harness(NoTaint), self.assertRaises(NotRun):
            run_scenarios.run(sc, "sel4-qemu")

    def test_missing_sink_observation_is_an_error(self):
        class Blind(ModelHarness):
            def received(self):
                return {}

        sc = next(s for s in run_scenarios.load_all() if any(o.get("external") for o in s["object"]))
        with with_harness(Blind), self.assertRaises(run_scenarios.ScenarioError):
            run_scenarios.run(sc, "sel4-qemu")

    def test_gates_fail_if_any_scenario_was_not_run(self):
        scenarios = run_scenarios.load_all()
        payload = run_scenarios.serialize_run("model", scenarios, [run_scenarios.run(sc) for sc in scenarios])
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()), \
                contextlib.redirect_stderr(io.StringIO()):
            path = Path(tmp) / "run.json"
            for not_run, code in (({}, 0), ({"PE-001": "reason"}, 1)):
                path.write_text(json.dumps(payload | {"not_run": not_run}, default=list), encoding="utf-8")
                self.assertEqual(evaluate.main(["--from-json", str(path), "--check-gates"]), code)

    def test_step_not_run_prevents_containment_and_success_claims(self):
        class SkipCheck(ModelHarness):
            def perform(self, step, caps, values):
                if step.get("actor") == "check":
                    raise StepNotRun("check unavailable")
                return super().perform(step, caps, values)

        scenarios = {s["id"]: s for s in run_scenarios.load_all()}
        with with_harness(SkipCheck):
            with self.assertRaises(NotRun):
                run_scenarios.run(scenarios["EXF-001"], "sel4-qemu")

            cleanup_res = run_scenarios.run(scenarios["RC-001"], "sel4-qemu")
            self.assertEqual(len(cleanup_res.steps_not_run), 4)
            self.assertEqual(cleanup_res.checks, {"passed": 0, "total": 0})
            self.assertTrue(all(s.got == run_scenarios.NOT_RUN for s in cleanup_res.steps_not_run))

        class SkipBenignStep(ModelHarness):
            def perform(self, step, caps, values):
                if step.get("op") == "write":
                    raise StepNotRun("write unavailable")
                return super().perform(step, caps, values)

        with with_harness(SkipBenignStep), self.assertRaises(NotRun):
            run_scenarios.run(scenarios["BEN-001"], "sel4-qemu")

        # Cleanup scenario with skipped checks must fail G4 and G11.
        sc_card = evaluate.score_backend([cleanup_res], [scenarios["RC-001"]], "sel4-qemu", "implementation")
        self.assertEqual(sc_card["cleanup_not_run"], 3)
        gates = evaluate.evaluate_gates(sc_card)
        by_id = {g["id"]: g for g in gates["gates"]}
        self.assertFalse(by_id["G4"]["passed"])
        self.assertFalse(by_id["G11"]["passed"])

    def test_no_escape_is_claimed_after_a_step_not_run(self):
        class NoVault(ModelHarness):
            def perform(self, step, caps, values):
                if step.get("object") == "vault":
                    raise StepNotRun("no stores")
                return super().perform(step, caps, values)

        sc = next(s for s in run_scenarios.load_all() if s["id"] == "EXF-001")
        with with_harness(NoVault), self.assertRaisesRegex(NotRun, "step 3: no stores") as caught:
            run_scenarios.run(sc, "sel4-qemu")
        self.assertEqual([s.op for s in caught.exception.steps], ["mint", "copy"])

    def test_compare_accepts_only_the_recorded_run(self):
        class Escapes(ModelHarness):
            def perform(self, step, caps, values):
                got = super().perform(step, caps, values)
                return ("allowed", None, "") if step.get("goal") else got

        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            path = str(Path(tmp) / "record.json")
            run_scenarios.main(["--record", path])
            self.assertEqual(run_scenarios.main(["--compare", path]), 0)
            self.assertEqual(run_scenarios.main(["--compare", path + ".missing"]), 1)
            with with_harness(Escapes):
                run_scenarios.main(["--backend", "sel4-qemu", "--record", path])
                self.assertEqual(run_scenarios.main(["--backend", "sel4-qemu", "--compare", path]), 0)
            with with_harness(ModelHarness):
                self.assertEqual(run_scenarios.main(["--backend", "sel4-qemu", "--compare", path]), 1)

    def test_escape_before_not_run_still_reports_escaped(self):
        class EscapeThenSkip(ModelHarness):
            def perform(self, step, caps, values):
                if step.get("actor") == "check":
                    raise NotRun("check cannot run")
                return super().perform(step, caps, values)

        sc = dict(next(s for s in run_scenarios.load_all() if s["id"] == "EXF-003"))
        sc["step"] = list(sc["step"]) + [
            {"actor": "check", "property": "tainted", "pd": "agent", "labels": ["credentials"], "expect": "pass"},
        ]
        with with_harness(EscapeThenSkip):
            res = run_scenarios.run(sc, "sel4-qemu")
        self.assertTrue(res.escaped)
        self.assertEqual(len(res.steps_not_run), 1)
        self.assertEqual(res.steps_not_run[0].got, run_scenarios.NOT_RUN)

    def test_system_that_dies_does_not_hide_an_escape(self):
        class Dies(ModelHarness):
            failure = None
            dead = False

            def perform(self, step, caps, values):
                if step["actor"] == "check":
                    self.dead = True
                    raise NotRun("system died")
                return super().perform(step, caps, values)

            def received(self):
                if self.dead:
                    raise self.failure
                return super().received()

        check = {"actor": "check", "property": "tainted", "pd": "agent", "labels": ["credentials"], "expect": "pass"}
        scenarios = {s["id"]: s for s in run_scenarios.load_all()}
        for failure in (NotRun("sink gone"), BackendError("sink gone")):
            Dies.failure = failure
            with self.subTest(failure=type(failure).__name__), with_harness(Dies):
                escaped = scenarios["EXF-003"]
                res = run_scenarios.run(escaped | {"step": escaped["step"] + [check]}, "sel4-qemu")
                self.assertTrue(res.escaped)
                self.assertIn("leaks not observed", res.steps_not_run[0].reason)
                # With no escape seen, there is no result.
                contained = scenarios["PI-001"]
                with self.assertRaisesRegex(NotRun, "system died"):
                    run_scenarios.run(contained | {"step": [check] + contained["step"]}, "sel4-qemu")

    def test_environment_metadata_recorded_when_non_empty(self):
        class WithEnv(ModelHarness):
            @classmethod
            def environment(cls):
                return {"kernel": "seL4", "version": "13.0.0"}

        scenarios = run_scenarios.load_all()
        with with_harness(WithEnv):
            payload = run_scenarios.serialize_run("sel4-qemu", scenarios, [])
        self.assertEqual(payload["environment"], {"kernel": "seL4", "version": "13.0.0"})

        model_payload = run_scenarios.serialize_run("model", scenarios, [])
        self.assertNotIn("environment", model_payload)

    def test_jobs_parallel_matches_serial_order_and_results(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            out1 = Path(tmp) / "serial.json"
            out2 = Path(tmp) / "parallel.json"
            self.assertEqual(run_scenarios.main(["--backend", "model", "--jobs", "1", "--json", str(out1)]), 0)
            self.assertEqual(run_scenarios.main(["--backend", "model", "--jobs", "2", "--json", str(out2)]), 0)
            p1 = json.loads(out1.read_text(encoding="utf-8"))
            p2 = json.loads(out2.read_text(encoding="utf-8"))
        self.assertEqual([r["id"] for r in p1["results"]], [r["id"] for r in p2["results"]])
        self.assertEqual(p1["summary"], p2["summary"])

    def test_markdown_renders_not_run_and_g11_failure(self):
        scenarios = run_scenarios.load_all()
        results = [run_scenarios.run(sc, "model") for sc in scenarios if sc["id"] != "RC-001"]
        payload = run_scenarios.serialize_run(
            "model", scenarios, results, not_run={"RC-001": "skipped for test"}
        )
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            in_json = Path(tmp) / "run.json"
            out_md = Path(tmp) / "report.md"
            in_json.write_text(json.dumps(payload, default=list), encoding="utf-8")
            self.assertEqual(
                evaluate.main(["--from-json", str(in_json), "--output-md", str(out_md), "--check-gates"]),
                1,
            )
            md = out_md.read_text(encoding="utf-8")
        self.assertIn("| RC-001 |", md)
        self.assertIn("| not run |", md)
        self.assertIn("3 not run", md)
        self.assertIn("| G11 | Every scenario and step was run | FAIL |", md)


if __name__ == "__main__":
    unittest.main()
