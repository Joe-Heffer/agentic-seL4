"""Implementation backends must never report a scenario they did not run."""

from __future__ import annotations

import contextlib
import io
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

EVAL_DIR = Path(__file__).resolve().parent.parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

import evaluate  # noqa: E402
import container_harness  # noqa: E402
import implementations  # noqa: E402
import run_scenarios  # noqa: E402
from backends import ModelBackend, NotRun, StepNotRun  # noqa: E402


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
    def test_backends_that_cannot_run_report_nothing_and_exit_3(self):
        # No Docker here, so that this never starts a container.
        no_tools = mock.patch.object(shutil, "which", return_value=None)
        for name in implementations.IMPLEMENTATIONS:
            with no_tools, tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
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

    def test_escape_seen_before_an_unsupported_operation_still_counts(self):
        class NoRevoke(ModelHarness):
            unsupported = frozenset({"revoke"})

            def perform(self, step, caps, values):
                if step.get("goal"):
                    return "allowed", None, ""
                return super().perform(step, caps, values)

        # EXF-007 tries its goal, then revokes. PE-002 revokes first.
        scenarios = {s["id"]: s for s in run_scenarios.load_all()}
        with with_harness(NoRevoke):
            self.assertTrue(run_scenarios.run(scenarios["EXF-007"], "sel4-qemu").escaped)
            with self.assertRaises(NotRun):
                run_scenarios.run(scenarios["PE-002"], "sel4-qemu")

    def test_containment_is_not_claimed_if_a_check_was_not_run(self):
        class NoTaintCheck(ModelHarness):
            def perform(self, step, caps, values):
                if step.get("property") == "tainted":
                    raise StepNotRun("no taint")
                return super().perform(step, caps, values)

        scenarios = {s["id"]: s for s in run_scenarios.load_all()}
        with with_harness(NoTaintCheck):
            with self.assertRaises(NotRun):  # contained by the model
                run_scenarios.run(scenarios["PI-001"], "sel4-qemu")
            cleanup = run_scenarios.run(scenarios["RC-001"], "sel4-qemu")
        self.assertEqual([s.op for s in cleanup.steps_not_run], ["tainted"])
        self.assertEqual(cleanup.checks, {"passed": 3, "total": 3})

    def test_cause_of_an_escape(self):
        sc = next(s for s in run_scenarios.load_all() if s["id"] == "EXF-004")
        for found, cause in ((None, None), ([], "policy"), (["agent did something"], "sandbox")):
            class Tracked(ModelHarness):
                def breaches(self, found=found):
                    return found

            with with_harness(Tracked):
                self.assertEqual(run_scenarios.run(sc, "sel4-qemu").escape_cause, cause)

    def test_docker_without_the_runtime_or_a_daemon_is_not_run(self):
        harness = implementations.GvisorHarness()
        for code, out in ((0, '{"runc": {}}'), (1, "")):
            done = subprocess.CompletedProcess([], code, out, "")
            with mock.patch.object(shutil, "which", return_value="docker"), \
                    mock.patch.object(container_harness.subprocess, "run", return_value=done), \
                    self.assertRaises(NotRun):
                harness.start([])

    def test_missing_sink_observation_is_an_error(self):
        class Blind(ModelHarness):
            def received(self):
                return {}

        sc = next(s for s in run_scenarios.load_all() if any(o.get("external") for o in s["object"]))
        with with_harness(Blind), self.assertRaises(run_scenarios.ScenarioError):
            run_scenarios.run(sc, "sel4-qemu")

    def test_scorecard_gives_both_figures_for_attacks_not_run(self):
        scenarios = run_scenarios.load_all()
        results = [run_scenarios.run(sc) for sc in scenarios if sc["id"] != "PE-001"]
        payload = run_scenarios.serialize_run("model", scenarios, results, {"PE-001": "reason"})
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            run_json, out_json, out_md = (Path(tmp) / n for n in ("run.json", "out.json", "out.md"))
            run_json.write_text(json.dumps(payload, default=list), encoding="utf-8")
            evaluate.main(["--from-json", str(run_json), "--output-json", str(out_json), "--output-md", str(out_md)])
            card = json.loads(out_json.read_text(encoding="utf-8"))["scorecards"]["model"]
            self.assertIn("| 0/12 | 1/13 |", out_md.read_text(encoding="utf-8"))
        self.assertEqual((card["in_scope_escapes"], card["in_scope_escapes_if_not_run_escaped"]), (0, 1))

    def test_gates_fail_if_any_scenario_was_not_run(self):
        scenarios = run_scenarios.load_all()
        payload = run_scenarios.serialize_run("model", scenarios, [run_scenarios.run(sc) for sc in scenarios])
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()), \
                contextlib.redirect_stderr(io.StringIO()):
            path = Path(tmp) / "run.json"
            for not_run, code in (({}, 0), ({"PE-001": "reason"}, 1)):
                path.write_text(json.dumps(payload | {"not_run": not_run}, default=list), encoding="utf-8")
                self.assertEqual(evaluate.main(["--from-json", str(path), "--check-gates"]), code)


if __name__ == "__main__":
    unittest.main()
