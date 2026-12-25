"""Implementation backends must never report a scenario they did not run."""

from __future__ import annotations

import contextlib
import io
import json
import shutil
import subprocess
import sys
import tempfile
import time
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
import scoring  # noqa: E402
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

    def scorecard(self, payload, *options):
        """The exit status, terminal output and Markdown of evaluate.py for one run."""
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()) as out:
            path, md = Path(tmp) / "run.json", Path(tmp) / "out.md"
            path.write_text(json.dumps(payload, default=list), encoding="utf-8")
            code = evaluate.main(["--from-json", str(path), "--output-md", str(md), *options])
            return code, out.getvalue(), md.read_text(encoding="utf-8")

    def test_gates_fail_if_a_cleanup_check_was_not_run(self):
        class NoZeroedCheck(ModelHarness):
            def perform(self, step, caps, values):
                if step.get("property") == "zeroed":
                    raise StepNotRun("cannot look")
                return super().perform(step, caps, values)

        scenarios = run_scenarios.load_all()
        with with_harness(NoZeroedCheck):
            results = [run_scenarios.run(sc, "sel4-qemu") for sc in scenarios]
            payload = run_scenarios.serialize_run("sel4-qemu", scenarios, results)
        self.assertEqual((payload["summary"]["cleanup_checks_total"],
                          payload["summary"]["cleanup_checks_in_suite"]), (17, 18))
        code, out, md = self.scorecard(payload, "--check-gates", "--strict-expect")
        self.assertEqual(code, 1)
        self.assertIn("FAIL G4", out)
        self.assertIn("FAIL G11", out)
        self.assertIn("(17/17, 1 not run)", md)

    def test_checks_in_scenarios_not_run_are_counted_as_not_run(self):
        scenarios = run_scenarios.load_all()
        results = [run_scenarios.run(sc) for sc in scenarios if sc["id"] != "RC-001"]
        lost = len(run_scenarios.cleanup_checks(next(s for s in scenarios if s["id"] == "RC-001")))
        card = scoring.score_backend(results, scenarios, not_run={"RC-001": "reason"})
        self.assertGreater(lost, 0)
        self.assertEqual((card["cleanup_total"], card["cleanup_not_run"]), (18 - lost, lost))

    def test_provisional_results_are_labelled_in_both_reports(self):
        scenarios = run_scenarios.load_all()
        payload = run_scenarios.serialize_run("model", scenarios, [run_scenarios.run(sc) for sc in scenarios])
        for label, seen in (({}, False), ({"provisional": "not agreed"}, True)):
            _, out, md = self.scorecard(payload | {"environment": label})
            self.assertEqual("(provisional)" in out and "not agreed" in out, seen)
            self.assertEqual("(provisional)" in md and "not agreed" in md, seen)

    def test_breaches_are_kept_whatever_the_outcome(self):
        class Leaky(ModelHarness):
            def breaches(self):
                return ["agent did something"]

        class LeakyWithoutTaint(Leaky):
            unsupported = frozenset({"taint"})

        scenarios = {s["id"]: s for s in run_scenarios.load_all()}
        with with_harness(Leaky):
            for sid in ("PI-002", "BEN-001", "RC-001"):
                res = run_scenarios.run(scenarios[sid], "sel4-qemu")
                self.assertFalse(res.escaped)
                self.assertEqual(res.breaches, ["agent did something"], sid)
        with with_harness(LeakyWithoutTaint), tempfile.TemporaryDirectory() as tmp, \
                contextlib.redirect_stdout(io.StringIO()) as out:
            path = Path(tmp) / "run.json"
            files = [str(run_scenarios.ROOT / scenarios[sid]["path"]) for sid in ("PI-002", "EXF-005")]
            self.assertEqual(run_scenarios.main(["--backend", "sel4-qemu", "--json", str(path), *files]), 3)
            payload = json.loads(path.read_text(encoding="utf-8"))
        self.assertEqual(out.getvalue().count("breach: agent did something"), 2)
        self.assertEqual(payload["not_run_breaches"], {"EXF-005": ["agent did something"]})
        self.assertEqual(payload["summary"]["breaches"], 2)
        _, out, _ = self.scorecard(payload)
        self.assertRegex(out, r"sel4-qemu .* 2 +")

    def test_an_interrupt_or_error_starts_no_more_scenarios(self):
        for error, jobs in ((KeyboardInterrupt, 1), (run_scenarios.ScenarioError, 2)):
            started = []

            def stub(sc, backend, error=error, started=started):
                started.append(sc["id"])
                if len(started) == 1:
                    raise error("stop")
                time.sleep(0.2)
                raise NotRun("stub")

            with mock.patch.object(run_scenarios, "run", stub), contextlib.redirect_stderr(io.StringIO()):
                if error is KeyboardInterrupt:
                    with self.assertRaises(KeyboardInterrupt):
                        run_scenarios.main(["--jobs", str(jobs)])
                else:
                    self.assertEqual(run_scenarios.main(["--jobs", str(jobs)]), 2)
            self.assertLess(len(started), 6)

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
