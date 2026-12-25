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
from backends import ModelBackend, NotRun  # noqa: E402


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
        for name in implementations.IMPLEMENTATIONS:
            with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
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


if __name__ == "__main__":
    unittest.main()
