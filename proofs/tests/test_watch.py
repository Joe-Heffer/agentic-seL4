"""Offline tests for ``python3 -m proofs.prover watch``.

The build output and server messages are copied from Isabelle2025-2, cut down.
"""

from __future__ import annotations

import contextlib
import io
import json
import os
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "proofs"))

from prover import IsabelleServerBackend, check_proof, cli, load_snippet  # noqa: E402
from prover.isabelle_backend import CheckResult  # noqa: E402
from prover.isabelle_tools import IsabelleMessage, char_to_symbol_offset  # noqa: E402
from prover.server import CheckServer  # noqa: E402
from prover.watch import broken_import, find_stuck, make_plan, snapshot, wait_for_change  # noqa: E402
from test_check import FakeServer  # noqa: E402

FAKE_ISABELLE = """#!/bin/bash
echo "$$" > "{pid}"
echo 'Building {session} ...'
echo '{session}: command "by" running for 10.2s (line 3 of theory "{session}.T")'
echo '{session}: command "apply" running for 10.4s (line 7 of theory "{session}.T")'
{end}
"""


class PlanTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.write("A", "Main")
        self.write("B", "A")
        self.write("C", "A", body='lemma x: "P" sorry (* a *)')
        self.write("T", "C B")
        self.plan = self.make("T")

    def write(self, name, imports, body=""):
        path = self.tmp / f"{name}.thy"
        path.write_text(f"theory {name}\n  imports {imports}\nbegin\n{body}\nend\n")
        return path

    def make(self, name):
        return make_plan(self.tmp / f"{name}.thy", self.tmp / "work")

    def test_each_import_is_a_session_built_on_the_one_before(self):
        plan = self.plan
        self.assertEqual(plan.imports, ["A", "C", "B"])
        a, c, b = plan.sessions
        roots = [Path(d, "ROOT").read_text() for d in plan.session_dirs]
        for root, session, parent in zip(roots, (a, c, b), ("HOL", a, c), strict=True):
            self.assertIn(f"session {session} = {parent} +", root)
        self.assertEqual(plan.parent, b)
        self.assertIn(f"session {plan.target_session} = {b} +", Path(plan.target_dir, "ROOT").read_text())

    def test_imports_name_their_session_and_lines_do_not_move(self):
        a, c, b = self.plan.sessions
        self.assertEqual(self.plan.snippet.source.splitlines()[1], f"  imports {c}.C {b}.B")
        self.assertEqual(self.plan.snippet.dependencies, {})
        self.assertIn(f"imports {a}.A", Path(self.plan.session_dirs[2], "B.thy").read_text())

    def test_unfinished_imports_are_named(self):
        self.assertEqual(self.plan.unproved, ["C"])
        # Elsewhere the option would let Isabelle skip proofs without a `sorry`.
        roots = [Path(d, "ROOT").read_text() for d in self.plan.session_dirs]
        self.assertEqual(["quick_and_dirty" in root for root in roots], [False, True, False])

    def test_heaps_stay_valid_when_only_the_theory_changes(self):
        before = snapshot([Path(d, f) for d in self.plan.session_dirs for f in os.listdir(d)])
        self.write("T", "C B", body='lemma "x = x" by simp')
        again = self.make("T")
        self.assertEqual(again.sessions, self.plan.sessions)
        self.assertEqual(snapshot(list(before)), before)

    def test_theories_with_the_same_first_imports_share_heaps(self):
        self.write("U", "C")
        self.assertEqual(self.make("U").sessions, self.plan.sessions[:2])
        self.write("V", "B")  # B is built on A here, and not on C
        self.assertNotEqual(self.make("V").sessions[1], self.plan.sessions[2])

    def test_project_theories_are_found_by_name(self):
        self.write("W", "Agentic_seL4.Agentic_Invariants")
        plan = self.make("W")
        self.assertEqual(plan.imports, ["Agentic_Model", "Agentic_Invariants"])

    def test_change_is_noticed(self):
        path = self.tmp / "T.thy"
        before = snapshot([path])
        waiter = threading.Thread(target=wait_for_change, args=(before,), kwargs={"poll_s": 0.01})
        waiter.start()
        time.sleep(0.05)
        self.assertTrue(waiter.is_alive())
        path.write_text(path.read_text() + "\n")
        waiter.join(5)
        self.assertFalse(waiter.is_alive())

    def find_stuck(self, end, **kwargs):
        script, pid = self.tmp / "isabelle", self.tmp / "pid"
        script.write_text(FAKE_ISABELLE.format(session=self.plan.target_session, pid=pid, end=end))
        script.chmod(0o755)
        found = find_stuck([str(script)], self.plan, limit_s=10, deadline_s=kwargs.get("deadline_s", 30))
        return found, int(pid.read_text())

    def test_stuck_commands_are_found_and_the_build_is_stopped(self):
        start = time.monotonic()
        found, pid = self.find_stuck("sleep 60")
        self.assertEqual(found, [(3, "by"), (7, "apply")])
        self.assertLess(time.monotonic() - start, 20)
        with self.assertRaises(ProcessLookupError):
            os.kill(pid, 0)

    def test_a_build_that_ends_by_itself_does_not_wait(self):
        start = time.monotonic()
        self.assertEqual(len(self.find_stuck("exit 1")[0]), 2)
        self.assertLess(time.monotonic() - start, 10)

    def test_the_import_that_does_not_build_is_named(self):
        c = self.plan.sessions[1]
        script = self.tmp / "isabelle"
        script.write_text(
            f"""#!/bin/bash
[ "${{!#}}" = {c} ] || exit 0
echo '*** Failed to finish proof (line 4 of "/x/{c}/C.thy"):'
echo '*** At command "by" (line 4 of "/x/{c}/C.thy")'
"""
        )
        script.chmod(0o755)
        self.assertEqual(
            broken_import([str(script)], self.plan),
            "the import C does not build, so watch that first:\n"
            "  Failed to finish proof (line 4 of C.thy):\n"
            '  At command "by" (line 4 of C.thy)',
        )
        script.write_text("#!/bin/bash\n")
        self.assertIsNone(broken_import([str(script)], self.plan))


class StuckProofTests(unittest.TestCase):
    SOURCE = (
        "theory T imports Main begin\n"
        'lemma one: "P"\n'
        "  by (simp add: loop)\n"
        'lemma two: "Q"\n'
        "  apply (rule r)\n"
        "  apply (simp add: loop)\n"
        "  done\n"
        'lemma three: "R"\n'
        "  sorry\n"
        "end\n"
    )

    def message(self, kind, text, line, before):
        offset = char_to_symbol_offset(self.SOURCE, self.SOURCE.index(before))
        return IsabelleMessage(kind, text, "T", line, offset)

    def report(self, stuck):
        messages = [
            self.message("state", "goal (1 subgoal):\n 1. P", 2, "lemma one"),
            # Reported although the proof has not finished.
            self.message("writeln", "theorem one: ?P", 3, "by (simp"),
            self.message("state", "goal (1 subgoal):\n 1. Q", 4, "lemma two"),
            self.message("state", "goal (1 subgoal):\n 1. Q'", 5, "apply (rule"),
        ]
        test = self

        class Backend:
            def check_snippet(self, theory, source, *, timeout_s, extra_theories, stall_s):
                test.assertEqual(stall_s, 7)
                return CheckResult(ok=False, timed_out=True, messages=messages)

        return check_proof(Backend(), load_snippet(self.SOURCE), stall_s=7, find_stuck=lambda: stuck)

    def test_stuck_commands_are_reported_with_the_goals_they_had(self):
        report = self.report([(3, "by"), (6, "apply")])
        self.assertEqual((report.status, report.exit_code), ("timeout", 3))
        found = [(e.line, e.message, e.goals) for e in report.errors]
        self.assertEqual(
            found,
            [
                (3, "`by` did not finish", ["P"]),
                (6, "`apply` did not finish", ["Q'"]),
                # Its own goal was never printed, so none is shown.
                (9, "proof left open by `sorry`", []),
            ],
        )

    def test_not_finding_the_command_is_said(self):
        self.assertIn("no single command", " ".join(self.report([]).notes))

    def test_unnamed_and_attributed_lemmas_do_not_inherit_earlier_goals(self):
        source = (
            "theory T imports Main begin\n"
            'lemma one: "P"\n'
            "  apply (rule r)\n"
            'lemma "R"\n'
            "  sorry\n"
            'lemma [simp]: "S"\n'
            "  sorry\n"
            "end\n"
        )
        messages = [
            IsabelleMessage(
                "state",
                "goal (1 subgoal):\n 1. P'",
                "T",
                3,
                char_to_symbol_offset(source, source.index("apply (rule")),
            )
        ]

        class Backend:
            def check_snippet(self, theory, source, *, timeout_s, extra_theories, stall_s):
                return CheckResult(ok=False, timed_out=True, messages=messages)

        report = check_proof(Backend(), load_snippet(source), stall_s=7)
        self.assertEqual(
            [(e.line, e.message, e.goals) for e in report.errors],
            [
                (5, "proof left open by `sorry`", []),
                (7, "proof left open by `sorry`", []),
            ],
        )

    def test_tools_are_skipped_when_check_times_out(self):
        calls = 0
        messages = [
            self.message("state", "goal (1 subgoal):\n 1. P", 2, "lemma one"),
            self.message("error", "Failed", 3, "by (simp"),
        ]

        class Backend:
            def check_snippet(self, theory, source, *, timeout_s, extra_theories, stall_s=None):
                nonlocal calls
                calls += 1
                return CheckResult(ok=False, timed_out=True, messages=messages)

        report = check_proof(
            Backend(), load_snippet(self.SOURCE), stall_s=7, nitpick=True, sledgehammer=True
        )
        self.assertEqual(calls, 1)
        self.assertIn("the tools did not run because the check timed out", report.notes)


class CommandTests(unittest.TestCase):
    def test_unknown_theory_is_a_usage_error(self):
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            self.assertEqual(cli.main(["watch", "No_Such_Theory", "--once"]), 2)
        self.assertIn("No_Such_Theory", err.getvalue())

    def test_unknown_theory_json_error(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(cli.main(["watch", "No_Such_Theory", "--once", "--json"]), 2)
        payload = json.loads(out.getvalue())
        self.assertEqual((payload["ok"], payload["status"]), (False, "error"))
        self.assertIn("No_Such_Theory", payload["message"])

    def test_stop_other_sessions_for_external_server(self):
        fake = FakeServer()
        self.addCleanup(fake.sock.close)
        with tempfile.TemporaryDirectory() as tmp:
            state_dir = Path(tmp) / "state"
            external = {"host": "127.0.0.1", "port": fake.port, "password": "p"}
            hol = CheckServer(session="HOL", state_dir=state_dir, external=external)
            other = CheckServer(session="Watch_Old_1", state_dir=state_dir, external=external)
            current = CheckServer(session="Watch_Cur_2", state_dir=state_dir, external=external)
            for server in (hol, other, current):
                server.connect()
            self.assertEqual(len(fake.sessions), 3)
            with mock.patch("prover.server.server_mode", side_effect=AssertionError("should not check local mode")):
                current.stop_other_sessions("Watch_")
            self.assertEqual(len(fake.sessions), 2)
            state = json.loads((state_dir / "state.json").read_text(encoding="utf-8"))
            saved_sessions = state[f"127.0.0.1:{fake.port}"]["sessions"]
            self.assertIn(hol._session_key, saved_sessions)
            self.assertIn(current._session_key, saved_sessions)
            self.assertNotIn(other._session_key, saved_sessions)

    def test_stall_limit_becomes_the_server_watchdog(self):
        sent = {}

        class Connection:
            deadline = time.monotonic() + 100

            def command(self, name, args):
                sent[name] = args
                return "FINISHED", {"ok": True, "nodes": [], "errors": []}

            def close(self):
                pass

        backend = IsabelleServerBackend(keep_session=True, session_id="s")
        with mock.patch.object(backend, "_connect", return_value=Connection()):
            backend.check_snippet("T", "", timeout_s=100, stall_s=10)
            self.assertEqual(sent["use_theories"]["watchdog_timeout"], 10)
            backend.check_snippet("T", "", timeout_s=100)
            self.assertGreater(sent["use_theories"]["watchdog_timeout"], 10)


if __name__ == "__main__":
    unittest.main()
