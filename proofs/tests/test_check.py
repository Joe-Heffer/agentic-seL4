"""Offline tests for ``python3 -m proofs.prover check``.

The server replies are copied from Isabelle2025-2, cut down to the fields in use.
"""

from __future__ import annotations

import contextlib
import io
import json
import socket
import sys
import tempfile
import threading
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "proofs"))

from prover import IsabelleServerBackend, MockIsabelleBackend, check_proof, cli, load_snippet  # noqa: E402
from prover.isabelle_backend import CheckResult  # noqa: E402
from prover.isabelle_tools import (  # noqa: E402
    char_to_symbol_offset,
    extract_goals,
    insert_tools,
    is_counterexample,
    parse_failure,
    parse_suggestion,
    symbol_to_char_offset,
)
from prover.server import CheckServer  # noqa: E402

DONE = {"consolidated": True, "running": 0, "unprocessed": 0}
RUNNING = {"consolidated": False, "running": 1, "unprocessed": 0}


def message(kind, text, line, offset, theory="A"):
    return {
        "kind": kind,
        "message": text,
        "pos": {"line": line, "offset": offset, "file": f"/tmp/x/{theory}.thy"},
    }


def reply(messages, *, ok=None, status=DONE):
    errors = [m for m in messages if m["kind"] == "error"]
    return {
        "ok": not errors if ok is None else ok,
        "errors": errors,
        "nodes": [{"theory_name": "Draft.A", "messages": messages, "status": status}],
    }


def parse(body, status="FINISHED"):
    return IsabelleServerBackend._parse_use_theories(status, body, 0.0)


class ReplayBackend:
    """Returns the given results in turn and records the sources it was sent."""

    def __init__(self, *results):
        self.results = list(results)
        self.sources = []
        self.timeouts = []

    def check_snippet(self, theory_name, theory_source, *, timeout_s=30.0, extra_theories=None):
        self.sources.append(theory_source)
        self.timeouts.append(timeout_s)
        return self.results.pop(0)


class ParsingTests(unittest.TestCase):
    def test_goals_with_continuation_lines(self):
        text = "Failed to finish proof:\ngoal (2 subgoals):\n 1. A \\<Longrightarrow>\n    B\n 2. C\nflex-flex pairs:\n  x"
        self.assertEqual(extract_goals(text), ["A \\<Longrightarrow> B", "C"])
        self.assertEqual(extract_goals("proof (state)\ngoal:\nNo subgoals!"), [])

    def test_only_confirmed_counterexamples_count(self):
        self.assertTrue(is_counterexample("Nitpick found a counterexample:\n  x = 1"))
        self.assertTrue(is_counterexample("Nitpick found a quasi genuine counterexample:"))
        self.assertFalse(is_counterexample("Nitpick found no counterexample"))
        self.assertFalse(is_counterexample("Nitpick found a potentially spurious counterexample:"))

    def test_suggestion_drops_timing(self):
        self.assertEqual(parse_suggestion("metis: Try this: by (metis f) (5 ms)"), "by (metis f)")
        self.assertEqual(parse_suggestion("cvc5: Try this: by simp (> 1.0 s, timed out)"), "by simp")
        self.assertIsNone(parse_suggestion("metis found a proof..."))

    def test_offsets_count_symbols(self):
        source = "\\<open>é\\<^sub>x\\<close> by"
        index = source.index("by")
        self.assertEqual(char_to_symbol_offset(source, index), 7)
        self.assertEqual(symbol_to_char_offset(source, 7), index)

    def test_tools_are_inserted_without_new_lines(self):
        source = 'lemma "\\<not> P"\n  by simp\n'
        offset = char_to_symbol_offset(source, source.index("by"))
        out = insert_tools(source, [offset], nitpick=True, sledgehammer=True, tool_timeout_s=5)
        self.assertEqual(
            out.splitlines()[1], "  nitpick [timeout = 5] sledgehammer [timeout = 5] by simp"
        )

    def test_failed_reply_markup_is_stripped(self):
        body = {
            "message": "Cannot load B\x05\x06position\x06line=1\x06offset=18\x06file=/x/A.thy\x05 (line 1)\x05\x06\x05"
        }
        msg = parse_failure(body)
        self.assertEqual((msg.text, msg.theory, msg.line, msg.offset), ("Cannot load B (line 1)", "A", 1, 18))

    def test_errors_are_not_repeated(self):
        res = parse(reply([message("error", "Failed\\<^here>", 2, 30)]))
        self.assertEqual(res.errors, ["Failed"])

    def test_timeout_is_separate_from_failure(self):
        res = parse(reply([], ok=False, status=RUNNING))
        self.assertTrue(res.timed_out)
        self.assertFalse(res.ok)

    def test_theory_without_end_is_not_ok(self):
        # The server says ok=true for this, although the lemma has no proof.
        status = {"consolidated": False, "running": 0, "unprocessed": 0}
        res = parse(reply([message("state", "goal (1 subgoal):\n 1. P", 2, 29)], status=status))
        self.assertFalse(res.ok)
        self.assertFalse(res.timed_out)


class SnippetTests(unittest.TestCase):
    def test_fragment_keeps_line_numbers(self):
        snippet = load_snippet('lemma "x = x"\n  by simp\n')
        self.assertIn('begin lemma "x = x"', snippet.source.splitlines()[0])
        self.assertEqual(snippet.source.splitlines()[1], "  by simp")
        self.assertEqual(set(snippet.dependencies), {"Agentic_Invariants", "Agentic_Model"})

    def test_imports_prefer_neighbours_and_drop_project_qualifier(self):
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "Agentic_Model.thy").write_text("theory Agentic_Model imports Main begin\nend\n")
            local = load_snippet(
                "(* theory Z *) theory T\n  imports Agentic_Model\nbegin\nend\n", source_dir=Path(tmp)
            )
            text = "theory T\n  imports Agentic_seL4.Agentic_Model HOL.List\nbegin\nend\n"
            project = load_snippet(text, source_dir=Path(tmp))
            kept = load_snippet(text, qualified_project_imports=True)
        self.assertEqual(local.theory, "T")
        self.assertNotIn("datatype", local.dependencies["Agentic_Model"])
        self.assertIn("imports Agentic_Model HOL.List", project.source)
        self.assertIn("datatype", project.dependencies["Agentic_Model"])
        self.assertEqual((kept.source, kept.dependencies), (text, {}))

    def test_missing_end_is_reported(self):
        snippet = load_snippet('theory T imports Main begin\nlemma "x = x" by simp (* end *)\n')
        self.assertTrue(snippet.source.endswith("\nend\n"))
        self.assertEqual(check_proof(MockIsabelleBackend(), snippet).status, "failed")


class CheckProofTests(unittest.TestCase):
    SOURCE = (
        "theory A imports Main begin\n"
        'lemma one: "P \\<Longrightarrow> Q"\n'
        "  by (rule nope)\n"
        'lemma two: "Q"\n'
        "  by blast\n"
        "end\n"
    )

    def offset(self, text, start=0):
        return char_to_symbol_offset(self.SOURCE, self.SOURCE.index(text, start))

    def first_result(self):
        one, by1 = self.offset("lemma one"), self.offset("by (rule")
        two, by2 = self.offset("lemma two"), self.offset("by blast")
        return parse(
            reply(
                [
                    message("state", "proof (prove)\ngoal (1 subgoal):\n 1. P \\<Longrightarrow> Q", 2, one),
                    message("writeln", "theorem one: ?P \\<Longrightarrow> ?Q", 3, by1),
                    message("error", 'Undefined fact: "nope"\\<^here>', 3, by1),
                    message("state", "proof (prove)\ngoal (1 subgoal):\n 1. Q", 4, two),
                    message("error", "Failed to apply initial proof method:\ngoal (1 subgoal):\n 1. Q", 5, by2),
                ]
            )
        )

    def test_goals_come_from_the_error_or_the_last_state(self):
        report = check_proof(ReplayBackend(self.first_result()), load_snippet(self.SOURCE))
        self.assertEqual(report.status, "failed")
        self.assertEqual(
            [(e.line, e.goals) for e in report.errors],
            [(3, ["P \\<Longrightarrow> Q"]), (5, ["Q"])],
        )

    def test_goal_of_a_finished_proof_is_not_reported_later(self):
        body = reply(
            [
                message("state", "goal (1 subgoal):\n 1. P", 2, 10),
                message("writeln", "theorem one: P", 3, 20),
                message("error", "Undefined constant", 5, 30),
            ]
        )
        report = check_proof(ReplayBackend(parse(body)), load_snippet(self.SOURCE), nitpick=True)
        self.assertEqual(report.errors[0].goals, [])
        self.assertIn("the tools did not run", report.notes[0])

    def test_tools_run_before_each_failing_command(self):
        tools = parse(
            reply(
                [
                    message("writeln", "Nitpick found a counterexample:\n  Q = False", 3, 60),
                    message("writeln", "metis: Try this: by (metis one) (5 ms)", 5, 90),
                    message("writeln", "cvc5: Try this: by fast (5 ms)", 5, 90),
                ]
            )
        )
        backend = ReplayBackend(self.first_result(), tools)
        report = check_proof(
            backend,
            load_snippet(self.SOURCE),
            timeout_s=10,
            nitpick=True,
            sledgehammer=True,
            tool_timeout_s=5,
        )
        self.assertEqual(backend.sources[1].count("nitpick [timeout = 5] sledgehammer [timeout = 5] by"), 2)
        self.assertEqual(backend.timeouts, [10, 50])
        self.assertEqual(report.status, "counterexample")
        # `one` failed, so a proof of `two` must not rest on it.
        self.assertEqual([s.text for s in report.suggestions], ["by fast"])
        self.assertIn("unproved lemma one", report.notes[0])

    def test_sorry_that_isabelle_accepts_fails_and_shows_its_goal(self):
        source = 'theory A imports Main begin\nlemma "Q"\n  sorry\nend\n'
        body = reply([message("state", "goal (1 subgoal):\n 1. Q", 2, 29), message("writeln", "theorem ?Q", 3, 41)])
        report = check_proof(ReplayBackend(parse(body)), load_snippet(source))
        self.assertEqual(report.status, "audit_failed")
        self.assertEqual((report.errors[0].line, report.errors[0].goals), (3, ["Q"]))

    def test_timeout_and_server_errors_have_their_own_status(self):
        snippet = load_snippet(self.SOURCE)
        timeout = check_proof(ReplayBackend(parse(reply([], ok=False, status=RUNNING))), snippet)
        self.assertEqual((timeout.status, timeout.exit_code), ("timeout", 3))
        lost = CheckResult(ok=False, errors=["connection error"], backend_error=True)
        error = check_proof(ReplayBackend(lost), snippet)
        self.assertEqual((error.status, error.exit_code), ("error", 2))


class CheckCommandTests(unittest.TestCase):
    def run_check(self, text, *args):
        out = io.StringIO()
        with mock.patch("sys.stdin", io.StringIO(text)), contextlib.redirect_stdout(out):
            code = cli.main(["check", "-", "--mock", *args])
        return code, out.getvalue()

    def test_correct_failing_and_false_lemmas(self):
        code, out = self.run_check('lemma "x = x"\n  by simp\n')
        self.assertEqual(code, 0, out)

        code, out = self.run_check('lemma "P s"\n  by simp (* MOCK_UNCLOSED *)\n', "--sledgehammer")
        self.assertEqual(code, 1)
        self.assertIn("<stdin>:2: error: Failed to apply proof method", out)
        self.assertIn("remaining goals:\n    1. P s", out)
        self.assertIn("suggested proof: by blast", out)

        code, out = self.run_check('lemma "P s"\n  by simp (* MOCK_FALSE *)\n', "--nitpick", "--json")
        report = json.loads(out)
        self.assertEqual((code, report["ok"], report["status"]), (1, False, "counterexample"))
        self.assertEqual(report["errors"][0]["goals"], ["P s"])
        self.assertEqual(report["counterexamples"][0]["line"], 2)

    def test_timeout_and_audit_failure(self):
        code, _ = self.run_check('lemma "x = x"\n  by simp (* MOCK_TIMEOUT *)\n')
        self.assertEqual(code, 3)
        code, out = self.run_check('axiomatization where a: "False"\nlemma "x = y" by simp\n')
        self.assertEqual(code, 1)
        self.assertIn("audit: forbidden token 'axiomatization' at line 1", out)

    def test_missing_file_is_a_usage_error(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(cli.main(["check", "/nonexistent.thy", "--mock", "--json"]), 2)
        self.assertEqual(json.loads(out.getvalue())["status"], "error")


class FakeServer:
    """A server that keeps sessions across connections, as Isabelle does."""

    def __init__(self):
        self.commands = []
        self.sessions = set()
        self.hang = False
        self.sock = socket.create_server(("127.0.0.1", 0))
        self.port = self.sock.getsockname()[1]
        threading.Thread(target=self.serve, daemon=True).start()

    def serve(self):
        while True:
            try:
                conn, _ = self.sock.accept()
            except OSError:
                return
            threading.Thread(target=self.handle, args=(conn,), daemon=True).start()

    def handle(self, conn):
        with conn, conn.makefile("rwb") as f:

            def send(text):
                f.write(text.encode() + b"\n")
                f.flush()

            f.readline()
            send("OK {}")
            for line in f:
                command, _, rest = line.decode().strip().partition(" ")
                args = json.loads(rest or "{}")
                self.commands.append(command)
                if command in ("purge_theories", "cancel"):
                    send("OK {}")
                    continue
                send('OK {"task":"t"}')
                if command == "session_start":
                    sid = f"s{len(self.commands)}"
                    self.sessions.add(sid)
                    send(f'FINISHED {{"task":"t","session_id":"{sid}"}}')
                elif args["session_id"] not in self.sessions:
                    send('FAILED {"task":"t","kind":"error","message":"No session"}')
                elif command == "session_stop":
                    self.sessions.discard(args["session_id"])
                    send('FINISHED {"task":"t","ok":true}')
                elif not self.hang:
                    send('FINISHED {"task":"t","ok":true,"errors":[],"nodes":[]}')


class CheckServerTests(unittest.TestCase):
    def setUp(self):
        self.fake = FakeServer()
        self.addCleanup(self.fake.sock.close)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.sources = self.tmp / "session"
        self.sources.mkdir()
        (self.sources / "ROOT").write_text("session S = HOL +")

    def check(self, timeout_s=5.0):
        server = CheckServer(
            session="S",
            session_dirs=(str(self.sources),),
            state_dir=self.tmp / "state",
            external={"host": "127.0.0.1", "port": self.fake.port, "password": "p"},
        )
        backend = server.connect()
        result = backend.check_snippet("T", "theory T imports Main begin\nend\n", timeout_s=timeout_s)
        server.save(backend)
        return server.session_started, result

    def test_session_is_reused_until_its_sources_change(self):
        self.assertEqual([self.check()[0], self.check()[0]], [True, False])
        self.assertEqual(self.fake.commands.count("session_start"), 1)
        (self.sources / "ROOT").write_text("session S = Main +")
        self.assertTrue(self.check()[0])
        self.assertEqual(len(self.fake.sessions), 1)

    def test_lost_session_is_replaced(self):
        self.check()
        self.fake.sessions.clear()
        _, result = self.check()
        self.assertTrue(result.ok, result.errors)
        self.check()
        self.assertEqual(self.fake.commands.count("session_start"), 2)

    def test_timeout_stops_the_session(self):
        self.fake.hang = True
        _, result = self.check(timeout_s=0.3)
        self.assertTrue(result.timed_out)
        self.assertEqual(self.fake.sessions, set())
        self.fake.hang = False
        started, result = self.check()
        self.assertTrue(started and result.ok)

    def test_state_file_is_private(self):
        self.check()
        self.assertEqual((self.tmp / "state" / "state.json").stat().st_mode & 0o777, 0o600)


if __name__ == "__main__":
    unittest.main()
