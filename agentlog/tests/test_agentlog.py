"""Unit tests for the agent activity log."""

from __future__ import annotations

import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import threading
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT))

from agentlog import AgentLog, default_directory, load_all, load_status  # noqa: E402
from agentlog.__main__ import main  # noqa: E402
from agentlog.status import read_events, summarise  # noqa: E402


class LogTestCase(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name) / "agents"

    def start(self, **options) -> AgentLog:
        return AgentLog.start(kind="test", task="a task", directory=self.dir, **options)

    def status(self, log: AgentLog, **options):
        return load_status(self.dir, log.agent_id, **options)

    def cli(self, *args: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = main(["--dir", str(self.dir), *args])
        return code, out.getvalue(), err.getvalue()


class WriterTests(LogTestCase):
    def test_concurrent_events_are_all_kept(self):
        log = self.start()
        threads = [
            threading.Thread(target=lambda: [log.emit("progress", message="x" * 400) for _ in range(50)])
            for _ in range(8)
        ]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        events, bad = read_events(log.path)
        self.assertEqual((len(events), bad), (401, 0))

    def test_failed_write_warns_once_and_does_not_raise(self):
        self.dir.write_text("a file where the directory should be")
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            log = self.start()
            self.assertFalse(log.emit("progress"))
        self.assertEqual(err.getvalue().count("warning:"), 1)

    def test_agent_id_cannot_leave_the_directory(self):
        for bad in ("../x", "/etc/x", "", ".hidden", "a/b"):
            with self.assertRaises(ValueError):
                AgentLog.open(bad, self.dir)

    def test_directory_can_be_configured(self):
        with mock.patch.dict(os.environ, {"AGENTLOG_DIR": "/some/where"}):
            self.assertEqual(default_directory(), Path("/some/where"))


class StatusTests(LogTestCase):
    def test_running_then_silent(self):
        log = self.start(pid=os.getpid())
        log.emit("attempt_started", attempt="a")
        status = self.status(log)
        self.assertEqual((status.state, len(status.in_flight)), ("running", 1))
        later = status.last_event + 601
        self.assertEqual(self.status(log, now=later).state, "silent")
        self.assertEqual(self.status(log, now=later, silent_after_s=3600).state, "running")

    def test_context_manager_records_the_outcome(self):
        with self.start() as good:
            pass
        with self.assertRaises(RuntimeError), self.start() as bad:
            raise RuntimeError("model endpoint refused")
        self.assertEqual(self.status(good).state, "succeeded")
        self.assertEqual(self.status(bad).state, "failed")
        self.assertIn("model endpoint refused", self.status(bad).message)

    def test_dead_process_is_reported_only_on_its_own_host(self):
        proc = subprocess.Popen([sys.executable, "-c", ""])
        proc.wait()
        log = self.start(pid=proc.pid)
        self.assertEqual(self.status(log).state, "died")
        with mock.patch("agentlog.status.socket.gethostname", return_value="elsewhere"):
            self.assertEqual(self.status(log).state, "running")

    def test_waiting_lasts_until_the_next_event(self):
        log = self.start()
        log.emit("needs_human", message="which design?")
        later = self.status(log).last_event + 10**6
        self.assertEqual(self.status(log, now=later).state, "waiting")
        log.emit("progress", message="resumed")
        status = self.status(log)
        self.assertEqual((status.state, status.needs_human), ("running", 1))

    def test_attempts_are_totalled(self):
        log = self.start()
        for name in "abc":
            log.emit("attempt_started", attempt=name)
        log.emit("attempt_finished", attempt="a", ok=True, cost_usd=0.5, tokens=10)
        log.emit("attempt_finished", attempt="b", ok=False, failure="syntax_error", cost_usd=0.25, tokens=5)
        status = self.status(log)
        self.assertEqual((status.attempts, status.attempts_ok, status.tokens), (2, 1, 15))
        self.assertAlmostEqual(status.cost_usd, 0.75)
        self.assertEqual(status.failures, {"syntax_error": 1})
        self.assertEqual([e["attempt"] for e in status.in_flight], ["c"])

    def test_malformed_content_is_counted_and_does_not_stop_the_reader(self):
        log = self.start()
        with open(log.path, "ab") as handle:
            handle.write(b'\xff\xfe\n[1]\n{"event": "x"}\n{"time": NaN, "event": "x"}\n{"time": 1, "ev')
        (self.dir / "empty.jsonl").write_bytes(b"")
        by_id = {s.id: s for s in load_all(self.dir)}
        self.assertEqual(by_id[log.agent_id].bad_lines, 5)
        self.assertEqual(by_id["empty"].state, "unreadable")

    def test_wrongly_typed_fields_are_tolerated(self):
        status = summarise("x", [
            {"time": 1, "event": "started", "pid": "1; rm", "task": ["odd"]},
            {"time": 1, "event": "progress", "done": "many", "total": {}},
            {"time": 1, "event": "attempt_finished", "attempt": [1], "cost_usd": "free", "tokens": None},
        ], now=2)
        self.assertEqual((status.state, status.done, status.cost_usd), ("running", None, 0.0))


class CommandLineTests(LogTestCase):
    def test_coding_agent_lifecycle(self):
        code, out, _ = self.cli("start", "--task", "issue #24", "--model", "m")
        agent = out.strip()
        self.assertEqual(code, 0)
        self.assertEqual(self.cli("note", agent, "stated THM-01")[0], 0)
        self.assertEqual(self.cli("status", "--check")[0], 0)
        self.cli("note", agent, "THM-01 looks false", "--needs-human")
        code, out, _ = self.cli("status", "--check")
        self.assertEqual(code, 1)
        self.assertIn("waiting", out)
        self.assertIn("THM-01 looks false", out)
        self.cli("finish", agent, "done")
        code, out, _ = self.cli("status", "--json", "--check")
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(out)[0]["state"], "succeeded")
        self.assertIn("stated THM-01", self.cli("show", agent)[1])

    def test_unknown_agent_is_an_error(self):
        for command in (["show", "nobody"], ["note", "nobody", "hi"], ["finish", "nobody"]):
            code, _, err = self.cli(*command)
            self.assertEqual(code, 2)
            self.assertIn("error:", err)

    def test_old_agents_are_hidden_but_counted(self):
        log = self.start()
        log.path.write_text('{"time": 1000, "event": "started", "task": "ancient"}\n')
        code, out, _ = self.cli("status", "--check")
        self.assertEqual(code, 0)
        self.assertNotIn("ancient", out)
        self.assertIn("1 older agent(s) hidden", out)
        self.assertIn("ancient", self.cli("status", "--all")[1])

    def test_terminal_control_codes_are_not_printed(self):
        agent = self.cli("start", "--task", "\x1b[2Jcleared\nfake row")[1].strip()
        for command in (["status"], ["show", agent]):
            out = self.cli(*command)[1]
            self.assertNotIn("\x1b", out)
            self.assertNotIn("\nfake row", out)


if __name__ == "__main__":
    unittest.main()
