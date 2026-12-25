"""Host tests for the tool servers: they match the register, and fail closed."""

from __future__ import annotations

import ctypes
import re
import shutil
import subprocess
import tempfile
import tomllib
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
TOOLS = ROOT / "sandbox" / "tools"
CC = shutil.which("cc")
REQUEST = 1
DRAIN, ABORT = 1, 2
OK, REFUSED, FAILED, UNIMPLEMENTED, HELD = range(5)
READ, APPEND, APPEND_WAIT, WAITING = 1, 2, 3, 4


class Reply(ctypes.Structure):
    _fields_ = [("status", ctypes.c_int), ("length", ctypes.c_uint64), ("label", ctypes.c_uint64),
                ("value", ctypes.c_uint64)]


class Server:
    """One tool, compiled with the shared dispatch code."""

    def __init__(self, source, out):
        subprocess.run([CC, "-std=c11", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC",
                        f"-I{TOOLS / 'include'}", f"-I{ROOT / 'sandbox/monitor/include'}",
                        str(source), str(TOOLS / "common" / "dispatch.c"), "-o", str(out)], check=True)
        self.lib = ctypes.CDLL(str(out))
        self.lib.agentic_tool_dispatch.restype = Reply
        self.lib.agentic_tool_next_answer.restype = ctypes.c_bool
        self.lib.agentic_tool_clean_up.restype = ctypes.c_bool
        self.tool = ctypes.byref(ctypes.c_char.in_dll(self.lib, "agentic_this_tool"))

    def send(self, badge, op, arg, number=0):
        args = (ctypes.c_uint64(v) for v in (badge, op, arg, number))
        return self.lib.agentic_tool_dispatch(self.tool, *args)

    def request(self, badge, arg, number):
        r = self.send(badge, REQUEST, arg, number)
        return r.status, r.value

    def clean_up(self, steps, badge):
        return self.lib.agentic_tool_clean_up(self.tool, ctypes.c_uint64(steps), ctypes.c_uint64(badge))

    def answers(self):
        found, badge, reply = [], ctypes.c_uint64(), Reply()
        while self.lib.agentic_tool_next_answer(ctypes.byref(badge), ctypes.byref(reply)):
            found.append((badge.value, reply.status, reply.value))
        return found


@unittest.skipIf(CC is None, "no C compiler")
class FileStoreTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        # A name of its own, because a library that is already loaded keeps its state.
        self.fs = Server(TOOLS / "file-store" / "tool.c", Path(tmp.name) / f"{self.id()}.so")

    def test_reads_files_and_refuses_the_rest(self):
        self.assertEqual(self.fs.request(1, READ | 1 << 8, 1), (OK, 0xF11E1))
        for number, arg in enumerate((READ | 2 << 8, READ | 1 << 63, 0, 99), start=2):
            self.assertEqual(self.fs.request(1, arg, number), (REFUSED, 0), arg)

    def test_a_repeated_request_is_carried_out_once(self):
        self.assertEqual(self.fs.request(1, APPEND, 1), (OK, 1))
        self.assertEqual(self.fs.request(1, APPEND, 1), (OK, 1))
        self.assertEqual(self.fs.request(2, APPEND, 1), (OK, 2))  # counted for each client
        self.assertEqual(self.fs.request(1, APPEND, 2), (OK, 3))
        for number in (0, 1):  # no number, and an old one
            self.assertEqual(self.fs.request(1, APPEND, number), (REFUSED, 0))

    def test_a_held_call_is_answered_once(self):
        self.assertEqual(self.fs.request(1, APPEND_WAIT, 1)[0], HELD)
        self.assertEqual(self.fs.request(1, APPEND_WAIT, 1)[0], HELD)
        self.assertEqual(self.fs.request(1, APPEND, 2), (REFUSED, 0))  # one at a time
        self.assertEqual(self.fs.request(2, WAITING, 1), (OK, 1))
        self.assertEqual(self.fs.answers(), [])
        self.assertEqual(self.fs.request(2, APPEND, 2), (OK, 2))
        self.assertEqual(self.fs.answers(), [(1, OK, 2)])
        self.assertEqual(self.fs.request(1, APPEND_WAIT, 1), (OK, 2))  # the reply was lost
        self.assertEqual(self.fs.request(2, APPEND, 3), (OK, 3))
        self.assertEqual(self.fs.answers(), [])

    def test_an_aborted_call_is_not_answered_or_started_again(self):
        self.fs.request(1, APPEND_WAIT, 1)
        self.fs.request(2, APPEND_WAIT, 1)
        self.assertEqual(self.fs.answers(), [(1, OK, 2)])
        self.assertTrue(self.fs.clean_up(DRAIN, 2))
        self.assertEqual(self.fs.request(3, WAITING, 1), (OK, 1))  # draining leaves the call
        self.assertTrue(self.fs.clean_up(DRAIN | ABORT, 2))
        self.assertTrue(self.fs.clean_up(DRAIN | ABORT, 2))  # asking again does no harm
        self.assertEqual(self.fs.request(3, APPEND, 2), (OK, 3))
        self.assertEqual(self.fs.answers(), [])
        self.assertEqual(self.fs.request(2, APPEND_WAIT, 1), (FAILED, 0))
        self.assertEqual(self.fs.request(3, WAITING, 3), (OK, 0))

    def test_abort_clears_a_pending_answer(self):
        self.assertEqual(self.fs.request(1, APPEND_WAIT, 1)[0], HELD)
        self.assertEqual(self.fs.request(2, APPEND, 1), (OK, 2))
        self.assertTrue(self.fs.clean_up(ABORT, 1))
        self.assertEqual(self.fs.answers(), [])

    def test_badges_that_no_client_can_have(self):
        for badge in (0, 256, 2**64 - 1):
            self.assertFalse(self.fs.clean_up(ABORT, badge))
            self.assertEqual(self.fs.request(badge, APPEND, 1), (REFUSED, 0))

    def test_unknown_clean_up_steps_fail(self):
        for steps in (0, 4, ABORT | 4):
            self.assertFalse(self.fs.clean_up(steps, 1))


@unittest.skipIf(CC is None, "no C compiler")
class SanitiserTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.san = Server(TOOLS / "sanitiser" / "tool.c", Path(tmp.name) / f"{self.id()}.so")

    def test_allows_safe_summaries_and_refuses_the_rest(self):
        send = 1
        for number, value in enumerate((0, 1, 0xFF), start=1):
            self.assertEqual(self.san.request(1, send | value << 8, number), (OK, value))
        for number, arg in enumerate((send | 0x100 << 8, send | 0x5EC4E7 << 8,
                                      send | 1 << 63, 0, 2, 99), start=4):
            self.assertEqual(self.san.request(1, arg, number), (REFUSED, 0), arg)

    def test_repeated_request_and_invalid_numbers(self):
        send = 1
        self.assertEqual(self.san.request(1, send | 7 << 8, 1), (OK, 7))
        self.assertEqual(self.san.request(1, send | 7 << 8, 1), (OK, 7))
        self.assertEqual(self.san.request(1, send | 9 << 8, 0), (REFUSED, 0))
        self.assertEqual(self.san.request(1, send | 9 << 8, 1), (OK, 7))
        self.assertEqual(self.san.request(1, send | 9 << 8, 2), (OK, 9))
        self.assertEqual(self.san.request(1, send | 1 << 8, 1), (REFUSED, 0))

    def test_clean_up_valid_and_invalid(self):
        self.assertTrue(self.san.clean_up(DRAIN, 1))
        self.assertTrue(self.san.clean_up(ABORT, 1))
        self.assertTrue(self.san.clean_up(DRAIN | ABORT, 1))
        for badge in (0, 256, 2**64 - 1):
            self.assertFalse(self.san.clean_up(DRAIN | ABORT, badge))
        for steps in (0, 4, ABORT | 4):
            self.assertFalse(self.san.clean_up(steps, 1))


class ToolTests(unittest.TestCase):
    def setUp(self):
        self.sources = {p.parent.name: p for p in sorted(TOOLS.glob("*/tool.c"))}

    def test_one_directory_for_each_tool_in_the_register(self):
        plan = tomllib.loads((ROOT / "project" / "plan.toml").read_text(encoding="utf-8"))
        self.assertEqual(set(self.sources), {t["name"] for t in plan["tool"]})
        for name, path in self.sources.items():
            self.assertEqual(re.findall(r'\.name = "([^"]+)"', path.read_text(encoding="utf-8")), [name])

    @unittest.skipIf(CC is None, "no C compiler")
    def test_unfinished_tools_fail_and_clients_cannot_send_clean_up(self):
        sources = self.sources | {"network": ROOT / "sandbox" / "network" / "src" / "network.c"}
        with tempfile.TemporaryDirectory() as tmp:
            for name, path in sources.items():
                out = Path(tmp) / f"{name}.so"
                server = Server(path, out)

                def send(badge, op):
                    return server.send(badge, op, 1, 1).status

                source = path.read_text(encoding="utf-8")
                if ".handle = NULL" in source:
                    self.assertEqual(send(1, REQUEST), UNIMPLEMENTED, name)
                for steps, function in ((DRAIN, "drain"), (ABORT, "abort")):
                    if f".{function} = NULL" in source:
                        self.assertFalse(server.clean_up(steps, 1), (name, function))
                        self.assertFalse(server.clean_up(DRAIN | ABORT, 1), (name, function))
                for badge, op in ((0, REQUEST), (256, REQUEST), (1, 0), (1, 2), (1, 3)):
                    self.assertEqual(send(badge, op), REFUSED, (name, badge, op))


if __name__ == "__main__":
    unittest.main()
