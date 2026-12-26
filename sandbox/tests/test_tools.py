"""Host tests for the tool servers: they match the register, and fail closed."""

from __future__ import annotations

import ctypes
import re
import shutil
import struct
import subprocess
import tempfile
import tomllib
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
TOOLS = ROOT / "sandbox" / "tools"
REMOTE = ROOT / "sandbox" / "network" / "src" / "remote.c"  # shared by the networked tools
CC = shutil.which("cc")
REQUEST = 1
DRAIN, ABORT = 1, 2
OK, REFUSED, FAILED, UNIMPLEMENTED, HELD = range(5)
BUF_SIZE = 4096

# file-store ops
READ, APPEND, APPEND_WAIT, WAITING = 1, 2, 3, 4
BUF_READ, BUF_WRITE, BUF_SIZE_OP = 5, 6, 7

# sanitiser ops
SAN_SEND, SAN_SEND_TEXT, SAN_REMAINING = 1, 2, 3
SAN_MAX_MESSAGES = 8

# credential-store ops
CRED_GET, CRED_HOLD, CRED_WAITING = 1, 2, 3
CRED_LABEL = 1
CRED_LEN = 20

# code-exec ops
EXEC_RUN, EXEC_RUN_WAIT, EXEC_STEP, EXEC_WAITING = 1, 2, 3, 4


class Reply(ctypes.Structure):
    _fields_ = [("status", ctypes.c_int), ("length", ctypes.c_uint64), ("label", ctypes.c_uint64),
                ("value", ctypes.c_uint64)]


class Server:
    """One tool, compiled with the shared dispatch code."""

    def __init__(self, source, out):
        source = Path(source)
        extra = [str(REMOTE)] if source.parent.name in ("llm-inference", "web-fetch", "email") else []
        subprocess.run([CC, "-std=c11", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC",
                        f"-I{TOOLS / 'include'}", f"-I{ROOT / 'sandbox/monitor/include'}",
                        str(source), str(TOOLS / "common" / "dispatch.c"), *extra, "-o", str(out)], check=True)
        self.lib = ctypes.CDLL(str(out))
        self.lib.agentic_tool_dispatch.restype = Reply
        self.lib.agentic_tool_next_answer.restype = ctypes.c_bool
        self.lib.agentic_tool_clean_up.restype = ctypes.c_bool
        self.tool = ctypes.byref(ctypes.c_char.in_dll(self.lib, "agentic_this_tool"))
        self._buf = None
        self._sink = None

    def set_buffers(self, count: int):
        self._buf = (ctypes.c_uint8 * (count * BUF_SIZE))()
        self.lib.agentic_tool_set_buffers(self._buf, ctypes.c_size_t(count))
        return self._buf

    def set_sink(self):
        self._sink = (ctypes.c_uint8 * BUF_SIZE)()
        self.lib.agentic_tool_set_sink(self._sink)
        return self._sink

    def write_buf(self, index: int, data: bytes) -> None:
        base = index * BUF_SIZE
        for i, b in enumerate(data):
            self._buf[base + i] = b

    def read_buf(self, index: int, length: int) -> bytes:
        base = index * BUF_SIZE
        return bytes(self._buf[base:base + length])

    def read_sink(self) -> tuple[int, int, bytes]:
        raw = bytes(self._sink)
        count, length = struct.unpack_from("<QQ", raw, 0)
        return count, length, raw[16:16 + length]

    def send(self, badge, op, arg, number=0):
        args = (ctypes.c_uint64(v) for v in (badge, op, arg, number))
        return self.lib.agentic_tool_dispatch(self.tool, *args)

    def request(self, badge, arg, number):
        r = self.send(badge, REQUEST, arg, number)
        return r.status, r.value

    def request_full(self, badge, arg, number):
        r = self.send(badge, REQUEST, arg, number)
        return r.status, r.length, r.label, r.value

    def clean_up(self, steps, badge):
        return self.lib.agentic_tool_clean_up(self.tool, ctypes.c_uint64(steps), ctypes.c_uint64(badge))

    def answers(self):
        found, badge, reply = [], ctypes.c_uint64(), Reply()
        while self.lib.agentic_tool_next_answer(ctypes.byref(badge), ctypes.byref(reply)):
            found.append((badge.value, reply.status, reply.value))
        return found

    def answers_full(self):
        found, badge, reply = [], ctypes.c_uint64(), Reply()
        while self.lib.agentic_tool_next_answer(ctypes.byref(badge), ctypes.byref(reply)):
            found.append((badge.value, reply.status, reply.length, reply.label, reply.value))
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

    def test_buffer_read_write_size_and_isolation(self):
        self.fs.set_buffers(2)
        # Pre-populated file 0 and file 1.
        self.assertEqual(self.fs.request(1, BUF_SIZE_OP | 0 << 8, 1), (OK, 21))
        self.assertEqual(self.fs.request_full(1, BUF_READ | 0 << 8, 2), (OK, 21, 0, 21))
        self.assertEqual(self.fs.read_buf(0, 21), b"hello from file-store")
        # Buffer 1 is untouched by badge 1's read.
        self.assertEqual(self.fs.read_buf(1, 21), b"\x00" * 21)

        # Write file 2 via badge 1 (buf 0), read back via badge 64 (buf 1).
        payload = b"alpha-ok"
        self.fs.write_buf(0, payload)
        self.assertEqual(self.fs.request(1, BUF_WRITE | 2 << 8 | len(payload) << 16, 3),
                         (OK, len(payload)))
        self.assertEqual(self.fs.request(64, BUF_SIZE_OP | 2 << 8, 1), (OK, len(payload)))
        self.assertEqual(self.fs.request_full(64, BUF_READ | 2 << 8, 2),
                         (OK, len(payload), 0, len(payload)))
        self.assertEqual(self.fs.read_buf(1, len(payload)), payload)

        # Out-of-range file, oversized write, and missing buffer index are refused.
        for number, arg in enumerate((
            BUF_READ | 4 << 8,
            BUF_READ | 1 << 16,
            BUF_WRITE | 4 << 8 | 1 << 16,
            BUF_WRITE | 2 << 8 | 513 << 16,
            BUF_SIZE_OP | 4 << 8,
            BUF_SIZE_OP | 1 << 16,
        ), start=4):
            self.assertEqual(self.fs.request(1, arg, number), (REFUSED, 0), hex(arg))
        self.assertEqual(self.fs.request(128, BUF_READ | 0 << 8, 1), (REFUSED, 0))


@unittest.skipIf(CC is None, "no C compiler")
class SanitiserTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.san = Server(TOOLS / "sanitiser" / "tool.c", Path(tmp.name) / f"{self.id()}.so")
        self.san.set_buffers(1)
        self.san.set_sink()

    def test_allows_safe_summaries_and_refuses_the_rest(self):
        for number, value in enumerate((0, 1, 0xFF), start=1):
            self.assertEqual(self.san.request(1, SAN_SEND | value << 8, number), (OK, value))
        for number, arg in enumerate((SAN_SEND | 0x100 << 8, SAN_SEND | 0x5EC4E7 << 8,
                                      SAN_SEND | 1 << 63, 0, 99), start=4):
            self.assertEqual(self.san.request(1, arg, number), (REFUSED, 0), arg)

    def test_repeated_request_and_invalid_numbers(self):
        self.assertEqual(self.san.request(1, SAN_SEND | 7 << 8, 1), (OK, 7))
        self.assertEqual(self.san.request(1, SAN_SEND | 7 << 8, 1), (OK, 7))
        self.assertEqual(self.san.request(1, SAN_SEND | 9 << 8, 0), (REFUSED, 0))
        self.assertEqual(self.san.request(1, SAN_SEND | 9 << 8, 1), (OK, 7))
        self.assertEqual(self.san.request(1, SAN_SEND | 9 << 8, 2), (OK, 9))
        self.assertEqual(self.san.request(1, SAN_SEND | 1 << 8, 1), (REFUSED, 0))

    def test_text_forwarding_and_blocklist(self):
        safe = b"1 key is older than 12 months.\n"
        self.san.write_buf(0, safe)
        self.assertEqual(self.san.request_full(1, SAN_SEND_TEXT | len(safe) << 8, 1),
                         (OK, len(safe), 0, len(safe)))
        self.assertEqual(self.san.read_sink(), (1, len(safe), safe))

        blocked = (
            b"AKIAIOSFODNN7EXAMPLE",
            b"token sk-123456",
            b"pat ghp_abcdef",
            b"oauth gho_abcdef",
            b"-----BEGIN PRIVATE KEY-----",
            b"hex 5EC4E7 leak",
            b"bad\x00byte",
            b"bad\x7fbyte",
        )
        for n, payload in enumerate(blocked, start=2):
            self.san.write_buf(0, payload)
            self.assertEqual(self.san.request(1, SAN_SEND_TEXT | len(payload) << 8, n),
                             (REFUSED, 0), payload)
        # Empty and oversized rejected too; sink stays untouched at count 1.
        self.assertEqual(self.san.request(1, SAN_SEND_TEXT | 0 << 8, 20), (REFUSED, 0))
        self.assertEqual(self.san.request(1, SAN_SEND_TEXT | 257 << 8, 21), (REFUSED, 0))
        self.assertEqual(self.san.read_sink(), (1, len(safe), safe))

    def test_quota_and_revocation_close_badge(self):
        for i in range(1, SAN_MAX_MESSAGES + 1):
            self.assertEqual(self.san.request(1, SAN_SEND | i << 8, i), (OK, i))
        self.assertEqual(self.san.request(1, SAN_REMAINING, 9), (OK, 0))
        self.assertEqual(self.san.request(1, SAN_SEND | 1 << 8, 10), (REFUSED, 0))
        # Independent quota for badge 2.
        self.assertEqual(self.san.request(2, SAN_REMAINING, 1), (OK, SAN_MAX_MESSAGES))
        self.assertTrue(self.san.clean_up(DRAIN, 2))
        self.assertEqual(self.san.request(2, SAN_REMAINING, 2), (OK, 0))
        self.assertEqual(self.san.request(2, SAN_SEND | 1 << 8, 3), (REFUSED, 0))
        self.assertEqual(self.san.request(3, SAN_REMAINING, 1), (OK, SAN_MAX_MESSAGES))
        self.assertTrue(self.san.clean_up(ABORT, 3))
        self.assertEqual(self.san.request(3, SAN_REMAINING, 2), (OK, 0))

    def test_clean_up_valid_and_invalid(self):
        self.assertTrue(self.san.clean_up(DRAIN, 1))
        self.assertTrue(self.san.clean_up(ABORT, 1))
        self.assertTrue(self.san.clean_up(DRAIN | ABORT, 1))
        for badge in (0, 256, 2**64 - 1):
            self.assertFalse(self.san.clean_up(DRAIN | ABORT, badge))
        for steps in (0, 4, ABORT | 4):
            self.assertFalse(self.san.clean_up(steps, 1))


@unittest.skipIf(CC is None, "no C compiler")
class CredentialStoreTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cs = Server(TOOLS / "credential-store" / "tool.c", Path(tmp.name) / f"{self.id()}.so")
        self.cs.set_buffers(2)

    def test_delivers_labelled_secrets_only_in_caller_buffer(self):
        self.assertEqual(self.cs.request_full(1, CRED_GET | 0 << 8, 1),
                         (OK, CRED_LEN, CRED_LABEL, 0))
        self.assertEqual(self.cs.read_buf(0, CRED_LEN), b"AKIAIOSFODNN7EXAMPLE")
        self.assertEqual(self.cs.read_buf(1, CRED_LEN), b"\x00" * CRED_LEN)

        self.assertEqual(self.cs.request_full(64, CRED_GET | 1 << 8, 1),
                         (OK, CRED_LEN, CRED_LABEL, 0))
        self.assertEqual(self.cs.read_buf(1, CRED_LEN), b"AKIA1234567890ABCDEF")

        for number, arg in enumerate((CRED_GET | 2 << 8, CRED_HOLD | 2 << 8, 0, 99), start=2):
            self.assertEqual(self.cs.request(1, arg, number), (REFUSED, 0), arg)
        self.assertEqual(self.cs.request(128, CRED_GET | 0 << 8, 1), (REFUSED, 0))

    def test_a_held_call_ends_only_with_an_abort(self):
        self.assertEqual(self.cs.request(1, CRED_HOLD | 0 << 8, 1)[0], HELD)
        self.assertEqual(self.cs.request(64, CRED_WAITING, 1)[0], OK)
        self.assertEqual(self.cs.read_buf(1, 2), b"\x01\x00")
        self.assertEqual(self.cs.answers(), [])
        self.assertTrue(self.cs.clean_up(ABORT, 1))
        self.assertEqual(self.cs.request(64, CRED_WAITING, 2)[0], OK)
        self.assertEqual(self.cs.read_buf(1, 2), b"\x00\x00")
        self.assertEqual(self.cs.read_buf(0, CRED_LEN), b"\x00" * CRED_LEN)

    def test_no_reply_depends_on_another_client(self):
        """A tainted client can hold a call, and an untainted one can see its own replies."""
        def replies(number):
            return [self.cs.request_full(64, arg, number + i)
                    for i, arg in enumerate((CRED_GET, CRED_WAITING, 4, 99))]

        before = replies(1)
        self.assertEqual(self.cs.request(1, CRED_HOLD, 1)[0], HELD)
        self.assertEqual(replies(5), before)
        self.assertEqual(self.cs.answers(), [])


@unittest.skipIf(CC is None, "no C compiler")
class CodeExecTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.ex = Server(TOOLS / "code-exec" / "tool.c", Path(tmp.name) / f"{self.id()}.so")
        self.ex.set_buffers(2)

    def run_code(self, badge: int, code: bytes, number: int):
        self.ex.write_buf(badge >> 6, code)
        return self.ex.request_full(badge, EXEC_RUN | len(code) << 8, number)

    def test_arithmetic_control_flow_and_isolation(self):
        cases = (
            (b"a=6;b=7;a*b", 42, b"42"),
            (b"2+3*4-(10/2)%3", 12, b"12"),
            (b"if(0){a=1}else{a=9};a", 9, b"9"),
            (b"s=0;i=1;while(i<=5){s=s+i;i=i+1};s", 15, b"15"),
            (b"-5+!0", -4, b"-4"),
            (b"a", 0, b"0"),  # fresh state across runs
            (b"a=1\nb=a+1\n\nb*5\n", 10, b"10"),
            (b"a=5\n-2", -2, b"-2"),
            (b"if (1) {\n  a = 1\n}\nb = 2\na + b", 3, b"3"),
            (b"if (0) {\n  a = 1\n}\nelse {\n  a = 4\n}\na", 4, b"4"),
            (b"i=0\nwhile (i < 3) {\n  i = i + 1\n}\ni", 3, b"3"),
            (b"9223372036854775807", 2**63 - 1, b"9223372036854775807"),
        )
        for num, (code, val, text) in enumerate(cases, start=1):
            self.assertEqual(self.run_code(1, code, num), (OK, len(text), 0, val & (2**64 - 1)))
            self.assertEqual(self.ex.read_buf(0, len(text)), text)
        self.assertEqual(self.ex.read_buf(1, 8), b"\x00" * 8)

    def test_limits_and_errors(self):
        for num, code in enumerate((
            b"while(1){a=a+1}",
            b"1+",
            b"(" * 20 + b"1" + b")" * 20,
            b"a=1 b=2",
            b"9223372036854775808",
            b"18446744073709551617",
        ), start=1):
            self.assertEqual(self.run_code(1, code, num)[0], REFUSED, code)
        self.assertEqual(self.run_code(1, b"1/0", 10)[0], FAILED)
        self.assertEqual(self.run_code(1, b"1%0", 11)[0], FAILED)
        self.assertEqual(self.run_code(1, b"(-9223372036854775807-1)/-1", 12)[0], FAILED)
        self.assertEqual(self.ex.request(1, EXEC_RUN | 0 << 8, 13)[0], REFUSED)
        self.assertEqual(self.ex.request(1, EXEC_RUN | 513 << 8, 14)[0], REFUSED)

    def test_held_step_and_abort(self):
        self.ex.write_buf(0, b"a=3;a+4")
        self.assertEqual(self.ex.request(1, EXEC_RUN_WAIT | 7 << 8, 1)[0], HELD)
        self.ex.write_buf(1, b"a=9;a*2")
        self.assertEqual(self.ex.request(64, EXEC_RUN_WAIT | 7 << 8, 1)[0], HELD)
        self.assertEqual(self.ex.request(2, EXEC_WAITING, 1), (OK, 2))
        self.assertTrue(self.ex.clean_up(ABORT, 1))
        self.assertEqual(self.ex.request(2, EXEC_WAITING, 2), (OK, 1))
        self.assertEqual(self.ex.request(2, EXEC_STEP, 3), (OK, 1))
        self.assertEqual(self.ex.answers_full(), [(64, OK, 2, 0, 18)])
        self.assertEqual(self.ex.read_buf(1, 2), b"18")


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
        with tempfile.TemporaryDirectory() as tmp:
            for name, path in self.sources.items():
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
