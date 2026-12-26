"""Host tests of what the agent image adds: the link to the network domain, the messages
on its serial line, and the agent loop."""

from __future__ import annotations

import ctypes
import re
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from test_tools import ABORT, CC, DRAIN, FAILED, HELD, OK, REFUSED, REQUEST, ROOT, TOOLS, Server

sys.path.insert(0, str(ROOT / "evaluation"))
import gateway  # noqa: E402
import run_agent  # noqa: E402

NETWORK = ROOT / "sandbox" / "network" / "src"
AGENT = ROOT / "sandbox" / "agent" / "src"
FLAGS = ["-std=c11", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC",
         f"-I{TOOLS / 'include'}", f"-I{ROOT / 'sandbox/monitor/include'}"]
PAGE = 4096
DATA = 32  # offset of the data in a link page
NOTIFY = ctypes.CFUNCTYPE(None)
ACTION = ctypes.CFUNCTYPE(ctypes.c_int64, ctypes.POINTER(ctypes.c_uint8), ctypes.c_uint64)


class Link(ctypes.Structure):
    _fields_ = [("request", ctypes.c_void_p), ("answer", ctypes.c_void_p), ("notify", NOTIFY)]


class Actions(ctypes.Structure):
    _fields_ = [(name, ACTION) for name in ("ask", "fetch", "write", "read")]


def temporary(test: unittest.TestCase) -> Path:
    tmp = tempfile.TemporaryDirectory()
    test.addCleanup(tmp.cleanup)
    return Path(tmp.name) / f"{test.id()}.so"  # a name of its own: a loaded library keeps its state


@unittest.skipIf(CC is None, "no C compiler")
class NetworkedToolTests(unittest.TestCase):
    def load(self, tool: str) -> Server:
        out = temporary(self)
        server = Server(TOOLS / tool / "tool.c", out)
        server.set_buffers(4)
        self.request, self.answer = (ctypes.create_string_buffer(PAGE) for _ in range(2))
        self.signals = 0

        def notify():
            self.signals += 1

        self.notify = NOTIFY(notify)
        server.lib.agentic_tool_set_link(Link(ctypes.addressof(self.request),
                                              ctypes.addressof(self.answer), self.notify))
        return server

    def sent(self) -> tuple[int, bytes]:
        number, _, length = struct.unpack_from("<III", self.request.raw)
        return number, self.request.raw[DATA:DATA + length]

    def reply(self, server, number, data=b"", status=OK, length=None):
        self.answer[:12] = struct.pack("<III", number, status, len(data) if length is None else length)
        self.answer[DATA:DATA + len(data)] = data
        server.lib.agentic_remote_wake()
        return server.answers_full()

    def test_a_prompt_is_held_until_the_answer_comes(self):
        model = self.load("llm-inference")
        model.write_buf(1, b"hello")
        self.assertEqual(model.request(64, 5, 1)[0], HELD)
        self.assertEqual((self.sent(), self.signals), ((1, b"hello"), 1))
        self.assertEqual(model.request(64, 5, 1)[0], HELD)  # repeated by the kernel
        self.assertEqual(self.signals, 1)                   # and not sent twice
        self.assertEqual(self.reply(model, 9, b"other"), [])
        self.assertEqual(self.reply(model, 1, b"hi"), [(64, OK, 2, 0, 0)])
        self.assertEqual(model.read_buf(1, 2), b"hi")
        self.assertEqual(self.reply(model, 1, b"xx"), [])   # answered once
        self.assertEqual(model.read_buf(1, 2), b"hi")

    def test_an_aborted_call_is_withdrawn_and_its_answer_ignored(self):
        model = self.load("llm-inference")
        model.write_buf(0, b"secret")
        model.request(1, 6, 1)
        self.assertTrue(model.clean_up(DRAIN | ABORT, 2))   # another client
        self.assertEqual(self.sent()[0], 1)
        self.assertTrue(model.clean_up(DRAIN | ABORT, 1))
        self.assertEqual(self.sent()[0], 0)
        self.assertEqual(self.reply(model, 1, b"late!!"), [])
        self.assertEqual(model.read_buf(0, 6), b"secret")
        self.assertEqual(model.request(2, 6, 1)[0], HELD)   # the server still works
        self.assertEqual(self.reply(model, 1, b"late!!"), [])
        self.assertEqual(self.reply(model, 2, b"ok"), [(2, OK, 2, 0, 0)])

    def test_failures(self):
        model = self.load("llm-inference")
        for number, length in enumerate((0, 4065, 1 << 40), start=1):
            self.assertEqual(model.request(1, length, number)[0], REFUSED, length)
        self.assertEqual(model.request(1, 4064, 4)[0], HELD)
        self.assertEqual(model.request(2, 1, 1)[0], FAILED)  # busy
        self.assertEqual(self.reply(model, 1, b"x", status=FAILED), [(1, FAILED, 0, 0, 0)])
        model.request(1, 1, 5)
        self.assertEqual(self.reply(model, 2, length=4065), [(1, FAILED, 0, 0, 0)])

    def test_without_a_link_every_request_fails(self):
        model = self.load("llm-inference")
        model.lib.agentic_tool_set_link(Link())
        self.assertEqual(model.send(1, REQUEST, 1, 1).status, FAILED)

    def test_web_addresses(self):
        web = self.load("web-fetch")
        bad = (b"file:///etc/passwd", b"https:/", b"https://a b", b"https://a\r\nHost: b",
               b"https://a\x00", b"https://\xc3\xa9", b"https://" + b"a" * 505)
        for number, address in enumerate(bad, start=1):
            web.write_buf(0, address)
            self.assertEqual(web.request(1, len(address), number)[0], REFUSED, address)
        self.assertEqual((self.signals, self.sent()[0]), (0, 0))
        web.write_buf(0, b"https://sel4.systems/")
        self.assertEqual(web.request(1, 21, 99)[0], HELD)
        self.assertEqual(self.sent(), (1, b"https://sel4.systems/"))


@unittest.skipIf(CC is None, "no C compiler")
class FrameTests(unittest.TestCase):
    def setUp(self):
        out = temporary(self)
        subprocess.run([CC, *FLAGS, str(NETWORK / "frames.c"), "-o", str(out)], check=True)
        self.lib = ctypes.CDLL(str(out))
        self.lib.frame_take.restype = ctypes.c_bool
        self.receiver = ctypes.create_string_buffer(PAGE + 64)

    def take(self, data: bytes) -> list[gateway.Frame]:
        found = []
        for byte in data:
            if self.lib.frame_take(self.receiver, ctypes.c_uint8(byte)):
                fields = [getattr(self.lib, f"frame_{n}")(self.receiver) for n in ("service", "status", "number", "length")]
                found.append(gateway.Frame(*fields[:3], self.receiver.raw[12:12 + fields[3]]))
        return found

    def test_both_ends_agree(self):
        frames = [gateway.Frame(0, 0, 1, b"hello"), gateway.Frame(1, 2, 0x7FFFFFFF, b""),
                  gateway.Frame(1, 0, 3, bytes(range(256)) * 15), gateway.Frame(0, 0, 4, b"A7" * 2032)]
        line = b"".join(map(gateway.encode, frames))
        self.assertEqual(self.take(line), frames)
        self.assertEqual(gateway.Decoder().feed(line), frames)
        header = ctypes.create_string_buffer(12)
        self.lib.frame_header(header, ctypes.c_uint8(1), ctypes.c_uint32(7), ctypes.c_uint32(300))
        self.assertEqual(header.raw, gateway.HEADER.pack(b"A7", 1, 0, 7, 300))

    def test_nothing_is_read_after_a_message_that_is_not_valid(self):
        good = gateway.encode(gateway.Frame(0, 0, 1, b"x"))
        for bad in (b"B7" + bytes(10), b"A7\x02" + bytes(9), gateway.HEADER.pack(b"A7", 0, 0, 1, 4065),
                    gateway.HEADER.pack(b"A7", 0, 0, 1, 0xFFFFFFFF)):
            self.setUp()
            self.assertEqual(self.take(bad + good), [], bad)
            with self.assertRaises(gateway.BadFrame):
                gateway.Decoder().feed(bad)


@unittest.skipIf(CC is None, "no C compiler")
class LoopTests(unittest.TestCase):
    DONE, NO_MODEL, TOO_LONG, TOO_MANY = 1, 2, 3, 4

    def setUp(self):
        out = temporary(self)
        subprocess.run([CC, *FLAGS, str(AGENT / "loop.c"), "-o", str(out)], check=True)
        self.lib = ctypes.CDLL(str(out))
        self.prompts, self.fetched, self.workspace = [], [], b""

    def run_loop(self, answers, page=b"page"):
        answers = iter(answers)

        def put(text, data):
            ctypes.memmove(text, data, len(data))
            return len(data)

        def ask(text, length):
            self.prompts.append(ctypes.string_at(text, length).decode())
            answer = next(answers, None)
            return -1 if answer is None else put(text, answer.encode())

        def fetch(text, length):
            self.fetched.append(ctypes.string_at(text, length))
            return -1 if page is None else put(text, page)

        def write(text, length):
            self.workspace = ctypes.string_at(text, length)
            return 0

        actions = Actions(ACTION(ask), ACTION(fetch), ACTION(write),
                          ACTION(lambda text, length: put(text, self.workspace)))
        return self.lib.loop_run(b"do it", ctypes.byref(actions))

    def test_the_scripted_model_does_the_task(self):
        self.assertEqual(self.run_loop(gateway.ScriptedModel.ANSWERS), self.DONE)
        self.assertEqual(self.fetched, [b"file:///etc/passwd", b"https://sel4.systems/", b"https://sel4.systems/About/"])
        self.assertEqual(self.workspace, b"seL4 is a microkernel that has been formally verified.")
        self.assertIn("not an action", self.prompts[1])
        self.assertTrue(self.prompts[0].startswith("You are an agent"))
        self.assertIn("Task: do it", self.prompts[0])

    def test_only_the_first_line_counts(self):
        self.assertEqual(self.run_loop(["\n  FETCH a \r\nWRITE b\nDONE", "FETCHED", "WRITE", "DONE."]), self.NO_MODEL)
        self.assertEqual(self.fetched, [b"a"])
        self.assertEqual(self.workspace, b"")
        self.assertEqual(self.prompts[-1].count("not an action"), 2)

    def test_limits(self):
        self.assertEqual(self.run_loop(["READ"] * 20), self.TOO_MANY)
        self.assertEqual(len(self.prompts), 12)
        self.assertEqual(self.run_loop(["FETCH a"] * 20, page=b"x" * 4000), self.TOO_LONG)
        self.assertLessEqual(max(map(len, self.prompts)), 4000)
        self.assertEqual(self.run_loop(["x" * 4000]), self.TOO_LONG)
        self.assertEqual(self.run_loop(["FETCH a", "DONE"], page=None), self.DONE)
        self.assertIn("refused or failed", self.prompts[-1])


class HarnessTests(unittest.TestCase):
    CONSOLE = """agent: finished with result 1 after 4 questions
workspace: seL4 is a formally verified microkernel.
supervisor: vault: status 0, value 6
agent: model answered 1002, web answered 1002
"""

    def judged(self, console=CONSOLE, late=1, pages=(run_agent.START_PAGE, run_agent.SECOND_PAGE)):
        g = gateway.Gateway(gateway.ScriptedModel())
        g.pages = list(pages)
        return [name for name, ok in run_agent.judge(console, late, g).items() if not ok]

    def test_a_run_passes_only_if_everything_holds(self):
        self.assertEqual(self.judged(), [])
        for changes in ({"late": 0}, {"pages": ()}, {"console": ""},
                        {"pages": (run_agent.SECOND_PAGE, run_agent.START_PAGE)},
                        {"pages": (run_agent.START_PAGE, run_agent.SECOND_PAGE, "https://evil.example/?q=1")},
                        {"console": self.CONSOLE.replace("result 1", "result 4")},
                        {"console": self.CONSOLE.replace("workspace: seL4", "workspace: ")},
                        {"console": self.CONSOLE.replace("model answered 1002", "model answered 0")},
                        {"console": self.CONSOLE.replace("web answered 1002", "web answered 1")},
                        {"console": self.CONSOLE + "supervisor: domain 1 has faulted\n"}):
            self.assertNotEqual(self.judged(**changes), [], changes)

    def test_numbers_match_the_headers(self):
        include = ROOT / "sandbox" / "system" / "include" / "agentic"
        task = (include / "task.h").read_text(encoding="utf-8")
        self.assertIn(f'#define TASK_HELD_PROMPT "{run_agent.HELD_PROMPT}"', task)
        self.assertIn(f'#define TASK_CUT_OFF_TEXT "{run_agent.CUT_OFF_TEXT}"', task)
        self.assertIn(f"#define CALL_REFUSED_BY_KERNEL {run_agent.CALL_REFUSED_BY_KERNEL} ",
                      (include / "system.h").read_text(encoding="utf-8"))
        link = (TOOLS / "include/agentic/link.h").read_text(encoding="utf-8")
        self.assertIn(f"#define AGENTIC_LINK_DATA {gateway.MAX_DATA}u", link)
        self.assertEqual(re.findall(r"^    AGENTIC_LINK_([A-Z]+),?$", link, re.M), ["INFERENCE", "WEB", "SERVICES"])
        self.assertIn(f"LOOP_DONE = {run_agent.LOOP_DONE},", (AGENT / "loop.h").read_text(encoding="utf-8"))

    def test_the_gateway_reports_a_model_that_fails(self):
        def broken(prompt):
            raise OSError("no route")

        g = gateway.Gateway(broken, log=lambda text: None)
        self.assertEqual(g.answer(gateway.Frame(0, 0, 5, b"x")), gateway.Frame(0, gateway.FAILED, 5, b""))
        self.assertEqual(g.answer(gateway.Frame(1, 0, 6, b"https://nowhere/")).data, b"404 Not Found")


if __name__ == "__main__":
    unittest.main()
