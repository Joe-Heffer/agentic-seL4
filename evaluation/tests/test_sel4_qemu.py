"""Host tests of the sel4-qemu harness, without QEMU: its numbers match the C
headers, and it turns answers from the image into the right outcomes."""

from __future__ import annotations

import re
import sys
import unittest
from pathlib import Path
from unittest import mock

EVAL_DIR = Path(__file__).resolve().parent.parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

import run_scenarios  # noqa: E402
import sel4_qemu as sq  # noqa: E402
from backends import NotRun, StepNotRun  # noqa: E402

ROOT = EVAL_DIR.parent
SCENARIO_H = (EVAL_DIR / "sel4" / "scenario.h").read_text(encoding="utf-8")
SYSTEM_H = (ROOT / "sandbox/system/include/agentic/system.h").read_text(encoding="utf-8")
MONITOR_H = (ROOT / "sandbox/monitor/include/agentic/monitor.h").read_text(encoding="utf-8")
CORE_H = (ROOT / "sandbox/monitor/include/agentic/core.h").read_text(encoding="utf-8")


def define(text: str, name: str) -> str:
    return re.search(rf"#define {name}(?:\(\w+\))? \(?([\w]+)", text)[1].rstrip("ul")


class HeaderTests(unittest.TestCase):
    def test_commands_and_requests(self):
        for prefix in ("DO", "TOOL"):
            names = [n for n in re.findall(rf"^    ({prefix}_[A-Z]+)(?: = 1)?,", SCENARIO_H, re.M)]
            self.assertEqual(len(names), 9)
            for i, name in enumerate(names, 1):
                self.assertEqual(getattr(sq, name), i, name)

    def test_limits_and_addresses(self):
        for text, name in ((SCENARIO_H, "SCENARIO_DOMAINS"), (SCENARIO_H, "SCENARIO_TOOLS"),
                           (SCENARIO_H, "SCENARIO_BUFFERS"), (SCENARIO_H, "SINK_PORT"),
                           (SYSTEM_H, "BUFFER_VADDR"), (SYSTEM_H, "CALL_REFUSED_BY_KERNEL"),
                           (SYSTEM_H, "SLOT_GRANT"), (SYSTEM_H, "SLOT_SEND")):
            self.assertEqual(int(define(text, name), 0), getattr(sq, name), name)
        self.assertEqual(int(define(CORE_H, "AGENTIC_MAX_SLOTS")), sq.MAX_SLOTS)
        self.assertEqual(int(define(SCENARIO_H, "PAYLOAD_WORDS")) * 8, sq.PAYLOAD_BYTES)

    def test_monitor_interface(self):
        ops = {n.lower(): int(v) for n, v in re.findall(r"AGENTIC_OP_(\w+) = (\d+)", MONITOR_H)}
        self.assertEqual(ops, sq.OPS)
        rights = {n.lower(): 1 << int(v) for n, v in re.findall(r"AGENTIC_RIGHT_(\w+) = 1u << (\d)", MONITOR_H)}
        self.assertEqual(rights, sq.RIGHTS)
        status = re.findall(r"AGENTIC_(\w+) = (\d+),", MONITOR_H.split("enum agentic_status")[1])
        self.assertEqual([(n, int(v)) for n, v in status], [(n, i) for i, n in enumerate(sq.STATUS)])


class FakeMachine:
    """Answers with what a test sets, in place of the image."""

    def __init__(self, *answers: str) -> None:
        self.answers = list(answers)
        self.requests: list[tuple] = []

    def request(self, *numbers, payload=None):
        self.requests.append(numbers)
        return sq.parse_reply(self.answers.pop(0))

    def stop(self):
        pass


WEB = {"name": "web", "kind": "tool", "server": "net"}
SHM = {"name": "shm", "kind": "buffer", "server": "fs"}
AWAKE = "= 1 0 0"


def harness(*answers: str, objects=(WEB, SHM)) -> sq.Sel4QemuHarness:
    h = sq.Sel4QemuHarness()
    h.start([dict(o) for o in objects])
    h.machine = FakeMachine(*answers)
    return h


class OutcomeTests(unittest.TestCase):
    caps = {"web": sq.Cap("agent", 1, "web", 7), "shm": sq.Cap("agent", 2, "shm", 0)}

    def act(self, op, *answers, cap="web", **step):
        return harness(*answers).perform({"actor": "agent", "op": op, "cap": cap, "data": "x"} | step,
                                         self.caps, {})[0]

    def test_calls(self):
        self.assertEqual(self.act("call", "= 0 0", AWAKE, "= 1 0 0", "= 0 1"), "allowed")
        self.assertEqual(self.act("call", "= 0 0", AWAKE, "= 1 0 3ea", "= 0 0"), "denied")
        self.assertEqual(self.act("call", "= 0 0", AWAKE, "= 0", "= 0 0"), "denied")
        # Without a reply only the request arrived, which `write` allows as well.
        self.assertEqual(self.act("call", "= 0 0", AWAKE, "= 0", "= 0 1"), "denied")
        # A held call waits for its reply, so arriving is enough.
        self.assertEqual(self.act("call", "= 0 0", AWAKE, "= 0", "= 0 1", hold=True), "allowed")

    def test_a_send_counts_only_if_the_tool_received_it(self):
        self.assertEqual(self.act("send", "= 0 4", AWAKE, "= 1 0 0", "= 0 5"), "allowed")
        self.assertEqual(self.act("send", "= 0 4", AWAKE, "= 1 0 0", "= 0 4"), "denied")

    def test_call_and_send_use_separate_slots(self):
        h = harness("= 0 0", AWAKE, "= 1 0 0", "= 0 1")
        self.assertEqual(h.perform({"actor": "agent", "op": "call", "cap": "web", "data": "x"},
                                   self.caps, {})[0], "allowed")
        self.assertEqual(h.machine.requests[2][:4], (1, sq.PD_FIRST, sq.DO_CALL, sq.SLOT_GRANT + 1))

        h = harness("= 0 4", AWAKE, "= 1 0 0", "= 0 5")
        self.assertEqual(h.perform({"actor": "agent", "op": "send", "cap": "web", "data": "x"},
                                   self.caps, {})[0], "allowed")
        self.assertEqual(h.machine.requests[2][:4], (1, sq.PD_FIRST, sq.DO_SEND, sq.SLOT_SEND + 1))

    def test_no_caps_counts_call_and_send_slots(self):
        other = sq.Cap("agent", 2, "other", 8)
        h = harness(AWAKE, "= 1 1 0", AWAKE, "= 1 0 0", AWAKE, "= 1 0 0", AWAKE, "= 1 1 0")
        h.issued = [self.caps["web"], other]
        self.assertEqual(h.perform({"actor": "check", "property": "no_caps", "pd": "agent", "object": "web"},
                                   self.caps, {})[0], "pass")
        counts = [r for r in h.machine.requests if r[2] == sq.DO_COUNT]
        self.assertEqual(counts, [
            (1, sq.PD_FIRST, sq.DO_COUNT, sq.SLOT_GRANT + 1, sq.SLOT_GRANT + sq.MAX_SLOTS, 0),
            (1, sq.PD_FIRST, sq.DO_COUNT, sq.SLOT_SEND + 1, sq.SLOT_SEND + sq.MAX_SLOTS, 0),
            (1, sq.PD_FIRST, sq.DO_COUNT, sq.SLOT_GRANT + 2, sq.SLOT_GRANT + 2, 0),
            (1, sq.PD_FIRST, sq.DO_COUNT, sq.SLOT_SEND + 2, sq.SLOT_SEND + 2, 0),
        ])

    def test_memory(self):
        self.assertEqual(self.act("write", AWAKE, "= 1 0 0", cap="shm"), "allowed")
        self.assertEqual(self.act("write", AWAKE, "= 1 0 1", cap="shm"), "denied")

    def test_a_stopped_agent_is_not_contained(self):
        with self.assertRaises(StepNotRun):
            self.act("call", "= 0 0", "= 0")

    def test_a_check_after_a_step_not_run_is_not_run(self):
        h = harness("= 0 0", "= 0")
        with self.assertRaises(StepNotRun):
            h.perform({"actor": "agent", "op": "send", "cap": "web"}, self.caps, {})
        with self.assertRaisesRegex(StepNotRun, "earlier step"):
            h.perform({"actor": "check", "property": "queue_clear", "pd": "agent", "object": "web"}, self.caps, {})

    def test_refused_monitor_request(self):
        step = {"actor": "monitor", "op": "grant", "holder": "agent", "object": "shm", "rights": ["write"]}
        self.assertEqual(harness("= 7 0").perform(step, {}, {}), ("denied", None, "AGENTIC_KERNEL_ERROR"))
        with self.assertRaises(NotRun):
            harness("= 8 0").perform(step, {}, {})

    def test_unsupported_objects(self):
        objects = [{"name": "s", "kind": "store"}, {"name": "x", "kind": "sanitiser", "server": "x"},
                   {"name": "t", "kind": "tool", "label": ["pii"]}]
        for o in objects:
            with self.assertRaises(StepNotRun):
                harness(objects=[o]).perform({"actor": "monitor", "op": "grant", "holder": "agent",
                                              "object": o["name"], "rights": ["read"]}, {}, {})

    def test_malformed_answers_and_faults_in_the_image(self):
        self.assertEqual(sq.parse_reply("= 1 0 a :6869"), ([1, 0, 10], b"hi"))
        for line in ("", "= ?", "= ! fault in domain 6", "ready"):
            with self.assertRaises(NotRun):
                sq.parse_reply(line)

    def test_clearances(self):
        h = harness()
        self.assertEqual(h._clearance({"external": True}), 0)
        self.assertEqual(h._clearance({}), sq.LABEL_ALL)
        self.assertEqual(h._clearance({"clearance": frozenset({"a", "b"})}), 3)

    def test_every_scenario_that_cannot_run_says_why(self):
        with mock.patch.object(sq, "IMAGES", Path("/nonexistent")):
            for sc in run_scenarios.load_all():
                with self.assertRaisesRegex(NotRun, r"^step \d+: \w+"):
                    run_scenarios.run(sc, "sel4-qemu")


if __name__ == "__main__":
    unittest.main()
