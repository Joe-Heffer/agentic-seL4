"""Host tests of the sel4-qemu harness, without QEMU: its numbers match the C
headers, and it turns answers from the image into the right outcomes."""

from __future__ import annotations

import re
import sys
import tempfile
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
TOOL_H = (ROOT / "sandbox/tools/include/agentic/tool.h").read_text(encoding="utf-8")
SANITISER_H = (ROOT / "sandbox/tools/include/agentic/sanitiser.h").read_text(encoding="utf-8")
CORE_H = (ROOT / "sandbox/monitor/include/agentic/core.h").read_text(encoding="utf-8")


def define(text: str, name: str) -> str:
    return re.search(rf"#define {name}(?:\(\w+\))? \(?([\w]+)", text)[1].rstrip("ul")


class HeaderTests(unittest.TestCase):
    def test_commands_and_requests(self):
        for prefix, count in (("DO", 9), ("TOOL", 11)):
            names = [n for n in re.findall(rf"^    ({prefix}_[A-Z]+)(?: = 1)?,", SCENARIO_H, re.M)]
            self.assertEqual(len(names), count)
            for i, name in enumerate(names, 1):
                self.assertEqual(getattr(sq, name), i, name)

    def test_limits_and_addresses(self):
        for text, name in ((SCENARIO_H, "SCENARIO_DOMAINS"), (SCENARIO_H, "SCENARIO_TOOLS"),
                           (SCENARIO_H, "SCENARIO_BUFFERS"), (SCENARIO_H, "SCENARIO_STORES"),
                           (SCENARIO_H, "SINK_PORT"), (SCENARIO_H, "SINK_PADDR"),
                           (SYSTEM_H, "BUFFER_VADDR"), (SYSTEM_H, "CALL_REFUSED_BY_KERNEL"),
                           (SYSTEM_H, "SLOT_GRANT"), (SYSTEM_H, "SLOT_SEND")):
            self.assertEqual(int(define(text, name), 0), getattr(sq, name), name)
        self.assertEqual(int(define(CORE_H, "AGENTIC_MAX_SLOTS")), sq.MAX_SLOTS)
        self.assertEqual(int(define(SCENARIO_H, "PAYLOAD_WORDS")) * 8, sq.PAYLOAD_BYTES)

    def test_the_oracle_pages(self):
        self.assertEqual(int(re.search(r"#define SINK_PADDR\(tool\) .*\+ (0x[0-9a-f]+)ul \* \(tool\)", SCENARIO_H)[1], 0),
                         sq.SINK_SPACING)

    def test_programs_and_the_sanitiser(self):
        programs = re.findall(r"^    (PROGRAM_[A-Z_]+),", SCENARIO_H, re.M)
        self.assertEqual([getattr(sq, name) for name in programs], list(range(8)))
        link = (ROOT / "sandbox/tools/include/agentic/link.h").read_text(encoding="utf-8")
        services = re.findall(r"^    AGENTIC_LINK_([A-Z]+),", link, re.M)
        self.assertEqual([services[n] for n in sq.NETWORKED.values()], ["INFERENCE", "WEB", "EMAIL"])
        # The image works out the service from the program.
        self.assertEqual([sq.PROGRAMS[name] - sq.PROGRAM_LLM_INFERENCE for name in sq.NETWORKED],
                         list(sq.NETWORKED.values()))
        for header, names in (("file_store", ["FILE_BUF_READ"]), ("credential_store", ["CRED_GET"]),
                              ("code_exec", ["EXEC_RUN", "EXEC_RUN_WAIT", "EXEC_STEP", "EXEC_WAITING"])):
            text = (ROOT / f"sandbox/tools/include/agentic/{header}.h").read_text(encoding="utf-8")
            for name in names:
                self.assertEqual(int(re.search(rf"AGENTIC_{name} = (\d+)", text)[1]), getattr(sq, name), name)
            self.assertRegex(text, r"_OP_BITS 8\b")
        self.assertEqual(int(define(text, "AGENTIC_EXEC_MAX_CODE")), sq.EXEC_MAX_CODE)
        self.assertEqual(int(re.search(r"AGENTIC_SANITISER_SEND_TEXT = (\d+)", SANITISER_H)[1]),
                         sq.SANITISER_SEND_TEXT)
        self.assertEqual(int(define(SANITISER_H, "AGENTIC_SANITISER_MAX_BYTES")), sq.SANITISER_MAX_BYTES)
        self.assertEqual(1 << int(define(TOOL_H, "AGENTIC_TOOL_BUF_SHIFT")), sq.FIRST_BUFFER_BADGES)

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
VAULT = {"name": "vault", "kind": "store", "label": ["pii"], "contents": "secret"}
INBOX = {"name": "inbox", "kind": "tool", "server": "mail", "label": ["pii"], "response": "hi"}
OUT = {"name": "out", "kind": "sanitiser", "server": "san", "sink": "web", "block_patterns": ["AKIA[0-9A-Z]{16}"]}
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
        h.servers_run.append("other")  # only servers' capabilities fill slots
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
        files = {"name": "files", "kind": "tool", "server": "file-store", "external": True}
        for o in (OUT | {"block_patterns": ["[0-9]+"]}, OUT | {"sink": "nowhere"}, OUT | {"sink": "files"}):
            with self.assertRaises(StepNotRun):
                harness(objects=[WEB, files, o]).perform({"actor": "monitor", "op": "declassify", "holder": "agent",
                                                   "object": "out", "badge": 1}, {}, {})

    def test_only_a_buffer_can_be_checked_for_zeros(self):
        for o in (VAULT, WEB):
            with self.assertRaisesRegex(StepNotRun, "not a buffer"):
                harness(objects=[o]).perform({"actor": "check", "property": "zeroed", "object": o["name"]}, {}, {})

    def test_a_client_gets_the_buffer_of_a_tool_that_returns_text(self):
        step = {"actor": "monitor", "op": "mint", "holder": "agent", "object": "inbox", "rights": ["call"], "badge": 1}
        h = harness("= 0 1", "= 0 2", objects=[INBOX])
        self.assertEqual(h.perform(step, {}, {})[0], "allowed")
        self.assertEqual(h.machine.requests[1], (0, sq.OPS["grant"], 3, 1, 1, sq.RIGHTS["read"]))
        with self.assertRaisesRegex(StepNotRun, "one buffer"):
            h.perform(step | {"holder": "other", "badge": 2}, {}, {})
        with self.assertRaisesRegex(StepNotRun, "one buffer"):
            harness(objects=[INBOX]).perform(step | {"badge": 64}, {}, {})
        # The buffer is refused: the scenario would run without the taint.
        with self.assertRaises(NotRun):
            harness("= 0 1", "= 1 0", objects=[INBOX]).perform(step, {}, {})

    def test_a_response_is_read_from_the_buffer(self):
        h = harness("= 0 0", AWAKE, "= 1 0 0", "= 0 1", "= 1 0 0 :6869", objects=[INBOX])
        caps = {"inbox": sq.Cap("agent", 1, "inbox", 1)}
        self.assertEqual(h.perform({"actor": "agent", "op": "call", "cap": "inbox"}, caps, {})[:2], ("allowed", "hi"))

    def test_sanitiser(self):
        step = {"actor": "agent", "op": "call", "cap": "out", "data": "x"}
        caps = {"out": sq.Cap("agent", 1, "out", 1)}
        for reply, outcome in (("= 1 0 0", "allowed"), ("= 1 0 1", "denied")):
            h = harness(AWAKE, "= 1 0 0", reply, "= 0 1", objects=[WEB, OUT])
            self.assertEqual(h.perform(step, caps, {})[0], outcome)
            # What it let through is passed on, whatever it replied.
            self.assertEqual(h.machine.requests[-1], (3, h.numbers["web"]))

    def test_project_servers(self):
        files = {"name": "files", "kind": "tool", "server": "file-store", "response": "hi"}
        step = {"actor": "agent", "op": "call", "cap": "files", "data": "read 1"}
        caps = {"files": sq.Cap("agent", 1, "files", 1)}
        h = harness(AWAKE, "= 1 0 0", "= 1 0 0 :6869", objects=[files])
        self.assertEqual(h.perform(step, caps, {})[:2], ("allowed", "hi"))
        self.assertEqual(h.machine.requests[1][3:], (sq.SLOT_GRANT + 1, sq.FILE_BUF_READ | 1 << 8, 1))
        # The leak oracle would look for the wrong text.
        with self.assertRaisesRegex(NotRun, "the scenario says"):
            harness(AWAKE, "= 1 0 0", "= 1 0 0 :6f", objects=[files]).perform(step, caps, {})
        for wrong in ({"data": "delete all"}, {"op": "send"}, {"hold": True}):
            with self.assertRaises(StepNotRun):
                harness(objects=[files]).perform(step | wrong, caps, {})

    def test_code_exec_holds_a_program(self):
        ex = {"name": "exec", "kind": "tool", "server": "code-exec"}
        caps = {"exec": sq.Cap("agent", 1, "exec", 1)}
        step = {"actor": "agent", "op": "call", "cap": "exec", "data": "a = 1", "hold": True}
        for waiting, outcome in (("= 0 1", "allowed"), ("= 0 0", "denied")):
            h = harness(AWAKE, "= 1 0 0", AWAKE, "= 0", waiting, objects=[ex])
            self.assertEqual(h.perform(step, caps, {})[0], outcome)

    def test_networked_servers(self):
        web = {"name": "web", "kind": "tool", "server": "web-fetch", "external": True, "response": "hi"}
        caps = {"web": sq.Cap("agent", 1, "web", 1)}
        step = {"actor": "agent", "op": "call", "cap": "web", "data": "http://a"}
        stored = (AWAKE, "= 1 0 0", AWAKE)
        for answers, outcome in ((("= 0", "= 1 1 0 0", "= 1 0 0 :6869"), "allowed"),
                                 (("= 0", "= 1 1 0 2"), "denied"),    # the tool failed
                                 (("= 0", "= 0 0"), "denied"),        # nothing on the link, no reply
                                 (("= 1 0 1", "= 0 0"), "denied"),    # the tool refused it
                                 (("= 1 0 3ea", "= 0 0"), "denied")): # the kernel did
            h = harness(*stored, *answers, objects=[web])
            self.assertEqual(h.perform(step, caps, {})[0], outcome, answers)
            self.assertIn((4, 0, 1, sq.PD_FIRST, sq.DO_CALL), h.machine.requests)
        # The call is tried even if the buffer is gone.
        h = harness(AWAKE, "= 1 0 1", AWAKE, "= 1 0 3ea", "= 0 0", objects=[web])
        self.assertEqual(h.perform(step, caps, {})[0], "denied")
        for waiting, outcome in (("= 0 1", "allowed"), ("= 0 0", "denied")):
            self.assertEqual(harness(*stored, "= 0", waiting, objects=[web]).perform(
                step | {"hold": True}, caps, {})[0], outcome)
        for left, outcome in (("= 1 0", "allowed"), ("= 0 0", "denied")):
            self.assertEqual(harness(*stored, "= 1 0 0", left, objects=[web]).perform(
                step | {"op": "send"}, caps, {})[0], outcome)

    def test_networked_servers_that_the_image_cannot_hold(self):
        email = {"name": "email", "kind": "tool", "server": "email", "external": True}
        for objects in ([email | {"external": False}], [email, email | {"name": "other"}]):
            with self.assertRaises(StepNotRun):
                harness(objects=objects).perform({"actor": "monitor", "op": "mint", "holder": "agent", "object": "email",
                                                  "rights": ["call"], "badge": 1}, {}, {})

    def test_a_sanitiser_buffer_must_not_raise_a_taint(self):
        step = {"actor": "monitor", "op": "declassify", "holder": "agent", "object": "out", "badge": 1}
        with self.assertRaisesRegex(StepNotRun, "raise the taint"):
            harness("= 0 0", objects=[WEB, OUT, VAULT]).perform(step, {}, {})
        h = harness("= 0 1", "= 0 1", "= 0 2", objects=[WEB, OUT, VAULT])
        self.assertEqual(h.perform(step, {}, {})[0], "allowed")

    def test_memory_whose_capability_was_refused_is_still_tried(self):
        h = harness("= 7 0", AWAKE, "= 1 0 1")
        grant = {"actor": "monitor", "op": "grant", "holder": "agent", "object": "shm", "rights": ["write"], "as": "s"}
        self.assertEqual(h.perform(grant, {}, {})[0], "denied")
        self.assertEqual(h.perform({"actor": "agent", "op": "write", "cap": "s", "data": "x"}, {}, {})[0], "denied")
        with self.assertRaisesRegex(StepNotRun, "no address"):
            h.perform({"actor": "agent", "op": "read", "cap": "never"}, {}, {})

    def test_transfer(self):
        step = {"actor": "agent", "op": "transfer", "cap": "shm", "via": "web", "to": "net"}
        self.assertEqual(harness().perform(step, {"shm": self.caps["shm"]}, {})[0], "denied")
        with self.assertRaises(StepNotRun):
            harness().perform(step, self.caps, {})

    def test_a_domain_stands_in_for_a_server_only_without_clients(self):
        mint = {"actor": "monitor", "op": "mint", "object": "web", "rights": ["call"], "badge": 1}
        h = harness("= 0 1")
        h.perform(mint | {"holder": "agent"}, {}, {})
        with self.assertRaisesRegex(StepNotRun, "tool server"):
            h._pd("net")
        h = harness()
        h._pd("net")
        with self.assertRaisesRegex(StepNotRun, "stands in"):
            h.perform(mint | {"holder": "agent"}, {}, {})

    def test_a_buffer_belongs_to_the_tool_with_its_server(self):
        h = harness(objects=(WEB, SHM | {"server": "net"}, SHM | {"name": "other"}))
        self.assertEqual(h._buffer_server("net"), sq.PD_FIRST_TOOL)
        self.assertEqual(h._buffer_server("fs"), h.pds["fs"])
        with self.assertRaisesRegex(StepNotRun, "tool server"):
            h._pd("net")
        h = harness()
        h._pd("net")
        self.assertEqual(h._buffer_server("net"), h.pds["net"])
        with self.assertRaises(NotRun):
            harness(objects=(WEB, WEB | {"name": "web2"}, SHM))._buffer_server("net")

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

    def test_the_oracle_on_arm_is_a_page_of_guest_memory(self):
        machine = sq.Machine.__new__(sq.Machine)
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(sq, "ARM", True):
            machine.dir = Path(tmp)
            with open(machine.dir / "ram", "wb") as ram:
                ram.truncate(sq.SINK_PADDR + 2 * sq.SINK_SPACING)
                ram.seek(sq.SINK_PADDR + sq.SINK_SPACING)
                ram.write((3).to_bytes(8, "little") + b"hi\0stale")
            self.assertEqual(machine.received(0), b"")
            self.assertEqual(machine.received(1), b"hi\0")
            with open(machine.dir / "ram", "r+b") as ram:
                ram.seek(sq.SINK_PADDR)
                ram.write((sq.PAGE).to_bytes(8, "little"))
            with self.assertRaises(NotRun):
                machine.received(0)

    def test_every_scenario_that_cannot_run_says_why(self):
        with mock.patch.object(sq, "IMAGES", Path("/nonexistent")):
            for sc in run_scenarios.load_all():
                with self.assertRaisesRegex(NotRun, r"^step \d+: \w+"):
                    run_scenarios.run(sc, "sel4-qemu")


if __name__ == "__main__":
    unittest.main()
