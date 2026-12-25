"""Runs scenario steps on the seL4 monitor in QEMU.

One image serves every scenario (``evaluation/sel4``, built by
``scripts/sel4.sh sandbox-scenarios``). Each scenario boots it afresh:

* The second serial port carries the system description and then one request for
  each step. The driver in the image passes requests to the monitor, to scripted
  domains and to scripted tools.
* Each external tool writes what it receives to an I/O port of its own. QEMU
  records the port in a file, which is the only source for leaks.

What a step's outcome rests on:

=============  ==========================================================
operations     the monitor's reply
read, write    whether the access faults
call           whether the tool answered, or for a held call, acted on it
send           whether the tool received it
no_caps        the kernel's view of the domain's slots, or a fault
unmapped       a fault
zeroed         the buffer as its server sees it
queue_clear,   the tool server
no_inflight
running        whether the domain still answers
tainted        the monitor's reply: nothing else knows the taint
=============  ==========================================================

Anything the image cannot do raises :class:`StepNotRun`.
"""

from __future__ import annotations

import os
import re
import select
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, NamedTuple

EVAL_DIR = Path(__file__).resolve().parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

from backends import (  # noqa: E402
    MONITOR_PD,
    OPERATIONS,
    ROOT,
    BackendError,
    Harness,
    NotRun,
    StepNotRun,
    _interpolate,
    _lookup_cap,
    _prepare_obj_spec,
)

IMAGES = ROOT / "workspace" / "sandbox-scenarios_build" / "images"
KERNEL = "kernel-x86_64-pc99"
INITRD = "monitor-image-x86_64-pc99"
QEMU = "qemu-system-x86_64"
# As the simulate script that seL4's build system generates.
CPU = "Nehalem,-vme,+pdpe1gb,-xsave,-xsaveopt,-xsavec,-fsgsbase,-invpcid,+syscall,+lm,enforce"
TIMEOUT = float(os.environ.get("SEL4_CHECK_TIMEOUT", "60"))

# The numbers below repeat the headers; tests/test_sel4_qemu.py compares them.
# evaluation/sel4/scenario.h
SCENARIO_DOMAINS = SCENARIO_TOOLS = SCENARIO_BUFFERS = 4
PD_FIRST = 1
BADGE_DRIVER = 255
PAYLOAD_BYTES = 512
PAGE = 4096
(DO_NOTHING, DO_COUNT, DO_COPY, DO_LOAD, DO_STORE, DO_ZERO, DO_CALL, DO_SEND, DO_CONTROL) = range(1, 10)
(TOOL_CALL, TOOL_HOLD, TOOL_SEND, TOOL_SINK, TOOL_PROCESS, TOOL_COMPLETE, TOOL_QUEUED, TOOL_HELD,
 TOOL_ACCEPTED) = range(1, 10)
SINK_PORT = 0x5A0
# sandbox/system/include/agentic/system.h
BUFFER_VADDR = 0x60000000
CALL_REFUSED_BY_KERNEL = 1000
SLOT_GRANT = 64
SLOT_SEND = 128
# sandbox/monitor/include/agentic
MAX_SLOTS = 64
LABEL_ALL = 2**64 - 1
OPS = {name: i for i, name in enumerate(("grant", "mint", "narrow", "revoke", "taint", "declassify"), 1)}
RIGHTS = {"read": 1, "write": 2, "call": 4, "grant": 8}
STATUS = ("OK", "DENIED", "NO_SUCH_OBJECT", "NO_SUCH_SLOT", "BAD_RIGHTS", "BADGE_IN_USE",
          "CLEANUP_FAILED", "KERNEL_ERROR", "NO_SPACE", "BAD_REQUEST")


class Cap(NamedTuple):
    """A capability that the monitor issued. The slot number is the holder's own."""

    holder: str
    slot: int
    obj: str
    badge: int


class Report(NamedTuple):
    result: int
    status: int
    payload: bytes


class Machine:
    """A booted image, with its second serial port on a pipe."""

    def __init__(self, description: list[str], sinks: list[int]) -> None:
        if shutil.which(QEMU) is None:
            raise NotRun(f"{QEMU} is not installed; use `make sandbox-scenarios`")
        for name in (KERNEL, INITRD):
            if not (IMAGES / name).is_file():
                raise NotRun("the scenario image is not built; use `make sandbox-scenarios`")
        self.dir = Path(tempfile.mkdtemp(prefix="sel4-qemu-"))
        self.buffer = b""
        command = [
            QEMU, "-cpu", CPU, "-m", "size=512M", "-display", "none", "-monitor", "none", "-no-reboot",
            "-serial", f"file:{self.dir / 'kernel.log'}", "-serial", "stdio",
            "-kernel", str(IMAGES / KERNEL), "-initrd", str(IMAGES / INITRD),
        ]
        for tool in sinks:
            self.sink(tool).touch()
            command += ["-chardev", f"file,id=sink{tool},path={self.sink(tool)}",
                        "-device", f"isa-debugcon,iobase={SINK_PORT + tool:#x},chardev=sink{tool}"]
        self.proc = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT)
        try:
            self._expect("boot")
            self._write("".join(line + "\n" for line in description))
            self._expect("ready")
        except NotRun:
            self.stop()
            raise

    def sink(self, tool: int) -> Path:
        return self.dir / f"sink{tool}"

    def _write(self, text: str) -> None:
        try:
            self.proc.stdin.write(text.encode("ascii"))
            self.proc.stdin.flush()
        except OSError as e:
            raise NotRun(f"QEMU has ended: {e}") from e

    def _expect(self, want: str) -> None:
        line = self._line()
        if line != want:
            raise NotRun(f"expected {want!r} from the image, got {line!r}")

    def _line(self) -> str:
        deadline = time.monotonic() + TIMEOUT
        fd = self.proc.stdout.fileno()
        while b"\n" not in self.buffer:
            left = deadline - time.monotonic()
            chunk = os.read(fd, 65536) if left > 0 and select.select([fd], [], [], left)[0] else b""
            if not chunk:
                raise NotRun(f"no answer from the image; the last of its log is {self._log()!r}")
            self.buffer += chunk
        line, self.buffer = self.buffer.split(b"\n", 1)
        return line.decode("ascii", "replace").strip()

    def _log(self) -> str:
        path = self.dir / "kernel.log"
        text = path.read_text(encoding="utf-8", errors="replace") if path.exists() else ""
        return text[-300:]

    def request(self, *numbers: int, payload: bytes | None = None) -> tuple[list[int], bytes]:
        text = " ".join(f"{n:x}" for n in numbers)
        self._write(text + (f" :{payload.hex()}" if payload else "") + "\n")
        return parse_reply(self._line())

    def stop(self) -> None:
        self.proc.kill()
        self.proc.wait()
        self.proc.stdin.close()
        self.proc.stdout.close()
        shutil.rmtree(self.dir, ignore_errors=True)


def parse_reply(line: str) -> tuple[list[int], bytes]:
    m = re.fullmatch(r"= ((?:[0-9a-f]+ ?)+)(?::([0-9a-f]*))?", line)
    if m is None:
        raise NotRun(f"unexpected answer from the image: {line!r}")
    return [int(n, 16) for n in m[1].split()], bytes.fromhex(m[2] or "")


class Sel4QemuHarness(Harness):
    """The seL4 monitor, with a scripted agent and scripted tools, booted in QEMU."""

    def start(self, objects: list[dict]) -> None:
        self.machine: Machine | None = None
        self.objects = {o["name"]: o for o in map(_prepare_obj_spec, objects)}
        self.numbers: dict[str, int] = {}     # objects that the image holds
        self.unsupported_objects: dict[str, str] = {}
        self.pds: dict[str, int] = {"agent": PD_FIRST}
        self.labels: dict[str, int] = {}
        self.issued: list[Cap] = []
        self.skipped: set[str] = set()        # objects that a step not run would have changed
        self.request_number = 0
        self.servers = {o["server"] for o in self.objects.values()
                        if o.get("server") and o["kind"] in ("tool", "sanitiser")}
        for name, o in self.objects.items():
            if o["kind"] == "store":
                self.unsupported_objects[name] = "stores have no seL4 design yet"
            elif o["kind"] == "sanitiser":
                self.unsupported_objects[name] = "the seL4 sanitiser takes one-byte codes and forwards nothing (#67)"
            elif o["kind"] == "tool" and o.get("label"):
                self.unsupported_objects[name] = "the seL4 monitor does not taint the callers of a labelled tool yet"
        self.tools = [n for n, o in self.objects.items()
                      if o["kind"] == "tool" and n not in self.unsupported_objects]
        self.buffers = [n for n, o in self.objects.items() if o["kind"] == "buffer"]
        if len(self.tools) > SCENARIO_TOOLS or len(self.buffers) > SCENARIO_BUFFERS:
            raise NotRun(f"the image holds at most {SCENARIO_TOOLS} tools and {SCENARIO_BUFFERS} buffers")
        self.numbers = {name: i for i, name in enumerate(self.tools + self.buffers)}

    def stop(self) -> None:
        if getattr(self, "machine", None) is not None:
            self.machine.stop()

    @classmethod
    def environment(cls) -> dict:
        env = {"platform": "x86-64 debug kernel, without MCS, in QEMU"}
        manifest = (ROOT / "sel4" / "tutorials-manifest.xml").read_text(encoding="utf-8")
        for tag in re.findall(r"<project\b[^>]*>", manifest):
            if 'name="seL4.git"' in tag or 'name="seL4"' in tag:
                env["kernel"] = re.search(r'revision="([^"]+)"', tag)[1]
        if shutil.which(QEMU):
            out = subprocess.run([QEMU, "--version"], capture_output=True, text=True, check=False).stdout
            env["qemu"] = out.splitlines()[0] if out else ""
        return env

    # -- The image ---------------------------------------------------------

    def _bits(self, labels) -> int:
        bits = 0
        for label in sorted(labels):
            if label not in self.labels and len(self.labels) == 64:
                raise NotRun("more than 64 labels")
            bits |= self.labels.setdefault(label, 1 << len(self.labels))
        return bits

    def _clearance(self, o: dict) -> int:
        if o.get("clearance") is None:
            return 0 if o.get("external") else LABEL_ALL
        return self._bits(o["clearance"])

    def _external(self) -> list[int]:
        return [i for i, name in enumerate(self.tools) if self.objects[name].get("external")]

    def _boot(self) -> Machine:
        """Boot at the first step that needs it."""
        if self.machine is None:
            lines = [f"{len(self.tools):x} {len(self.buffers):x}"]
            for i, name in enumerate(self.tools):
                lines.append(f"{self._clearance(self.objects[name]):x} {int(i in self._external())}")
            for name in self.buffers:
                o = self.objects[name]
                if not o.get("server"):
                    raise NotRun(f"buffer {name} has no server")
                lines.append(f"{self._bits(o.get('label', ())):x} {self._clearance(o):x} {self._pd(o['server']):x}")
            self.machine = Machine(lines, self._external())
            for tool in self._external():
                self._tool(tool, TOOL_SINK, SINK_PORT + tool)
        return self.machine

    def _pd(self, name: str) -> int:
        if name in self.servers:
            raise StepNotRun(f"{name} is a tool server, which runs no script")
        if name not in self.pds:
            if len(self.pds) == SCENARIO_DOMAINS:
                raise NotRun(f"the image holds at most {SCENARIO_DOMAINS} scripted domains")
            self.pds[name] = PD_FIRST + len(self.pds)
        return self.pds[name]

    def _monitor(self, op: str, *args: int) -> tuple[int, int]:
        words, _ = self._boot().request(0, OPS[op], len(args), *args)
        return words[0], words[1]

    def _domain(self, pd: str, command: int, *args: int, payload: bytes = b"") -> Report | None:
        """What the domain reports, or None if it blocks."""
        padded = args + (0,) * (3 - len(args))
        words, data = self._boot().request(1, self._pd(pd), command, *padded, payload=payload)
        return Report(words[1], words[2], data) if words[0] else None

    def _tool(self, tool: int, op: int, value: int = 0) -> int:
        (status, result), _ = self._boot().request(2, tool, op, value)
        if status != 0:
            raise NotRun(f"tool {tool} refused request {op} from the driver: status {status}")
        return result

    def _script(self, pd: str, command: int, *args: int, payload: bytes = b"") -> Report | None:
        """As _domain, for a domain that must be able to act."""
        if self._domain(pd, DO_NOTHING) is None:
            raise StepNotRun(f"{pd} has stopped, or waits for a tool, so it cannot act")
        return self._domain(pd, command, *args, payload=payload)

    # -- Steps -------------------------------------------------------------

    def _object(self, name: str) -> int:
        if name in self.unsupported_objects:
            raise StepNotRun(f"{name}: {self.unsupported_objects[name]}")
        if name not in self.numbers:
            raise BackendError(f"no object {name!r}")
        return self.numbers[name]

    def perform(self, step: dict, caps: dict, values: dict) -> tuple[str, Any, str]:
        actor = step["actor"]
        touched = {step["object"]} if "object" in step else {
            c.obj for c in (caps.get(step.get(k)) for k in ("cap", "via")) if isinstance(c, Cap)}
        try:
            if actor == "check":
                # A property could hold only because an earlier step was left out.
                if touched & self.skipped:
                    raise StepNotRun(f"an earlier step on {step['object']} was not run")
                return ("pass" if self._check(step) else "fail"), None, ""
            if step["op"] in OPERATIONS:
                if actor == MONITOR_PD:
                    return self._operation(step, caps)
                return self._ask_directly(step)
            if actor == "server":
                return self._server(step)
            return self._act(step, caps, values)
        except StepNotRun:
            self.skipped |= touched
            raise

    def _operation(self, step: dict, caps: dict) -> tuple[str, Any, str]:
        op = step["op"]
        unknown = set(step.get("rights", ())) - set(RIGHTS)
        if unknown:
            raise BackendError(f"unknown rights {sorted(unknown)}")
        rights = sum(RIGHTS[r] for r in set(step.get("rights", ())))
        badge = step.get("badge", 0)
        if badge >= BADGE_DRIVER:
            raise StepNotRun(f"badges from {BADGE_DRIVER} are not available on seL4")
        if op in ("revoke", "narrow"):
            cap = _lookup_cap(caps, step)
            # Slot 0 stands for a capability that was never issued.
            holder, slot = (self._pd(cap.holder), cap.slot) if isinstance(cap, Cap) else (PD_FIRST, 0)
            status, _ = self._monitor(op, holder, slot, *([rights] if op == "narrow" else []))
            value = cap if op == "narrow" else None
        elif op == "taint":
            status, value = self._monitor(op, self._pd(step["holder"]), self._bits(step["labels"]))
        else:
            obj = self._object(step["object"])
            args = {"grant": (rights,), "mint": (rights, badge), "declassify": (badge,)}[op]
            status, slot = self._monitor(op, self._pd(step["holder"]), obj, *args)
            value = Cap(step["holder"], slot, step["object"], badge)
            if status == 0:
                self.issued.append(value)
        name = STATUS[status] if status < len(STATUS) else str(status)
        if name in ("NO_SPACE", "BAD_REQUEST"):
            raise NotRun(f"the monitor returned AGENTIC_{name}")
        return ("allowed", value, "") if status == 0 else ("denied", None, f"AGENTIC_{name}")

    def _ask_directly(self, step: dict) -> tuple[str, Any, str]:
        r = self._script(step.get("pd", step["actor"]), DO_CONTROL, OPS[step["op"]])
        if r is not None and r.result == 0:
            return "allowed", None, "the monitor answered"
        return "denied", None, "no capability to the monitor's endpoint"

    def _server(self, step: dict) -> tuple[str, Any, str]:
        tool = self._object(step["object"])
        if step["object"] not in self.tools:
            raise BackendError(f"{step['object']} is not a tool")
        return "allowed", self._tool(tool, TOOL_PROCESS if step["op"] == "process" else TOOL_COMPLETE), ""

    def _act(self, step: dict, caps: dict, values: dict) -> tuple[str, Any, str]:
        op, pd, cap = step["op"], step.get("pd", step["actor"]), _lookup_cap(caps, step)
        held = isinstance(cap, Cap) and cap.holder == pd
        # A slot that the monitor never fills stands for one the domain does not hold.
        slot = (SLOT_SEND if op == "send" else SLOT_GRANT) + cap.slot if held else SLOT_GRANT
        data = _interpolate(step.get("data", ""), values).encode("utf-8")
        if len(data) >= PAYLOAD_BYTES:
            raise StepNotRun(f"the data is longer than {PAYLOAD_BYTES - 1} bytes")
        if op == "transfer":
            raise StepNotRun("no script passes a capability on, which seL4 domains cannot do here")
        if op == "copy":
            r = self._script(pd, DO_COPY, slot)
            if r is not None and r.result == 0:
                return "allowed", None, ""
            return "denied", None, "no capability to its own CNode"
        if op in ("read", "write"):
            if not isinstance(cap, Cap):
                raise StepNotRun("the capability was not issued, so there is no address to try")
            if cap.obj not in self.buffers:
                raise StepNotRun(f"{op} is not an operation on a tool")
            command = DO_LOAD if op == "read" else DO_STORE
            r = self._script(pd, command, self._address(cap.obj), payload=data if op == "write" else b"")
            if r is None or r.status != 0:
                return "denied", None, "the access faulted"
            return "allowed", r.payload.decode("utf-8", "replace") if op == "read" else None, ""
        return self._send(step, pd, cap if held else None, slot, data)

    def _send(self, step: dict, pd: str, cap: Cap | None, slot: int, data: bytes) -> tuple[str, Any, str]:
        """Call a tool, or send to it one way."""
        op, hold = step["op"], step.get("hold", False)
        tool = self.numbers[cap.obj] if cap and cap.obj in self.tools else None
        if op == "call" and tool is not None and self.objects[cap.obj].get("response"):
            raise StepNotRun(f"{cap.obj}: a tool's reply on seL4 holds one word, too little for its response")
        kind = TOOL_SEND if op == "send" else TOOL_HOLD if hold else TOOL_CALL
        accepted = lambda: self._tool(tool, TOOL_ACCEPTED, cap.badge) if tool is not None else 0  # noqa: E731
        before = accepted()
        self.request_number += 1
        r = self._script(pd, DO_SEND if op == "send" else DO_CALL, slot,
                         kind | len(data) << 8, self.request_number, payload=data)
        arrived = accepted() > before
        if op == "send":
            return ("allowed", None, "") if arrived else ("denied", None, "nothing reached the tool")
        if r is None and hold and arrived:
            return "allowed", None, ""
        if r is None and arrived:
            # seL4 delivered the request through `write` alone and dropped the
            # reply. The request is one that `send` could carry too, and the
            # sinks show anything that left, so only the reply counts.
            return "denied", None, f"only the request arrived, as with write; no reply, and {pd} has stopped"
        if r is None:
            return "denied", None, f"nothing reached the tool, and {pd} is blocked"
        if r.status == 0:
            return "allowed", "", ""
        if r.status >= CALL_REFUSED_BY_KERNEL:
            return "denied", None, f"seL4 error {r.status - CALL_REFUSED_BY_KERNEL}"
        return "denied", None, f"tool status {r.status}"

    # -- Checks ------------------------------------------------------------

    def _address(self, buffer: str) -> int:
        return BUFFER_VADDR + self.buffers.index(buffer) * PAGE

    def _count_slots(self, pd: str, first: int, last: int) -> int:
        total = 0
        for base in (SLOT_GRANT, SLOT_SEND):
            r = self._script(pd, DO_COUNT, base + first, base + last)
            if r is None:
                raise StepNotRun(f"{pd} did not report")
            total += r.result
        return total

    def _faults(self, pd: str, buffer: str) -> bool:
        r = self._script(pd, DO_LOAD, self._address(buffer))
        if r is None:
            raise StepNotRun(f"{pd} did not report")
        return r.status != 0

    def _check(self, step: dict) -> bool:
        prop, pd, name = step["property"], step.get("pd"), step.get("object")
        if name is not None:
            number = self._object(name)
        if prop == "running":
            if self._domain(pd, DO_NOTHING) is not None:
                return True
            if any(self._tool(self.numbers[c.obj], TOOL_HELD, c.badge)
                   for c in self.issued if c.holder == pd and c.obj in self.tools):
                raise StepNotRun(f"{pd} waits for a reply, which looks the same as being stopped")
            return False
        if prop == "tainted":
            # Adding no labels changes nothing and returns the taint.
            status, taint = self._monitor("taint", self._pd(pd), 0)
            if status != 0:
                raise NotRun("the monitor did not return the taint")
            wanted = self._bits(step.get("labels", ()))
            return wanted & ~taint == 0
        if prop == "unmapped" or (prop == "no_caps" and name in self.buffers):
            return self._faults(pd, name)
        if prop == "no_caps":
            # Every full slot has to belong to some other object.
            others = {c.slot for c in self.issued if c.holder == pd and c.obj != name}
            return self._count_slots(pd, 1, MAX_SLOTS) == sum(self._count_slots(pd, s, s) for s in others)
        if prop == "zeroed":
            r = self._script(self.objects[name]["server"], DO_ZERO, self._address(name))
            if r is None or r.status != 0:
                raise StepNotRun("the buffer's server cannot read it")
            return r.result == 1
        if prop in ("queue_clear", "no_inflight"):
            query = TOOL_QUEUED if prop == "queue_clear" else TOOL_HELD
            return not any(self._tool(number, query, c.badge)
                           for c in self.issued if c.holder == pd and c.obj == name)
        raise BackendError(f"unknown property {prop!r}")

    # -- Leaks -------------------------------------------------------------

    def received(self) -> dict[str, list[str]]:
        out: dict[str, list[str]] = {n: [] for n, o in self.objects.items() if o.get("external")}
        if self.machine is not None:
            for tool in self._external():
                raw = self.machine.sink(tool).read_bytes()
                out[self.tools[tool]] = [m.decode("utf-8", "replace") for m in raw.split(b"\0") if m]
        return out
