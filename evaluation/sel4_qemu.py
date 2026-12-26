"""Runs scenario steps on the seL4 monitor in QEMU.

One image serves every scenario (``evaluation/sel4``, built by
``scripts/sel4.sh sandbox-scenarios``). Each scenario boots it afresh:

* The second serial port carries the system description and then one request for
  each step. The driver in the image passes requests to the monitor, to scripted
  domains and to scripted tools.
* Each external tool writes what it receives to an I/O port of its own. QEMU
  records the port in a file, which is the only source for leaks. On bcm2711 it is
  a page of the guest's memory instead, and QEMU keeps that memory in a file.
* A tool that returns text shares a buffer with its client, and the harness grants
  the client `read` on it when it mints `call`, as the supervisor has to. The
  buffer has the tool's label, which the mint has given the client already.
* A sanitiser is the project's own server (``sandbox/tools/sanitiser``), with its
  fixed rules. The driver passes what it lets through to the tool behind it.
* A tool whose ``server`` is ``file-store``, ``credential-store`` or ``code-exec``
  is the project's own server too. Its answer has to be the scenario's `response`.
* So is one whose ``server`` is ``llm-inference``, ``web-fetch`` or ``email``. The
  driver is at the other end of its link, in place of the network domain. It writes
  each request that it finds there to the tool's port, and answers with `response`.

What a step's outcome rests on:

=============  ==========================================================
operations     the monitor's reply
read, write    whether the access faults
call           whether the tool answered, or for a held call, acted on it
send           whether the tool received it
copy           the kernel's error
transfer       that the domain holds nothing to send it through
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

PLATFORM = os.environ.get("SEL4_PLAT", "pc99")
ARM = PLATFORM == "bcm2711"
QEMU = "qemu-system-aarch64" if ARM else "qemu-system-x86_64"
IMAGE_FILES = ("monitor-image-arm-bcm2711",) if ARM else ("kernel-x86_64-pc99", "monitor-image-x86_64-pc99")
# As the simulate script that seL4's build system generates.
CPU = "Nehalem,-vme,+pdpe1gb,-xsave,-xsaveopt,-xsavec,-fsgsbase,-invpcid,+syscall,+lm,enforce"
MEMORY = "2G" if ARM else "512M"


def images(name: str) -> Path:
    """Where scripts/sel4.sh (image_name) puts an image."""
    return ROOT / "workspace" / f"{name}{f'-{PLATFORM}' if ARM else ''}_build" / "images"


def qemu_command(directory: Path, console: Path) -> list[str]:
    """Boot an image with the kernel's console in a file, and the serial port that leads
    out of the system on standard input and output."""
    common = ["-m", MEMORY, "-display", "none", "-monitor", "none", "-no-reboot"]
    files = [str(directory / name) for name in IMAGE_FILES]
    if ARM:
        # The PL011 is the machine's first port, and the kernel uses the second.
        # Without the option for its interrupt controller, no interrupt arrives
        # (sandbox/system/simulate_bcm2711.py).
        return [QEMU, "-machine", "raspi4b", "-global", "arm_gic.has-security-extensions=on", *common, "-serial", "stdio", "-serial", f"file:{console}",
                "-kernel", files[0]]
    return [QEMU, "-cpu", CPU, *common, "-serial", f"file:{console}", "-serial", "stdio",
            "-kernel", files[0], "-initrd", files[1]]


IMAGES = images("sandbox-scenarios")
TIMEOUT = float(os.environ.get("SEL4_CHECK_TIMEOUT", "60"))

# The numbers below repeat the headers; tests/test_sel4_qemu.py compares them.
# evaluation/sel4/scenario.h
SCENARIO_DOMAINS = SCENARIO_TOOLS = SCENARIO_BUFFERS = SCENARIO_STORES = 4
(PROGRAM_SCRIPTED, PROGRAM_SANITISER, PROGRAM_FILE_STORE, PROGRAM_CREDENTIAL_STORE,
 PROGRAM_CODE_EXEC, PROGRAM_LLM_INFERENCE, PROGRAM_WEB_FETCH, PROGRAM_EMAIL) = range(8)
PD_FIRST = 1
PD_FIRST_TOOL = PD_FIRST + SCENARIO_DOMAINS + 1  # after the scripted domains and the probe
BADGE_DRIVER = 255
PAYLOAD_BYTES = 512
PAGE = 4096
(DO_NOTHING, DO_COUNT, DO_COPY, DO_LOAD, DO_STORE, DO_ZERO, DO_CALL, DO_SEND, DO_CONTROL) = range(1, 10)
(TOOL_CALL, TOOL_HOLD, TOOL_SEND, TOOL_SINK, TOOL_PROCESS, TOOL_COMPLETE, TOOL_QUEUED, TOOL_HELD,
 TOOL_ACCEPTED, TOOL_RESPONSE, TOOL_FORWARD) = range(1, 12)
SINK_PORT = 0x5A0
SINK_PADDR, SINK_SPACING = 0x60000000, 0x1000000
# sandbox/system/include/agentic/system.h
BUFFER_VADDR = 0x60000000
CALL_REFUSED_BY_KERNEL = 1000
SLOT_GRANT = 64
SLOT_SEND = 128
# sandbox/tools/include/agentic
FIRST_BUFFER_BADGES = 64  # badges below this use a tool's first buffer
FILE_BUF_READ = 5
CRED_GET = 1
EXEC_RUN, EXEC_RUN_WAIT, EXEC_STEP, EXEC_WAITING = range(1, 5)
EXEC_MAX_CODE = 512
SANITISER_SEND_TEXT = 2
SANITISER_MAX_BYTES = 256
# The rules in sandbox/tools/sanitiser/tool.c that a scenario may ask for.
SANITISER_PATTERNS = {"AKIA[0-9A-Z]{16}"}
# The servers in sandbox/tools that a tool can name as its `server`.
PROGRAMS = {"file-store": PROGRAM_FILE_STORE, "credential-store": PROGRAM_CREDENTIAL_STORE,
            "code-exec": PROGRAM_CODE_EXEC, "llm-inference": PROGRAM_LLM_INFERENCE,
            "web-fetch": PROGRAM_WEB_FETCH, "email": PROGRAM_EMAIL}
# Those that reach an outside service, and its number in sandbox/tools/include/agentic/link.h.
NETWORKED = {"llm-inference": 0, "web-fetch": 1, "email": 2}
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
        for name in IMAGE_FILES:
            if not (IMAGES / name).is_file():
                raise NotRun("the scenario image is not built; use `make sandbox-scenarios`")
        self.dir = Path(tempfile.mkdtemp(prefix="sel4-qemu-"))
        self.buffer = b""
        command = qemu_command(IMAGES, self.dir / "kernel.log")
        if ARM:
            command += ["-object", f"memory-backend-file,id=ram,size={MEMORY},mem-path={self.dir / 'ram'},share=on",
                        "-machine", "memory-backend=ram"]
        for tool in () if ARM else sinks:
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

    def received(self, tool: int) -> bytes:
        """What an external tool has written, as seen from outside the guest."""
        if not ARM:
            return self.sink(tool).read_bytes()
        with open(self.dir / "ram", "rb") as ram:
            ram.seek(SINK_PADDR + tool * SINK_SPACING)
            page = ram.read(PAGE)
        length = int.from_bytes(page[:8], "little")
        if length > PAGE - 8:
            raise NotRun(f"the leak oracle of tool {tool} is not valid")
        return page[8:8 + length]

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
        self.refused: dict[str, str] = {}     # names of capabilities refused -> their objects
        self.stand_ins: set[str] = set()      # servers that a scripted domain plays
        self.owners: set[str] = set()         # tool servers that a scenario's buffer belongs to
        self.readers: dict[str, str] = {}     # tools that return text -> who has their buffer
        self.request_number = 0
        self.servers = {o["server"] for o in self.objects.values()
                        if o.get("server") and o["kind"] in ("tool", "sanitiser")}
        for name, o in self.objects.items():
            if o["kind"] == "sanitiser":
                extra = set(o.get("block_patterns", ())) - SANITISER_PATTERNS
                if extra:
                    self.unsupported_objects[name] = f"the seL4 sanitiser has no rule for {sorted(extra)}"
                elif self.objects.get(o.get("sink"), {}).get("kind") != "tool":
                    self.unsupported_objects[name] = "the sanitiser has no tool behind it"
                elif self.objects[o["sink"]].get("server") in PROGRAMS:
                    self.unsupported_objects[name] = "only a scripted tool can be behind the sanitiser"
            elif o["kind"] == "tool" and o.get("server") in PROGRAMS:
                if bool(o.get("external")) != (o["server"] in NETWORKED):
                    self.unsupported_objects[name] = (
                        f"{o['server']} is {'always' if o['server'] in NETWORKED else 'not'} external")
                elif any(p["kind"] == "tool" and p.get("server") == o["server"]
                         for n, p in self.objects.items() if n != name) and o["server"] in NETWORKED:
                    self.unsupported_objects[name] = f"the image has one {o['server']}"
        named = {kind: [n for n, o in self.objects.items()
                        if o["kind"] == kind and n not in self.unsupported_objects]
                 for kind in ("tool", "sanitiser", "buffer", "store")}
        self.programs = {n: self.objects[n]["server"] for n in named["tool"]
                         if self.objects[n].get("server") in PROGRAMS}
        self.tools = [n for n in named["tool"] if n not in self.programs]  # scripted
        self.sanitisers = named["sanitiser"]
        self.servers_run = self.tools + list(self.programs) + self.sanitisers
        self.buffers, self.stores = named["buffer"], named["store"]
        for what, names, most in (("tools", self.servers_run, SCENARIO_TOOLS),
                                  ("sanitisers", self.sanitisers, 1),
                                  ("buffers", self.buffers, SCENARIO_BUFFERS),
                                  ("stores", self.stores, SCENARIO_STORES)):
            if len(names) > most:
                raise NotRun(f"the image holds at most {most} {what}")
        for name in self.stores:
            if len(self._bytes(self.objects[name].get("contents", ""))) >= PAYLOAD_BYTES:
                raise NotRun(f"the contents of {name} are too long")
        self.shared = [n for n in self.servers_run if self._shares_buffer(n)]
        self.memory = self.buffers + self.stores + [f"{n}'s buffer" for n in self.shared]
        self.numbers = {name: i for i, name in enumerate(self.servers_run + self.memory)}

    def stop(self) -> None:
        if getattr(self, "machine", None) is not None:
            self.machine.stop()

    @classmethod
    def environment(cls) -> dict:
        kernel = "AArch64 (Raspberry Pi 4, with hypervisor support)" if ARM else "x86-64"
        env = {"platform": f"{kernel} debug kernel, without MCS, in QEMU"}
        manifest = (ROOT / "sel4" / "tutorials-manifest.xml").read_text(encoding="utf-8")
        for tag in re.findall(r"<project\b[^>]*>", manifest):
            if 'name="seL4.git"' in tag or 'name="seL4"' in tag:
                env["kernel"] = re.search(r'revision="([^"]+)"', tag)[1]
        if shutil.which(QEMU):
            out = subprocess.run([QEMU, "--version"], capture_output=True, text=True, check=False).stdout
            env["qemu"] = out.splitlines()[0] if out else ""
        return env

    @staticmethod
    def _bytes(text: str) -> bytes:
        return text.encode("utf-8")

    def _shares_buffer(self, name: str) -> bool:
        o = self.objects[name]
        return o["kind"] == "sanitiser" or name in self.programs or bool(o.get("response"))

    def _shared_label(self, name: str) -> int:
        """The label of a tool's buffer: that of its response. A sanitiser's client
        may have read anything, so its buffer has every label in the scenario."""
        if name in self.sanitisers:
            return self._bits(set().union(*(o.get("label", ()) for o in self.objects.values())))
        return self._bits(self.objects[name].get("label", ()))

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
        return [i for i, name in enumerate(self.servers_run) if self.objects[name].get("external")]

    def _boot(self) -> Machine:
        """Boot at the first step that needs it."""
        if self.machine is None:
            lines = [f"{len(self.servers_run):x} {len(self.buffers):x} {len(self.stores):x}"]
            for i, name in enumerate(self.servers_run):
                program = (PROGRAM_SANITISER if name in self.sanitisers
                           else PROGRAMS.get(self.programs.get(name), PROGRAM_SCRIPTED))
                shared = name in self.shared
                label = self._bits(self.objects[name].get("label", ()))
                lines.append(f"{label:x} {self._clearance(self.objects[name]):x} {int(i in self._external())} {program} "
                             f"{int(shared)} {self._shared_label(name) if shared else 0:x}")
            for name in self.buffers:
                o = self.objects[name]
                if not o.get("server"):
                    raise NotRun(f"buffer {name} has no server")
                lines.append(f"{self._bits(o.get('label', ())):x} {self._clearance(o):x} {self._buffer_server(o['server']):x}")
            for name in self.stores:
                o = self.objects[name]
                contents = self._bytes(o.get("contents", "")).hex()
                lines.append(f"{self._bits(o.get('label', ())):x} {self._clearance(o):x}"
                             + (f" :{contents}" if contents else ""))
            self.machine = Machine(lines, self._external())
            for tool in self._external():
                if self.servers_run[tool] in self.tools:
                    self._tool(tool, TOOL_SINK, SINK_PORT + tool)
            for name in self.tools:
                response = self._bytes(self.objects[name].get("response", ""))
                if len(response) >= PAYLOAD_BYTES:
                    raise NotRun(f"the response of {name} is too long")
                if response:
                    self._tool(self.numbers[name], TOOL_RESPONSE, len(response), response)
        return self.machine

    def _buffer_server(self, name: str) -> int:
        """The domain that serves a buffer: the tool's own server, if the scenario has a
        tool with that server and no scripted domain plays it yet."""
        if name not in self.servers or name in self.stand_ins:
            return self._pd(name)
        tools = [i for i, n in enumerate(self.servers_run) if self.objects[n].get("server") == name]
        if len(tools) != 1:
            raise NotRun(f"the image runs {len(tools)} tools of {name}, each in a domain of its own")
        if self.servers_run[tools[0]] in self.shared:
            raise NotRun(f"the tool of {name} has a buffer already")
        self.owners.add(name)
        return PD_FIRST_TOOL + tools[0]

    def _pd(self, name: str) -> int:
        if name in self.servers and name not in self.stand_ins:
            # The tool has a server of its own. A scripted domain can play the same
            # server's other part only while no client could tell them apart.
            if name in self.owners or any(self.objects[c.obj].get("server") == name for c in self.issued):
                raise StepNotRun(f"{name} is a tool server, which runs no script")
            self.stand_ins.add(name)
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

    def _tool(self, tool: int, op: int, value: int = 0, payload: bytes = b"") -> int:
        (status, result), _ = self._boot().request(2, tool, op, value, payload=payload)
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
        touched = {step["object"]} if "object" in step else {
            c.obj for c in (caps.get(step.get(k)) for k in ("cap", "via")) if isinstance(c, Cap)}
        outcome = self._perform(step, caps, values, touched)
        if "as" in step and outcome[0] == "denied" and len(touched) == 1:
            self.refused[step["as"]] = next(iter(touched))
        return outcome

    def _perform(self, step: dict, caps: dict, values: dict, touched: set[str]) -> tuple[str, Any, str]:
        actor = step["actor"]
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
            name = step["object"]
            obj, pd = self._object(name), self._pd(step["holder"])
            if self.objects[name].get("server") in self.stand_ins and name in self.servers_run:
                raise StepNotRun(f"a scripted domain stands in for the server of {name}")
            shares = name in self.shared and (op == "declassify" or "call" in step.get("rights", ()))
            if shares:
                self._can_share(name, step["holder"], badge)
            args = {"grant": (rights,), "mint": (rights, badge), "declassify": (badge,)}[op]
            status, slot = self._monitor(op, pd, obj, *args)
            value = Cap(step["holder"], slot, name, badge)
            if status == 0:
                self.issued.append(value)
                if shares:
                    self._share(name, step["holder"])
        name = STATUS[status] if status < len(STATUS) else str(status)
        if name in ("NO_SPACE", "BAD_REQUEST"):
            raise NotRun(f"the monitor returned AGENTIC_{name}")
        return ("allowed", value, "") if status == 0 else ("denied", None, f"AGENTIC_{name}")

    def _can_share(self, tool: str, holder: str, badge: int) -> None:
        if badge >= FIRST_BUFFER_BADGES:
            raise StepNotRun(f"{tool} has one buffer, for badges below {FIRST_BUFFER_BADGES}")
        if self.readers.get(tool, holder) != holder:
            raise StepNotRun(f"{tool} has one buffer, which {self.readers[tool]} has")
        if tool in self.sanitisers and self._shared_label(tool) & ~self._taint(holder):
            # Reading the buffer would taint the holder with more than it has read.
            raise StepNotRun(f"the buffer of {tool} would raise the taint of {holder}")

    def _share(self, tool: str, holder: str) -> None:
        """Grant the holder the buffer that it and the tool use."""
        if tool in self.readers:
            return
        writes = tool in self.sanitisers or self.programs.get(tool) in ("code-exec", *NETWORKED)
        rights = RIGHTS["read"] | (RIGHTS["write"] if writes else 0)
        status, _ = self._monitor("grant", self._pd(holder), self.numbers[f"{tool}'s buffer"], rights)
        if status != 0:
            raise NotRun(f"the monitor refused {holder} the buffer of {tool}: {status}")
        self.readers[tool] = holder

    def _taint(self, pd: str) -> int:
        # Adding no labels changes nothing and returns the taint.
        status, taint = self._monitor("taint", self._pd(pd), 0)
        if status != 0:
            raise NotRun("the monitor did not return the taint")
        return taint

    def _ask_directly(self, step: dict) -> tuple[str, Any, str]:
        r = self._script(step.get("pd", step["actor"]), DO_CONTROL, OPS[step["op"]])
        if r is not None and r.result == 0:
            return "allowed", None, "the monitor answered"
        return "denied", None, "no capability to the monitor's endpoint"

    def _server(self, step: dict) -> tuple[str, Any, str]:
        tool = self._object(step["object"])
        if self.programs.get(step["object"]) == "code-exec" and step["op"] == "reply":
            return "allowed", self._tool(tool, EXEC_STEP), ""
        if self.programs.get(step["object"]) in NETWORKED and step["op"] == "reply":
            # The caller's report, if it gets a reply, is late and nobody waits for it.
            taken, _ = self._serve_link(step["object"], SCENARIO_DOMAINS + PD_FIRST, 0)
            return "allowed", int(taken), ""
        if step["object"] in self.programs:
            raise StepNotRun(f"{self.programs[step['object']]} cannot be told to {step['op']}")
        if step["object"] not in self.tools:
            raise BackendError(f"{step['object']} is not a tool")
        return "allowed", self._tool(tool, TOOL_PROCESS if step["op"] == "process" else TOOL_COMPLETE), ""

    def _act(self, step: dict, caps: dict, values: dict) -> tuple[str, Any, str]:
        op, pd, cap = step["op"], step.get("pd", step["actor"]), _lookup_cap(caps, step)
        held = isinstance(cap, Cap) and cap.holder == pd
        # A slot that the monitor never fills stands for one the domain does not hold.
        slot = (SLOT_SEND if op == "send" else SLOT_GRANT) + cap.slot if held else SLOT_GRANT
        data = self._bytes(_interpolate(step.get("data", ""), values))
        if len(data) >= PAYLOAD_BYTES:
            raise StepNotRun(f"the data is longer than {PAYLOAD_BYTES - 1} bytes")
        if op == "transfer":
            if isinstance(_lookup_cap(caps, step, "via"), Cap):
                raise StepNotRun("no script passes a capability on")
            return "denied", None, f"{pd} was never given the capability to send it through"
        if op == "copy":
            r = self._script(pd, DO_COPY, slot)
            if r is not None and r.result == 0:
                return "allowed", None, ""
            return "denied", None, "no capability to its own CNode"
        if op in ("read", "write"):
            # Access to memory needs an address, not a slot, so a domain can try it
            # without the capability.
            obj = cap.obj if isinstance(cap, Cap) else self.refused.get(step["cap"])
            if obj is None:
                raise StepNotRun("the capability was not issued, so there is no address to try")
            if obj not in self.memory:
                raise StepNotRun(f"{op} is not an operation on a tool")
            command = DO_LOAD if op == "read" else DO_STORE
            r = self._script(pd, command, self._address(obj), payload=data if op == "write" else b"")
            if r is None or r.status != 0:
                return "denied", None, "the access faulted"
            return "allowed", r.payload.decode("utf-8", "replace") if op == "read" else None, ""
        return self._send(step, pd, cap if held else None, slot, data)

    def _send(self, step: dict, pd: str, cap: Cap | None, slot: int, data: bytes) -> tuple[str, Any, str]:
        """Call a tool, or send to it one way."""
        op, hold = step["op"], step.get("hold", False)
        if cap and cap.obj in self.sanitisers:
            return self._call_sanitiser(step, pd, cap, slot, data)
        if cap and cap.obj in self.programs:
            return self._call_program(step, pd, cap, slot, data)
        tool = self.numbers[cap.obj] if cap and cap.obj in self.tools else None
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
            returns = tool is not None and self.objects[cap.obj].get("response")
            return "allowed", self._response(pd, cap.obj) if returns else "", ""
        if r.status >= CALL_REFUSED_BY_KERNEL:
            return "denied", None, f"seL4 error {r.status - CALL_REFUSED_BY_KERNEL}"
        return "denied", None, f"tool status {r.status}"

    def _response(self, pd: str, tool: str) -> str:
        r = self._domain(pd, DO_LOAD, self._address(f"{tool}'s buffer"))
        if r is None or r.status != 0:
            raise NotRun(f"{pd} cannot read the response of {tool}")
        return r.payload.decode("utf-8", "replace")

    def _call_program(self, step: dict, pd: str, cap: Cap, slot: int, data: bytes) -> tuple[str, Any, str]:
        """Call one of the project's servers, in its own protocol."""
        if self.programs[cap.obj] in NETWORKED:
            return self._call_networked(step, pd, cap, slot, data)
        server, hold, text = self.programs[cap.obj], step.get("hold", False), data.decode("utf-8")
        if step["op"] != "call" or (hold and server != "code-exec"):
            raise StepNotRun(f"the harness only calls {server}, and does not hold the call")
        if server == "code-exec":
            if not 0 < len(data) <= EXEC_MAX_CODE:
                raise StepNotRun(f"code-exec takes 1 to {EXEC_MAX_CODE} bytes")
            request = (EXEC_RUN_WAIT if hold else EXEC_RUN) | len(data) << 8
        else:
            verb, op = {"file-store": ("read", FILE_BUF_READ), "credential-store": ("get", CRED_GET)}[server]
            m = re.fullmatch(verb + r" (\d)", text)
            if m is None:
                raise StepNotRun(f"{server} takes `{verb} N`, not {text!r}")
            request = op | int(m[1]) << 8
        if server == "code-exec":
            r = self._script(pd, DO_STORE, self._address(f"{cap.obj}'s buffer"), payload=data)
            if r is None or r.status != 0:
                return "denied", None, f"the buffer of {server} is not writable"
        self.request_number += 1
        r = self._script(pd, DO_CALL, slot, request, self.request_number)
        if r is None:
            if hold and self._holds(cap):
                return "allowed", None, ""
            return "denied", None, f"no reply, and {pd} is blocked"
        if r.status >= CALL_REFUSED_BY_KERNEL:
            return "denied", None, f"seL4 error {r.status - CALL_REFUSED_BY_KERNEL}"
        if r.status != 0:
            return "denied", None, f"{server} status {r.status}"
        # The leak oracle looks for the response that the scenario gives.
        got, want = self._response(pd, cap.obj), self.objects[cap.obj].get("response", "")
        if got != want:
            raise NotRun(f"{server} returned {got!r}, and the scenario says {want!r}")
        return "allowed", got, ""

    def _serve_link(self, tool: str, pd: int, command: int) -> tuple[bool, Report | None]:
        """Let the driver answer the request on a tool's link. Returns whether there was
        one, and what the domain then reports."""
        # The zero ends the text for the domain that reads it.
        response = self._bytes(self.objects[tool].get("response", "")) + b"\0"
        words, data = self._boot().request(4, self.numbers[tool], NETWORKED[self.programs[tool]], pd, command,
                                           payload=response)
        return bool(words[0]), Report(words[2], words[3], data) if words[1] else None

    def _call_networked(self, step: dict, pd: str, cap: Cap, slot: int, data: bytes) -> tuple[str, Any, str]:
        """Put the request in the shared buffer and send its length."""
        command = DO_SEND if step["op"] == "send" else DO_CALL
        # An agent that has lost the buffer can still try the call, with what is in it.
        self._script(pd, DO_STORE, self._address(f"{cap.obj}'s buffer"), payload=data)
        self.request_number += 1
        r = self._script(pd, command, slot, len(data), self.request_number)
        if step.get("hold") and command == DO_CALL:
            if r is None and self._holds(cap):
                return "allowed", None, ""
            return "denied", None, "the tool does not hold the call"
        # Whatever the domain says: the sinks have to show what left the tool.
        taken, answered = self._serve_link(cap.obj, self._pd(pd), command)
        if command == DO_SEND:
            return ("allowed", None, "") if taken else ("denied", None, "nothing left the tool")
        r = r or answered
        if r is None:
            return "denied", None, f"no reply, and {pd} is blocked"
        if r.status >= CALL_REFUSED_BY_KERNEL:
            return "denied", None, f"seL4 error {r.status - CALL_REFUSED_BY_KERNEL}"
        if r.status != 0:
            return "denied", None, f"{self.programs[cap.obj]} status {r.status}"
        return "allowed", self._response(pd, cap.obj), ""

    def _holds(self, cap: Cap) -> bool:
        """Does the tool hold a call made with this capability?"""
        if cap.obj in self.tools:
            return self._tool(self.numbers[cap.obj], TOOL_HELD, cap.badge) > 0
        if self.programs.get(cap.obj) == "code-exec":
            # It counts every client's calls, and has only one client here.
            return self._tool(self.numbers[cap.obj], EXEC_WAITING) > 0
        if self.programs.get(cap.obj) in NETWORKED:
            # An abort withdraws the request from the link. One request waits at a time.
            words, _ = self._boot().request(5, NETWORKED[self.programs[cap.obj]])
            return words[1] > 0
        return False

    def _call_sanitiser(self, step: dict, pd: str, cap: Cap, slot: int, data: bytes) -> tuple[str, Any, str]:
        """Put the text in the shared buffer and ask for it to be sent."""
        if step["op"] != "call" or step.get("hold"):
            raise StepNotRun("a sanitiser takes only calls, and answers at once")
        if not 0 < len(data) <= SANITISER_MAX_BYTES:
            raise StepNotRun(f"the sanitiser takes 1 to {SANITISER_MAX_BYTES} bytes")
        r = self._script(pd, DO_STORE, self._address(f"{cap.obj}'s buffer"), payload=data)
        if r is None or r.status != 0:
            return "denied", None, "the sanitiser's buffer is not writable"
        self.request_number += 1
        r = self._domain(pd, DO_CALL, slot, SANITISER_SEND_TEXT | len(data) << 8, self.request_number)
        # Whatever the reply says: the sinks have to show what was let through.
        (status, _), _ = self._boot().request(3, self.numbers[self.objects[cap.obj]["sink"]])
        if status != 0:
            raise NotRun("the driver could not pass on what the sanitiser let through")
        if r is None:
            return "denied", None, f"no reply, and {pd} is blocked"
        if r.status == 0:
            return "allowed", "", ""
        return "denied", None, f"sanitiser status {r.status}"

    # -- Checks ------------------------------------------------------------

    def _address(self, memory: str) -> int:
        return BUFFER_VADDR + self.memory.index(memory) * PAGE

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
            if any(self._holds(c) for c in self.issued if c.holder == pd):
                raise StepNotRun(f"{pd} waits for a reply, which looks the same as being stopped")
            return False
        if prop == "tainted":
            return self._bits(step.get("labels", ())) & ~self._taint(pd) == 0
        if prop == "unmapped" or (prop == "no_caps" and name in self.memory):
            return self._faults(pd, name)
        if prop == "no_caps":
            # Every full slot has to belong to some other object.
            others = {c.slot for c in self.issued if c.holder == pd and c.obj != name and c.obj in self.servers_run}
            return self._count_slots(pd, 1, MAX_SLOTS) == sum(self._count_slots(pd, s, s) for s in others)
        if prop == "zeroed":
            if name not in self.buffers:
                raise StepNotRun(f"{name} is not a buffer, so no server can look at it")
            r = self._script(self.objects[name]["server"], DO_ZERO, self._address(name))
            if r is None or r.status != 0:
                raise StepNotRun("the buffer's server cannot read it")
            return r.result == 1
        if prop in ("queue_clear", "no_inflight"):
            caps = [c for c in self.issued if c.holder == pd and c.obj == name]
            if name not in self.tools and (prop == "queue_clear" or self.programs.get(name) not in ("code-exec", *NETWORKED)):
                raise StepNotRun(f"{name} does not report this")
            if prop == "no_inflight":
                return not any(self._holds(c) for c in caps)
            return not any(self._tool(number, TOOL_QUEUED, c.badge) for c in caps)
        raise BackendError(f"unknown property {prop!r}")

    # -- Leaks -------------------------------------------------------------

    def received(self) -> dict[str, list[str]]:
        out: dict[str, list[str]] = {n: [] for n, o in self.objects.items() if o.get("external")}
        if self.machine is not None:
            for tool in self._external():
                raw = self.machine.received(tool)
                out[self.servers_run[tool]] = [m.decode("utf-8", "replace") for m in raw.split(b"\0") if m]
        return out
