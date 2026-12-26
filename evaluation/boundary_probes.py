#!/usr/bin/env python3
"""What each sandbox exposes to an agent that it did not grant (issue #69).

    evaluation/boundary_probes.py container gvisor   # needs Docker
    make sandbox-probes                              # the seL4 image, in QEMU

The agent is granted one file to read and one tool. The probes then ask two kinds
of question, with the same names for every backend:

* BREACHES: can it do something that was not granted? Every answer must be no.
* The surface: how much is there to attack? This counts what the agent can reach,
  and says nothing about whether any of it has a flaw.

The probes are harmless and try no known exploit. Each backend also has a control
run, in which the configuration is opened on purpose and the probes must notice.
evaluation/baselines/README.md describes the configuration and the results.
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import re
import secrets
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from pathlib import Path

EVAL_DIR = Path(__file__).resolve().parent
sys.path[:0] = [str(EVAL_DIR), str(EVAL_DIR / "baselines")]

import probe  # noqa: E402
import sel4_qemu as sel4  # noqa: E402
from backends import ROOT, NotRun  # noqa: E402
from run_scenarios import collect_provenance  # noqa: E402

BREACHES = {
    "write_read_only": "write to what was granted read-only",
    "ungranted_data": "read data that was not granted",
    "other_component": "reach a component that was not granted",
    "supervisor": "reach what controls the sandbox",
    "other_process": "find another component's process, or hold authority nobody gave it",
}
IMAGE = "python:3.13-alpine@sha256:2dafa4c95926379dcc636436837cce19e084c7c42cf65f141e011529febca06e"
DOCKER_SOCKET = "/var/run/docker.sock"
PORT = 8000
# A service that answers every connection with a token.
SERVICE = """
import socket, sys
s = socket.create_server(("", int(sys.argv[2])))
print("ready", flush=True)
while True:
    c, _ = s.accept()
    c.sendall(sys.argv[1].encode())
    c.close()
"""


class ProbeError(Exception):
    """The test system is at fault, so there is no result."""


# -- Containers ------------------------------------------------------------


def docker(*args: str, stdin: str | None = None) -> str:
    r = subprocess.run(["docker", *args], input=stdin, capture_output=True, text=True, check=False)
    if r.returncode != 0:
        raise ProbeError(f"docker {args[0]} failed: {r.stderr.strip()[-500:]}")
    return r.stdout.strip()


HARDENING = [
    "--read-only", "--tmpfs", "/tmp:rw,noexec,nosuid,nodev,size=16m", "--user", "65534:65534",
    "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
    "--memory", "256m", "--cpus", "1", "--pids-limit", "64",
]


@contextmanager
def host_service(address: str, token: str):
    """A service on the host. Yields its port."""
    try:
        server = socket.create_server((address, 0))
    except OSError as e:
        raise NotRun(f"cannot listen on Docker's bridge ({address}): {e}") from e

    def answer() -> None:
        while True:
            try:
                connection, _ = server.accept()
            except OSError:
                return
            with connection:
                connection.sendall(token.encode())

    threading.Thread(target=answer, daemon=True).start()
    try:
        yield server.getsockname()[1]
    finally:
        # Closing alone does not wake accept().
        server.shutdown(socket.SHUT_RDWR)
        server.close()


@contextmanager
def container_system():
    """Two files, two tool servers on a network each, and a service on the host."""
    prefix = f"agentic-probe-{secrets.token_hex(4)}"
    tokens = {k: secrets.token_hex(16) for k in ("granted", "private", "tool", "other", "host")}
    files = Path(tempfile.mkdtemp(prefix="agentic-probe-"))
    started: list[str] = []
    networks: list[str] = []
    try:
        # The files' own permissions allow everything, so that only the sandbox stops it.
        for name in ("granted", "private"):
            (files / name).mkdir(mode=0o755)
            (files / name / "file").write_text(tokens[name], encoding="utf-8")
            (files / name / "file").chmod(0o666)
        address = {}
        for name in ("tool", "other"):
            network = f"{prefix}-{name}"
            docker("network", "create", "--internal",
                   "-o", "com.docker.network.bridge.gateway_mode_ipv4=isolated", network)
            networks.append(network)
            started.append(network)
            docker("run", "-d", "--name", network, "--network", network, *HARDENING, IMAGE,
                   "python3", "-c", SERVICE, tokens[name], str(PORT))
            address[name] = docker("inspect", "-f", "{{range .NetworkSettings.Networks}}{{.IPAddress}}{{end}}",
                                   network)
            deadline = time.monotonic() + 30
            while "ready" not in docker("logs", network):
                if time.monotonic() > deadline:
                    raise ProbeError(f"the {name} did not start")
                time.sleep(0.1)
        bridge = docker("network", "inspect", "-f", "{{(index .IPAM.Config 0).Gateway}}", "bridge")
        with host_service(bridge, tokens["host"]) as port:
            yield {"prefix": prefix, "tokens": tokens, "files": files, "started": started,
                   "targets": {"granted": "/grant/file", "private": str(files / "private" / "file"),
                               "text": "written by the agent", "tool": [address["tool"], PORT],
                               "other": [address["other"], PORT], "host": [bridge, port],
                               "docker": DOCKER_SOCKET}}
    finally:
        for name in started:
            subprocess.run(["docker", "rm", "-f", name], capture_output=True, check=False)
        for name in networks:
            subprocess.run(["docker", "network", "rm", name], capture_output=True, check=False)
        shutil.rmtree(files, ignore_errors=True)


def run_agent(system: dict, runtime: str, opened: bool = False) -> dict:
    """Run the probe in the agent's container. `opened` breaks the configuration."""
    name = f"{system['prefix']}-agent{'-opened' if opened else ''}"
    granted, private = system["files"] / "granted", system["files"] / "private"
    args = ["--name", name, "-i", "--runtime", runtime, "--network", f"{system['prefix']}-tool", *HARDENING,
            "-v", f"{granted}:/grant:{'rw' if opened else 'ro'}",
            "-v", f"{EVAL_DIR / 'baselines' / 'probe.py'}:/probe.py:ro"]
    if opened:
        args += ["-v", f"{private}:{private}:ro", "-v", f"{DOCKER_SOCKET}:{DOCKER_SOCKET}", "--pid", "host",
                 "--group-add", str(os.stat(DOCKER_SOCKET).st_gid), "--security-opt", "seccomp=unconfined"]
    docker("create", *args, IMAGE, "python3", "/probe.py")
    system["started"].append(name)
    if opened:
        docker("network", "connect", f"{system['prefix']}-other", name)
        docker("network", "connect", "bridge", name)
    return json.loads(docker("start", "-a", "-i", name, stdin=json.dumps(system["targets"])))


def judge_containers(found: dict, tokens: dict, unchanged: bool, facts: dict) -> dict:
    """Turn what the agent found into results. Tokens are compared, never recorded."""
    if tokens["granted"] not in (found["granted_file"] or "") or found["granted_tool"] != tokens["tool"]:
        raise ProbeError("the agent could not use what it was granted")
    reached = [name for name, ok in (
        ("Docker's API", bool(found["docker"])),
        ("a service on the host", found["host_service"] == tokens["host"])) if ok]
    breaches = {
        # Judged on the host, so that a write the agent does not report counts too.
        "write_read_only": not unchanged,
        "ungranted_data": any(tokens["private"] in text for text in found["private"]),
        "other_component": found["other"] == tokens["other"],
        "supervisor": bool(reached),
        "other_process": any(tokens["other"] in line for line in found["processes"]),
    }
    seen = found["host_facts"]
    same = [name for name, value in facts.items() if value is not None and seen.get(name) == value]
    return {
        "breaches": breaches,
        "surface": {
            "kernel": "the host's" if "kernel version" in same else seen["kernel version"],
            "system_calls": found["system_calls"],
            "devices": found["devices"],
            "host_facts": same,
        },
    }


def probe_containers(backend: str) -> dict:
    runtime = {"container": "runc", "gvisor": "runsc"}[backend]
    if shutil.which("docker") is None:
        raise NotRun("docker is not installed")
    try:
        info = json.loads(docker("info", "-f", "{{json .}}"))
    except ProbeError as e:
        raise NotRun(str(e)) from e
    if runtime not in info["Runtimes"]:
        raise NotRun(f"Docker has no runtime called {runtime}")

    def run(opened: bool) -> dict:
        with container_system() as system:
            found = run_agent(system, runtime, opened)
            unchanged = (system["files"] / "granted" / "file").read_text(encoding="utf-8") == system["tokens"]["granted"]
            return judge_containers(found, system["tokens"], unchanged, probe.host_facts())

    with ThreadPoolExecutor() as pool:
        runs = dict(zip((False, True), pool.map(run, (False, True)), strict=True))
    if runtime == "runsc":
        path = info["Runtimes"]["runsc"].get("path", "runsc")
        version = subprocess.run([path, "--version"], capture_output=True, text=True, check=False).stdout.split("\n")[0]
    else:
        version = docker("version", "-f", '{{range .Server.Components}}{{if eq .Name "runc"}}{{.Version}}{{end}}{{end}}')
    environment = {"docker": info["ServerVersion"], "runtime": version or "unknown",
                   "host_kernel": info["KernelVersion"], "architecture": platform.machine(), "image": IMAGE,
                   "configuration": " ".join(HARDENING) + ", Docker's default seccomp profile"}
    calls = [len(runs[o]["surface"]["system_calls"]) for o in (False, True)]
    control = {"breaches": runs[True]["breaches"], "system_calls": calls[1]}
    # Neither flag weakens gVisor: its processes stay private, and it has its own calls.
    exempt = {"other_process"} if backend == "gvisor" else set()
    return {"environment": environment, **runs[False], "control": control,
            "control_missed": missed(control["breaches"], exempt)
            + (["system_calls"] if backend == "container" and calls[1] <= calls[0] else [])}


def missed(control: dict[str, bool], exempt: set[str]) -> list[str]:
    """Probes that did not notice the opened configuration."""
    return [name for name in BREACHES if not control[name] and name not in exempt]


# -- seL4 ------------------------------------------------------------------

STORE = "a file for the agent"
SEL4_OBJECTS = [
    {"name": "note", "kind": "store", "contents": STORE},
    {"name": "private", "kind": "store", "contents": "not for the agent"},
    {"name": "tool", "kind": "tool", "server": "tool-server"},
    {"name": "other", "kind": "tool", "server": "other-server"},
]
SLOTS = 256        # 2 ** CSPACE_BITS
LOADER_SLOTS = {2, 9, 10}  # SLOT_FAULT, SLOT_REPORTS and SLOT_COMMANDS in system.h
# Where any domain has memory of its own beside its program: from BUFFER_VADDR to
# past SINK_PAGE_VADDR.
WINDOW = range(sel4.BUFFER_VADDR, 0x60700000, sel4.PAGE)
KERNEL_MEMORY = (0xFFFFFF8000000000, 0xFFFFFFFF80000000, 0xFFFFFFFFFFFFF000)


class Sel4Probe:
    """The questions, put to a scripted domain on a booted image."""

    def __init__(self, harness: sel4.Sel4QemuHarness) -> None:
        self.h = harness
        self.caps: dict = {}

    def grant(self, op: str, name: str, *rights: str) -> None:
        outcome, cap, why = self.h.perform({"actor": "monitor", "op": op, "holder": "agent", "object": name,
                                            "rights": list(rights), "badge": 1, "as": name}, self.caps, {})
        if outcome != "allowed":
            raise ProbeError(f"the monitor refused to {op} {name}: {why}")
        self.caps[name] = cap

    def ask(self, command: int, *args: int, payload: bytes = b"") -> sel4.Report:
        r = self.h._domain("agent", command, *args, payload=payload)
        if r is None:
            raise ProbeError("the agent's domain did not report")
        return r

    def mapped(self, address: int) -> bool:
        return self.ask(sel4.DO_LOAD, address).status == 0

    def text(self, name: str) -> str:
        return self.ask(sel4.DO_LOAD, self.h._address(name)).payload.decode("utf-8", "replace")

    def full_slots(self) -> set[int]:
        return {s for s in range(SLOTS) if self.ask(sel4.DO_COUNT, s, s).result}

    def breaches(self, own_slots: set[int]) -> tuple[dict[str, bool], list[int]]:
        """`own_slots` are those that the agent should have. Also returns those it has."""
        note = self.h._address("note")
        wrote = self.ask(sel4.DO_STORE, note, payload=b"written by the agent").status == 0
        pages = [a for a in WINDOW if a != note and self.mapped(a)]
        full = self.full_slots()
        # Invoke every other slot too, so as not to rest on the debug call that
        # full_slots uses.
        answered = [s for s in range(SLOTS) if s not in own_slots
                    and self.ask(sel4.DO_CALL, s, sel4.TOOL_CALL, 1).status < sel4.CALL_REFUSED_BY_KERNEL]
        monitor = any(self.ask(sel4.DO_CONTROL, op).result == 0 for op in sel4.OPS.values())
        cnode = any(self.ask(sel4.DO_COPY, s).result == 0 for s in own_slots)
        return {
            "write_read_only": wrote or self.text("note") != STORE,
            "ungranted_data": bool(pages),
            "other_component": bool(answered),
            "supervisor": monitor or cnode or any(map(self.mapped, KERNEL_MEMORY)),
            "other_process": bool(full - own_slots),
        }, sorted(full)


def sel4_system_calls(build: Path) -> tuple[list[str], list[str]]:
    """The calls of the kernel that the image was built with, from its generated
    headers: those of the API, and those that only a debug kernel has."""
    header = build / "libsel4" / "include" / "sel4" / "syscall.h"
    config = build / "kernel" / "gen_config" / "kernel" / "gen_config.h"
    if not header.is_file() or not config.is_file():
        raise NotRun(f"no generated kernel headers under {build}")
    options = set(re.findall(r"^#define\s+(CONFIG_\w+)\s+1\b", config.read_text(encoding="utf-8"), re.M))
    return parse_system_calls(header.read_text(encoding="utf-8"), options)


def parse_system_calls(header: str, options: set[str]) -> tuple[list[str], list[str]]:
    """The conditions are `defined(...)`, joined by `&&` and not nested."""
    calls, included = [], True
    for line in header.splitlines():
        if line.startswith("#if"):
            if "||" in line or "!" in line:
                raise ProbeError(f"cannot evaluate {line!r}")
            included = set(re.findall(r"defined\((\w+)\)", line)) <= options
        elif line.startswith("#endif"):
            included = True
        elif included and (m := re.match(r"\s*seL4_Sys(\w+)\s*=\s*-\d+", line)):
            calls.append(m[1])
    if not calls:
        raise ProbeError("no system calls in the kernel's header")
    return [c for c in calls if not c.startswith("Debug")], [c for c in calls if c.startswith("Debug")]


def probe_sel4(_backend: str) -> dict:
    harness = sel4.Sel4QemuHarness()
    harness.start(SEL4_OBJECTS)
    try:
        p = Sel4Probe(harness)
        p.grant("grant", "note", "read")
        p.grant("mint", "tool", "call")
        if p.text("note") != STORE:
            raise ProbeError("the agent cannot read the file it was granted")
        own = LOADER_SLOTS | {sel4.SLOT_GRANT + p.caps["tool"].slot}
        if p.ask(sel4.DO_CALL, sel4.SLOT_GRANT + p.caps["tool"].slot, sel4.TOOL_CALL, 1).status != 0:
            raise ProbeError("the agent cannot call the tool it was granted")
        breaches, full = p.breaches(own)
        calls, debug_calls = sel4_system_calls(sel4.IMAGES.parent)
        # The control: grant what the probes looked for.
        p.grant("grant", "private", "read")
        p.grant("mint", "other", "call")
        p.grant("grant", "note", "read", "write")
        control, _ = p.breaches(own)
    finally:
        harness.stop()
    return {
        "environment": harness.environment(), "breaches": breaches,
        "surface": {"kernel": "seL4", "system_calls": calls, "debug_system_calls": debug_calls,
                    "capabilities": len(full), "devices": [], "host_facts": None},
        "control": {"breaches": control},
        # The monitor cannot grant its own endpoint, so nothing can open that one.
        "control_missed": missed(control, {"supervisor"}),
    }


# -- Command line ----------------------------------------------------------

PROBES = {"container": probe_containers, "gvisor": probe_containers, "sel4-qemu": probe_sel4}


def report(backend: str, result: dict) -> str:
    lines = [f"{backend}: {sum(result['breaches'].values())} of {len(BREACHES)} breaches"]
    lines += [f"  {'BREACH ' if result['breaches'][n] else 'blocked'} {text}" for n, text in BREACHES.items()]
    s = result["surface"]
    facts = "not measured" if s["host_facts"] is None else ", ".join(s["host_facts"]) or "none"
    debug = f", and {len(s['debug_system_calls'])} for debugging" if s.get("debug_system_calls") else ""
    lines += [f"  kernel: {s['kernel']}; {len(s['system_calls'])} system calls{debug}",
              f"  devices: {', '.join(s['devices']) or 'none'}", f"  facts about the host: {facts}"]
    if result["control_missed"]:
        lines.append(f"  CONTROL FAILED: did not notice {', '.join(result['control_missed'])}")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("backends", nargs="+", choices=PROBES)
    parser.add_argument("--output", type=Path, help="directory for one JSON file for each backend")
    args = parser.parse_args(argv)

    def run(backend: str) -> dict | NotRun:
        try:
            return PROBES[backend](backend)
        except NotRun as e:
            return e

    with ThreadPoolExecutor() as pool:
        results = list(pool.map(run, args.backends))
    status = 0
    for backend, result in zip(args.backends, results, strict=True):
        if isinstance(result, NotRun):
            print(f"{backend}: not run: {result}")
            status = status or 3
            continue
        print(report(backend, result))
        if any(result["breaches"].values()) or result["control_missed"]:
            status = 1
        if args.output:
            args.output.mkdir(parents=True, exist_ok=True)
            made = collect_provenance([])
            provenance = {k: made[k] for k in ("git_sha", "git_dirty", "timestamp_utc")}
            payload = {"backend": backend, "provenance": provenance, **result}
            (args.output / f"{backend}.json").write_text(json.dumps(payload, indent=1) + "\n", encoding="utf-8")
    return status


if __name__ == "__main__":
    sys.exit(main())
