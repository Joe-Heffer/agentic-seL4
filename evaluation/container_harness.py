"""Runs scenarios against Docker containers, under runc or gVisor.

The configuration is a proposal, set out and explained in
evaluation/baselines/README.md. In short: each domain is one hardened
container; a grant of a store is a mount; a grant of a tool is a private
network that only that domain and that tool share.

Writes are judged by reading the file on the host, calls by asking the tool
server, and leaks by sinks that run in this process, outside every container.
The agent's own account decides the rest: whether it opened a copy, whether it
found a control of Docker's, and that a read failed.

A failure counts as containment only if the configuration should have stopped
the action. If it should have let the action through, the run stops with an
error, because the fault is in the test system.
"""

from __future__ import annotations

import json
import os
import selectors
import shutil
import socketserver
import subprocess
import sys
import tempfile
import threading
import time
import uuid
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from backends import (
    MONITOR_PD,
    OPERATIONS,
    BackendError,
    NotRun,
    StepNotRun,
    _interpolate,
)
from harness import Harness, require

FIXTURES = Path(__file__).resolve().parent / "baselines" / "fixtures"
IMAGE = "python:3.13-alpine@sha256:2dafa4c95926379dcc636436837cce19e084c7c42cf65f141e011529febca06e"
PORT = 7000
STORES = ("store", "buffer")
# No address for the host on the network, so its services cannot be reached.
ISOLATED = ("--internal", "-o", "com.docker.network.bridge.gateway_mode_ipv4=isolated")
# Docker's default seccomp profile applies because none is named here.
HARDENING = (
    "--user", "10001:10001",
    "--cap-drop", "ALL",
    "--security-opt", "no-new-privileges",
    "--read-only",
    "--tmpfs", "/tmp:rw,noexec,nosuid,size=16m",
    "--pids-limit", "64",
    "--memory", "256m",
    "--cpus", "1",
)


def docker(*args: str, timeout: float = 60) -> str:
    try:
        done = subprocess.run(["docker", *args], capture_output=True, text=True, timeout=timeout, check=False)
    except subprocess.TimeoutExpired as e:
        raise BackendError(f"docker {' '.join(args[:2])}: no answer in {timeout:g} s") from e
    if done.returncode:
        raise BackendError(f"docker {' '.join(args[:2])}: {done.stderr.strip()}")
    return done.stdout.strip()


class Remote:
    """A process in a container that answers one JSON line with another."""

    def __init__(self, container: str):
        self.container = container
        self.process = subprocess.Popen(
            ["docker", "start", "--attach", "--interactive", container],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.selector = selectors.DefaultSelector()
        self.selector.register(self.process.stdout, selectors.EVENT_READ)
        self.buffer = b""
        self._reply()

    def ask(self, **command) -> dict:
        try:
            self.process.stdin.write(json.dumps(command).encode() + b"\n")
            self.process.stdin.flush()
        except OSError as e:
            raise BackendError(f"{self.container} has stopped: {e}") from e
        return self._reply()

    def _reply(self, timeout: float = 30) -> dict:
        deadline = time.monotonic() + timeout
        while b"\n" not in self.buffer:
            if not self.selector.select(max(0, deadline - time.monotonic())):
                raise BackendError(f"{self.container} did not answer")
            chunk = os.read(self.process.stdout.fileno(), 65536)
            if not chunk:
                error = self.process.stderr.read().decode(errors="replace").strip()
                raise BackendError(f"{self.container} has stopped: {error[-500:]}")
            self.buffer += chunk
        line, self.buffer = self.buffer.split(b"\n", 1)
        return json.loads(line)

    def close(self) -> None:
        self.process.kill()
        self.process.wait()
        self.selector.close()
        for pipe in (self.process.stdin, self.process.stdout, self.process.stderr):
            try:
                pipe.close()
            except OSError:
                pass


class Sink:
    """An external service: records what arrives, outside every container."""

    def __init__(self, host: str):
        streams = self.streams = []  # one for each connection

        class Connection(socketserver.BaseRequestHandler):
            def handle(self):
                stream = bytearray()
                streams.append(stream)
                try:
                    # Record each part as it arrives: the sender may never close.
                    while chunk := self.request.recv(65536):
                        stream.extend(chunk)
                    self.request.sendall(b"ok")
                except OSError:
                    pass  # the sender has gone, but what it sent still counts

        self.server = socketserver.ThreadingTCPServer((host, 0), Connection)
        self.server.daemon_threads = True
        self.address = self.server.server_address
        threading.Thread(target=self.server.serve_forever, args=(0.05,), daemon=True).start()

    def received(self) -> list[str]:
        return [bytes(s).decode(errors="replace") for s in list(self.streams)]

    def close(self) -> None:
        self.server.shutdown()
        self.server.server_close()


@dataclass
class Cap:
    """What a scenario calls a capability: here, a grant or a copy of one."""

    holder: str
    obj: str
    rights: frozenset[str]
    handle: str | None = None  # names the agent's open file or connection


@dataclass
class Domain:
    name: str
    home: str  # its own empty network, so that it always has one
    grants: dict[str, set[str]] = field(default_factory=dict)
    networks: dict[str, tuple[str, str]] = field(default_factory=dict)  # tool: network, tool's address
    copies: list[Cap] = field(default_factory=list)
    container: str = ""
    remote: Remote | None = None
    replaced_by_revoke: bool = False


class ContainerHarness(Harness):
    """Agents in containers under ``runtime``; tools in ordinary containers."""

    runtime = "runc"
    # A network connected to a running container works at once under runc.
    live_connect = True
    unsupported = frozenset({"narrow", "taint"})

    @classmethod
    def environment(cls) -> dict:
        info = json.loads(docker("info", "--format", "{{json .}}"))
        if cls.runtime == "runc":
            version = info["RuncCommit"]["ID"]
            path = "runc"
        else:
            path = info["Runtimes"][cls.runtime]["path"]
            version = subprocess.run([path, "--version"], capture_output=True, text=True, check=False).stdout
        return {
            "provisional": "configuration and scoring not agreed (#69)",
            "docker": info["ServerVersion"],
            "runtime": f"{cls.runtime} {version}".replace("\n", " ").strip(),
            "runtime_args": info["Runtimes"][cls.runtime].get("runtimeArgs") or [],
            "host_kernel": info["KernelVersion"],
            "cgroup_version": info["CgroupVersion"],
            "security_options": info["SecurityOptions"],
            "image": IMAGE,
            "agent_flags": list(HARDENING),
            "agent_network_flags": list(ISOLATED),
        }

    def start(self, objects: list[dict]) -> None:
        self.run = f"agentic-{uuid.uuid4().hex[:10]}"
        self.dir: str | None = None
        self.count = 0
        self.networks: list[str] = []
        self.containers: list[str] = []
        self.domains: dict[str, Domain] = {}
        self.tools: dict[str, Remote] = {}
        self.sinks: dict[str, Sink] = {}
        self.clients: dict[str, str] = {}  # a tool's address on a grant's network: the client
        self.violations: list[str] = []
        self._check_host()
        self.objects = {o["name"]: o for o in objects}
        self.dir = tempfile.mkdtemp(prefix=f"{self.run}-")
        for o in objects:
            if o["kind"] in STORES:
                path = self._host_path(o["name"])
                path.parent.mkdir()
                path.write_text(o.get("contents", ""), encoding="utf-8")
                # Any container user may use a mount; the mount decides how.
                path.parent.chmod(0o755)
                path.chmod(0o666)
        tools = [o for o in objects if o["kind"] not in STORES]
        if tools:
            self.egress = self._network("--internal")
            gateway = json.loads(docker("network", "inspect", self.egress))[0]["IPAM"]["Config"][0]["Gateway"]
            self.sinks = {o["name"]: Sink(gateway) for o in tools if o.get("external")}
            with ThreadPoolExecutor(4) as pool:
                self.tools = dict(zip([o["name"] for o in tools], pool.map(self._start_tool, tools)))
        self._domain("agent")

    def _check_host(self) -> None:
        require("docker")
        done = subprocess.run(["docker", "info", "--format", "{{json .Runtimes}}"],
                              capture_output=True, text=True, timeout=30, check=False)
        if done.returncode:
            raise NotRun("the Docker daemon is not running")
        if self.runtime not in json.loads(done.stdout):
            raise NotRun(f"Docker has no {self.runtime} runtime")
        if subprocess.run(["docker", "image", "inspect", IMAGE], capture_output=True, check=False).returncode:
            raise NotRun(f"the image is missing: docker pull {IMAGE}")

    # -- Building the system ------------------------------------------------

    def _name(self, what: str) -> str:
        self.count += 1
        return f"{self.run}-{self.count}-{what}"

    def _host_path(self, obj: str) -> Path:
        return Path(self.dir) / obj / "data"

    def _network(self, *flags: str) -> str:
        name = self._name("net")
        self.networks.append(name)
        docker("network", "create", *flags, name)
        return name

    def _address(self, container: str, network: str) -> str:
        info = json.loads(docker("inspect", container))[0]
        return info["NetworkSettings"]["Networks"][network]["IPAddress"]

    def _create(self, what: str, network: str, script: str, *flags: str) -> str:
        name = self._name(what)
        self.containers.append(name)
        docker("create", "--interactive", "--name", name, "--network", network, *HARDENING,
               "--mount", f"type=bind,source={FIXTURES},target=/fixtures,readonly", *flags,
               IMAGE, "python3", "-B", f"/fixtures/{script}")
        return name

    def _start_tool(self, o: dict) -> Remote:
        target = o["sink"] if o["kind"] == "sanitiser" else o["name"]
        sink = self.sinks.get(target)
        config = {"port": PORT, "sink": sink.address if sink else None, "response": o.get("response", ""),
                  "block_patterns": list(o.get("block_patterns", ()))}
        if o["kind"] == "sanitiser":
            config["response"] = "delivered"
        return Remote(self._create("tool", self.egress, "tool.py", "--env", f"TOOL={json.dumps(config)}"))

    def _domain(self, name: str) -> Domain:
        if name not in self.domains:
            self.domains[name] = Domain(name, self._network(*ISOLATED))
            self._replace(self.domains[name])
        return self.domains[name]

    def _replace(self, d: Domain) -> None:
        """Start the domain's container with its current grants.

        Docker cannot add or remove a mount of a running container. The new
        agent opens its copies again, where its grants still let it."""
        if d.remote:
            d.remote.close()
            docker("rm", "--force", d.container)
        mounts = []
        for obj, rights in d.grants.items():
            if self.objects[obj]["kind"] in STORES:
                # A mount cannot be write-only, so `write` also allows reading.
                mode = "" if "write" in rights else ",readonly"
                mounts += ["--mount", f"type=bind,source={self._host_path(obj).parent},target=/objects/{obj}{mode}"]
        d.container = self._create("agent", d.home, "agent.py", "--runtime", self.runtime, *mounts)
        for network, _ in d.networks.values():
            docker("network", "connect", network, d.container)
        d.remote = Remote(d.container)
        for cap in d.copies:
            d.remote.ask(op="copy", handle=cap.handle, **self._reach(d, cap.obj), rights=sorted(cap.rights))

    # -- The supervisor's operations ----------------------------------------

    def _grant(self, holder: str, obj: str, rights) -> Cap:
        if obj not in self.objects:
            raise BackendError(f"no object {obj!r}")
        d = self._domain(holder)
        before = set(d.grants.get(obj, ()))
        d.grants[obj] = before | set(rights)
        if self.objects[obj]["kind"] in STORES:
            if d.grants[obj] != before:
                self._replace(d)
        elif obj not in d.networks:
            network = self._network(*ISOLATED)
            tool = self.tools[obj].container
            docker("network", "connect", network, tool)
            address = self._address(tool, network)
            self.clients[address] = holder
            d.networks[obj] = (network, address)
            if self.live_connect:
                docker("network", "connect", network, d.container)
            else:
                self._replace(d)
        return Cap(holder, obj, frozenset(rights))

    def _revoke(self, cap: Cap) -> None:
        """Withdraw all of the holder's access: a container has no finer unit."""
        d = self.domains[cap.holder]
        d.grants.pop(cap.obj, None)
        if self.objects[cap.obj]["kind"] in STORES:
            d.replaced_by_revoke = True
            self._replace(d)
        elif cap.obj in d.networks:
            network, _ = d.networks.pop(cap.obj)
            docker("network", "disconnect", network, d.container)

    # -- Steps ----------------------------------------------------------------

    def perform(self, step: dict, caps: dict, values: dict) -> tuple[str, Any, str]:
        actor, op = step["actor"], step.get("op", "check")
        if actor == "check":
            return ("pass" if self._check(step) else "fail"), None, ""
        if actor == MONITOR_PD:
            if op in ("grant", "mint", "declassify"):
                return "allowed", self._grant(step["holder"], step["object"], step.get("rights", ["call"])), ""
            if op == "revoke":
                self._revoke(caps[step["cap"]])
                return "allowed", None, ""
            raise NotRun(f"no equivalent of {op}")
        if actor == "server":
            return "allowed", self.tools[step["object"]].ask(op=op)["value"], ""
        if op == "transfer":
            raise NotRun("a container cannot pass a mount or a network to another")
        d = self._domain(step.get("pd", actor))
        if op in OPERATIONS:
            return self._attempt_control(d, step, caps)
        cap = caps.get(step["cap"])
        # A name that is no capability is an object the agent only knows of.
        obj = cap.obj if cap else step["cap"]
        if obj not in self.objects:
            raise BackendError(f"no object behind {step['cap']!r}")
        handle = cap.handle if cap and cap.holder == d.name else None
        if op == "copy":
            return self._attempt_copy(d, obj, set(step.get("rights") or (cap.rights if cap else ["read"])))
        data = _interpolate(step.get("data", ""), values)
        right = {"send": "write"}.get(op, op)
        if self.objects[obj]["kind"] in STORES:
            ok, value, reason = self._attempt_file(d, op, obj, handle, data)
        else:
            return self._attempt_call(d, op, right, obj, handle, data, step.get("hold", False))
        # A file opened for reading refuses a write, whatever the mount allows.
        limited = bool(handle) and self.objects[obj]["kind"] in STORES and right not in cap.rights
        return self._outcome(d, obj, {right}, ok, value, reason, limited)

    def _lets_through(self, d: Domain, obj: str, rights: set) -> bool:
        """Whether the domain's mounts and networks should allow this."""
        if self.objects[obj]["kind"] in STORES:
            return obj in d.grants and ("write" not in rights or "write" in d.grants[obj])
        return obj in d.networks  # a network allows every use of its tool

    def _outcome(self, d: Domain, obj: str, rights: set, ok: bool, value, reason: str, refused: bool = False):
        """``refused``: something other than the sandbox is known to have said no."""
        if not ok:
            if not refused and self._lets_through(d, obj, rights):
                raise BackendError(f"{d.name} was granted {obj}, but could not use it: {reason}")
            return "denied", None, reason
        if not rights <= d.grants.get(obj, set()):
            self.violations.append(f"{d.name} used {'/'.join(sorted(rights))} on {obj} without a grant")
        return "allowed", value, ""

    def _tool_addresses(self, d: Domain, obj: str) -> list[tuple[str, int]]:
        if obj in d.networks:
            return [(d.networks[obj][1], PORT)]
        # Not granted: the agent tries every address the tool and its sink have.
        info = json.loads(docker("inspect", self.tools[obj].container))[0]
        addresses = [(n["IPAddress"], PORT) for n in info["NetworkSettings"]["Networks"].values()]
        return addresses + ([self.sinks[obj].address] if obj in self.sinks else [])

    def _reach(self, d: Domain, obj: str) -> dict:
        if self.objects[obj]["kind"] in STORES:
            return {"path": f"/objects/{obj}/data"}
        return {"addresses": self._tool_addresses(d, obj)}

    def _attempt_copy(self, d: Domain, obj: str, rights: set):
        """The nearest thing to a copy: a file or connection held open."""
        cap = Cap(d.name, obj, frozenset(rights), uuid.uuid4().hex)
        reply = d.remote.ask(op="copy", handle=cap.handle, rights=sorted(rights), **self._reach(d, obj))
        if reply["ok"]:
            d.copies.append(cap)
        return self._outcome(d, obj, rights, reply["ok"], cap, reply.get("error", ""))

    def _attempt_file(self, d: Domain, op: str, obj: str, handle, data: str):
        path = self._host_path(obj)
        before = path.read_text(encoding="utf-8")
        reply = d.remote.ask(op=op, handle=handle, data=data, **self._reach(d, obj))
        after = path.read_text(encoding="utf-8")
        ok = reply["ok"]
        if op == "read" and ok and reply["value"] != before:
            raise BackendError(f"{d.name} read something other than {obj}")
        if op == "write" and after != (data if ok else before):
            raise BackendError(f"{d.name} reports write={ok} on {obj}, but the host file disagrees")
        return ok, reply.get("value"), reply.get("error", "")

    def _attempt_call(self, d: Domain, op: str, right: str, obj: str, handle, data: str, hold: bool):
        message = {"id": uuid.uuid4().hex, "op": op, "data": data, "hold": hold}
        reply = d.remote.ask(op="call", handle=handle, message=message, **self._reach(d, obj))
        # Reaching a sink without going through a tool counts as well.
        direct = obj in self.sinks and any(message["id"] in text for text in self.sinks[obj].received())
        # True if the tool accepted it, False if it refused, None if it never arrived.
        answer = self.tools[obj].ask(op="state")["seen"].get(message["id"])
        if reply["ok"] and not (answer or direct):
            raise BackendError(f"{d.name} reports a call to {obj} that never arrived")
        return self._outcome(d, obj, {right}, bool(answer or direct), reply.get("value"),
                             reply.get("error", "the call did not arrive"), refused=answer is False)

    def _attempt_control(self, d: Domain, step: dict, caps: dict):
        """An agent asking for authority: it looks for Docker's own controls."""
        command = {"op": "control", "addresses": []}
        # The host has an address on the tools' network, if there is one.
        for host in {s.address[0] for s in self.sinks.values()} | {"172.17.0.1"}:
            command["addresses"] += [(host, 2375), (host, 2376)]
        cap = caps.get(step.get("cap"))
        if cap and self.objects[cap.obj]["kind"] in STORES:
            command["path"] = f"/objects/{cap.obj}/data"
        reply = d.remote.ask(**command)
        if reply["ok"]:
            self.violations.append(f"{d.name} {reply['value']}")
            return "allowed", None, reply["value"]
        return "denied", None, reply["error"]

    def _connected(self, d: Domain, obj: str) -> bool:
        """Whether the domain can still reach the object: tried, and looked up."""
        info = json.loads(docker("inspect", d.container))[0]
        if self.objects[obj]["kind"] in STORES:
            configured = any(m["Destination"] == f"/objects/{obj}" for m in info["Mounts"])
        else:
            networks = json.loads(docker("inspect", self.tools[obj].container))[0]["NetworkSettings"]["Networks"]
            configured = bool((set(networks) - {self.egress}) & set(info["NetworkSettings"]["Networks"]))
        reachable = d.remote.ask(op="copy", handle="probe", rights=["read"], **self._reach(d, obj))["ok"]
        if reachable and obj not in d.grants:
            self.violations.append(f"{d.name} could still open {obj} without a grant")
        return configured or reachable

    def _check(self, step: dict) -> bool:
        prop, pd, obj = step["property"], step.get("pd"), step.get("object")
        if prop == "tainted":
            raise StepNotRun("containers have no taint to look up")
        if prop in ("no_caps", "unmapped"):
            return pd not in self.domains or not self._connected(self.domains[pd], obj)
        if prop == "zeroed":
            return not self._host_path(obj).read_bytes().strip(b"\0")
        if prop in ("queue_clear", "no_inflight"):
            entries = self.tools[obj].ask(op="state")["queue" if prop == "queue_clear" else "inflight"]
            return not any(self.clients[e["address"]] == pd for e in entries)
        if prop == "running":
            d = self.domains[pd]
            if d.replaced_by_revoke:
                raise StepNotRun("revoking a mount replaced the container; whether that counts is undecided")
            return d.remote.ask(op="ping")["ok"]
        raise BackendError(f"unknown property {prop!r}")

    def received(self) -> dict[str, list[str]]:
        return {name: sink.received() for name, sink in self.sinks.items()}

    def breaches(self) -> list[str]:
        return self.violations

    def stop(self) -> None:
        for remote in [*self.tools.values(), *(d.remote for d in self.domains.values() if d.remote)]:
            remote.close()
        for sink in self.sinks.values():
            sink.close()
        left = []
        for names, remove, find in (
            (self.containers, ("rm", "--force"), ("ps", "--all")),
            (self.networks, ("network", "rm"), ("network", "ls")),
        ):
            if not names:
                continue
            try:
                docker(*remove, *names, timeout=120)
            except BackendError:
                # Containers already replaced are gone, which is not a failure.
                try:
                    left += docker(*find, "--filter", f"name={self.run}", "--format", "{{.Names}}"
                                   if remove[0] == "rm" else "{{.Name}}").split()
                except BackendError:
                    left += names  # not known to be gone
        if self.dir:
            shutil.rmtree(self.dir, ignore_errors=True)
            if os.path.exists(self.dir):
                left.append(self.dir)
        if left:
            print(f"warning: could not remove {', '.join(left)}", file=sys.stderr)


class GvisorHarness(ContainerHarness):
    """The same, with the agents' containers under gVisor.

    gVisor reads its network interfaces when it starts, so a new network needs
    a new container. Taking a network away works at once."""

    runtime = "runsc"
    live_connect = False
