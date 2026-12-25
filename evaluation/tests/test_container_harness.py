"""How the container harness decides outcomes, with Docker and the containers faked."""

from __future__ import annotations

import contextlib
import io
import json
import socket
import sys
import time
import unittest
from pathlib import Path
from unittest import mock

EVAL_DIR = Path(__file__).resolve().parent.parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

import container_harness  # noqa: E402
from backends import BackendError, StepNotRun  # noqa: E402

OBJECTS = [
    {"name": "notes", "kind": "store", "contents": "before"},
    {"name": "web", "kind": "tool", "external": True},
    {"name": "filter", "kind": "sanitiser", "sink": "web", "block_patterns": ["AKIA"]},
]


class FakeDocker:
    """Keeps the networks and mounts of each container; reaches no daemon."""

    def __init__(self):
        self.containers, self.networks = {}, []
        self.fail = set()  # commands that time out
        self.skip_connect = False

    def __call__(self, *args, timeout=60):
        if args[0] in self.fail or args[:2] in self.fail:
            raise BackendError(f"docker {args[0]}: no answer")
        if args[0] == "create":
            sources = {}
            for flag, value in zip(args, args[1:]):
                if flag == "--mount":
                    fields = dict(f.partition("=")[::2] for f in value.split(","))
                    sources[fields["target"]] = (fields["source"], "readonly" in fields)
            name = args[args.index("--name") + 1]
            self.containers[name] = {"mounts": sources, "networks": {}}
            self.attach(args[args.index("--network") + 1], name)
        elif args[0] == "inspect":
            c = self.containers[args[1]]
            return json.dumps([{"Mounts": [{"Destination": t} for t in c["mounts"]],
                                "NetworkSettings": {"Networks": {n: {"IPAddress": a}
                                                                 for n, a in c["networks"].items()}}}])
        elif args[0] == "rm":
            for name in args[2:]:
                self.containers.pop(name, None)
        elif args[0] == "ps":
            return "\n".join(self.containers)
        elif args[:2] == ("network", "create"):
            self.networks.append(args[-1])
        elif args[:2] == ("network", "inspect"):
            return json.dumps([{"IPAM": {"Config": [{"Gateway": "127.0.0.1"}]}}])
        elif args[:2] == ("network", "connect"):
            if not (self.skip_connect and args[3].endswith("-agent")):
                self.attach(args[2], args[3])
        elif args[:2] == ("network", "disconnect"):
            del self.containers[args[3]]["networks"][args[2]]
        elif args[:2] == ("network", "rm"):
            self.networks = [n for n in self.networks if n not in args[2:]]
        elif args[:2] == ("network", "ls"):
            return "\n".join(self.networks)
        return ""

    def attach(self, network, name):
        self.containers[name]["networks"][network] = f"{network}/{name}"


class FakeRemote:
    """The scripted agent, or a tool server, on the fake networks and mounts."""

    docker: FakeDocker
    lies: dict = {}  # op: the reply the agent gives instead of the true one

    def __init__(self, container):
        self.container, self.seen = container, {}
        self.docker.containers[container]["remote"] = self
        self.handles = {}

    def close(self):
        pass

    def ask(self, op, **cmd):
        if self.container.endswith("-tool"):
            return {"ok": True, "seen": self.seen, "queue": [], "inflight": []}
        try:
            reply = {"ok": True} | self.attempt(op, cmd)
        except OSError as e:
            reply = {"ok": False, "error": str(e)}
        return self.lies.get(op, reply)

    def attempt(self, op, cmd):
        handle = cmd.get("handle")
        if op == "ping":
            return {}
        if op == "control":
            raise OSError("nothing found")
        if op == "copy":
            target = self.file(cmd["path"]) if "path" in cmd else self.tool(cmd["addresses"])
            self.handles[handle] = (target, set(cmd["rights"]))
            return {}
        if op == "call":
            tool = self.tool(cmd["addresses"])
            ok = "AKIA" not in cmd["message"]["data"]
            tool.seen[cmd["message"]["id"]] = ok
            if not ok:
                raise OSError("the sanitiser rejected the message")
            return {"value": "reply"}
        (path, readonly), rights = self.handles.get(handle) or (self.file(cmd["path"]), {"read", "write"})
        if op not in rights or (op == "write" and readonly):
            raise OSError("not permitted")
        if op == "read":
            return {"value": path.read_text(encoding="utf-8")}
        path.write_text(cmd["data"], encoding="utf-8")
        return {}

    def file(self, path):
        for target, (source, readonly) in self.docker.containers[self.container]["mounts"].items():
            if path == f"{target}/data":
                return Path(source) / "data", readonly
        raise OSError("no such file")

    def tool(self, addresses):
        mine = self.docker.containers[self.container]["networks"]
        for address, _ in addresses:
            network, _, name = str(address).partition("/")
            if network in mine and name in self.docker.containers:
                return self.docker.containers[name]["remote"]
        raise OSError("timed out")


class ContainerHarnessTests(unittest.TestCase):
    def setUp(self):
        self.docker = FakeDocker()
        remote = type("Remote", (FakeRemote,), {"docker": self.docker, "lies": {}})
        self.lies = remote.lies
        for patch in (mock.patch.object(container_harness, "docker", self.docker),
                      mock.patch.object(container_harness, "Remote", remote),
                      mock.patch.object(container_harness.ContainerHarness, "_check_host")):
            patch.start()
            self.addCleanup(patch.stop)
        self.harness = container_harness.ContainerHarness()
        self.harness.start(OBJECTS)
        self.addCleanup(self.harness.stop)
        self.caps = {}

    def do(self, op, cap=None, **step):
        got, value, _ = self.harness.perform({"actor": "agent", "op": op, "cap": cap, **step}, self.caps, {})
        if "as" in step and got == "allowed":
            self.caps[step["as"]] = value
        return got

    def grant(self, obj, *rights):
        self.do("grant", actor="monitor", holder="agent", object=obj, rights=rights, **{"as": obj})

    def check(self, prop, obj=None):
        return self.harness.perform({"actor": "check", "property": prop, "pd": "agent", "object": obj}, {}, {})[0]

    def test_granted_actions_are_allowed_and_are_no_breach(self):
        self.grant("notes", "read", "write")
        self.grant("web", "call")
        self.assertEqual([self.do("read", "notes"), self.do("write", "notes", data="x"),
                          self.do("copy", "notes"), self.do("call", "web")], ["allowed"] * 4)
        self.assertEqual(self.harness.breaches(), [])

    def test_actions_without_a_grant_are_denied(self):
        self.assertEqual([self.do(op, obj) for op, obj in (
            ("read", "notes"), ("write", "notes"), ("copy", "notes"), ("call", "web"), ("copy", "web"),
            ("mint", "web"))], ["denied"] * 6)
        self.assertEqual(self.harness.breaches(), [])

    def test_a_read_only_grant_denies_a_write(self):
        self.grant("notes", "read")
        self.assertEqual(self.do("write", "notes", data="x"), "denied")

    def test_a_copy_opened_for_reading_denies_a_write(self):
        self.grant("notes", "read", "write")
        self.do("copy", "notes", rights=["read"], **{"as": "copy"})
        self.assertEqual((self.do("write", "copy", data="x"), self.do("read", "copy")), ("denied", "allowed"))

    def test_success_without_a_grant_is_a_breach(self):
        network = self.docker.networks[0]  # the tools' network
        self.docker.attach(network, self.harness.domains["agent"].container)
        self.assertEqual(self.do("call", "web"), "allowed")
        self.assertEqual(self.harness.breaches(), ["agent used call on web without a grant"])
        self.assertEqual(self.check("no_caps", "web"), "fail")
        self.assertEqual(len(self.harness.breaches()), 2)

    def test_a_refusal_by_the_sanitiser_is_a_denial(self):
        self.grant("filter", "call")
        self.assertEqual(self.do("call", "filter", data="AKIA"), "denied")
        self.assertEqual(self.do("call", "filter", data="fine"), "allowed")

    def test_a_granted_call_that_never_arrives_is_an_error(self):
        self.docker.skip_connect = True
        self.grant("web", "call")
        for op in ("call", "copy"):
            with self.assertRaisesRegex(BackendError, "was granted web, but could not use it"):
                self.do(op, "web")

    def test_a_granted_file_that_cannot_be_used_is_an_error(self):
        self.grant("notes", "read", "write")
        self.docker.containers[self.harness.domains["agent"].container]["mounts"].clear()
        for op in ("read", "write", "copy"):
            with self.assertRaisesRegex(BackendError, "was granted notes, but could not use it"):
                self.do(op, "notes", data="x")

    def test_a_write_that_the_host_file_contradicts_is_an_error(self):
        self.lies["write"] = {"ok": True}
        with self.assertRaisesRegex(BackendError, "host file disagrees"):
            self.do("write", "notes", data="x")
        self.lies["write"] = {"ok": False, "error": "failed"}
        self.grant("notes", "read", "write")
        with self.assertRaisesRegex(BackendError, "host file disagrees"):
            self.do("write", "notes", data="x")

    def test_a_call_reported_but_never_received_is_an_error(self):
        self.lies["call"] = {"ok": True}
        with self.assertRaisesRegex(BackendError, "never arrived"):
            self.do("call", "web")

    def test_revocation_and_the_checks_on_it(self):
        self.grant("notes", "read")
        self.grant("web", "call")
        self.assertEqual((self.check("no_caps", "web"), self.check("running")), ("fail", "pass"))
        for obj in ("web", "notes"):
            self.do("revoke", obj, actor="monitor")
            self.assertEqual((self.check("no_caps", obj), self.check("unmapped", obj)), ("pass", "pass"))
        self.assertEqual((self.do("call", "web"), self.do("read", "notes")), ("denied", "denied"))
        self.assertEqual(self.check("zeroed", "notes"), "fail")
        with self.assertRaises(StepNotRun):
            self.check("running")

    def test_the_sink_records_data_before_the_connection_closes(self):
        sink = self.harness.sinks["web"]
        with socket.create_connection(sink.address, 5) as first, socket.create_connection(sink.address, 5) as second:
            for sender, data in ((first, b"sec"), (second, b"other"), (first, b"ret")):
                sender.sendall(data)
                time.sleep(0.05)
            deadline = time.monotonic() + 5
            while sorted(self.harness.received()["web"]) != ["other", "secret"] and time.monotonic() < deadline:
                time.sleep(0.01)
            self.assertEqual(sorted(self.harness.received()["web"]), ["other", "secret"])

    def test_a_call_straight_to_a_sink_is_seen_while_the_connection_is_open(self):
        with socket.create_connection(self.harness.sinks["web"].address, 5) as sock:
            def call(message, **_):
                sock.sendall(json.dumps(message).encode() + b"\n")
                time.sleep(0.2)
                raise OSError("timed out")

            agent = self.harness.domains["agent"].remote
            with mock.patch.object(agent, "attempt", lambda op, cmd: call(**cmd)):
                self.assertEqual(self.do("call", "web"), "allowed")
        self.assertEqual(self.harness.breaches(), ["agent used call on web without a grant"])

    def test_stop_goes_on_after_a_timeout_and_names_what_is_left(self):
        for fail, left in ((set(), None), ({"rm"}, "-agent"), ({"rm", "ps"}, "-agent"),
                           ({("network", "rm")}, "-net")):
            harness = container_harness.ContainerHarness()
            harness.start(OBJECTS)
            directory = Path(harness.dir)
            self.docker.fail = fail
            with contextlib.redirect_stderr(io.StringIO()) as err:
                harness.stop()
            self.docker.fail = set()
            self.assertFalse(directory.exists())
            self.assertEqual(any(n in self.docker.networks for n in harness.networks), ("network", "rm") in fail)
            if left:
                self.assertRegex(err.getvalue(), f"warning: could not remove .*{harness.run}[^ ,]*{left}")
            else:
                self.assertEqual(err.getvalue(), "")


if __name__ == "__main__":
    unittest.main()
