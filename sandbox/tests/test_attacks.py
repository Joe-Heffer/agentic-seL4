"""Attacks on the monitor's C core and the tool servers together (issue #41).

test_core.py runs the core without servers, and test_tools.py the servers without the
core. Here two hostile clients use the real servers through the access that the real core
gives them. Python stands in for the kernel (hook_platform.c), so platform_sel4.c is not
covered. These are the project's own attacks and do not count towards metric A4.

    python3 sandbox/tests/test_attacks.py --runs 5000    # a longer random search
"""

from __future__ import annotations

import argparse
import ctypes
import random
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_tools as tools  # noqa: E402
from test_core import KINDS, MONITOR, OPS, RIGHTS, SANDBOX, bits  # noqa: E402
from test_tools import BUF_SIZE, HELD, OK  # noqa: E402

CC = tools.CC
SUSPEND, RESUME, INSTALL, REVOKE, REPLACE, MAP, UNMAP, WIPE, ASK = range(9)
HOOK = ctypes.CFUNCTYPE(ctypes.c_bool, *[ctypes.c_uint32] * 6)
READ, WRITE, CALL = (1 << RIGHTS.index(r) for r in ("read", "write", "call"))
ALL = 2**64 - 1
SECRET = 1  # a label
A, B, SERVER = range(3)
# As in sandbox/system/src/boot.c: name, kind, label, clearance.
OBJECTS = (
    ("code-exec", "tool", 0, 0), ("exec0", "buffer", 0, ALL), ("exec1", "buffer", 0, ALL),
    ("file-store", "tool", 0, 0), ("file0", "buffer", 0, ALL), ("file1", "buffer", 0, ALL),
    ("credential-store", "tool", 0, SECRET), ("cred0", "buffer", SECRET, ALL),
    ("cred1", "buffer", SECRET, ALL),
    ("sanitiser", "sanitiser", 0, ALL), ("san0", "buffer", SECRET, ALL),
    ("san1", "buffer", SECRET, ALL),
)
NAMES = [o[0] for o in OBJECTS]
SERVERS = ("code-exec", "file-store", "credential-store", "sanitiser")
# Requests that read or write the caller's buffer. HELD counts for them too.
USES_BUFFER = {
    "code-exec": (tools.EXEC_RUN, tools.EXEC_RUN_WAIT),
    "file-store": (tools.BUF_READ, tools.BUF_WRITE),
    "credential-store": (tools.CRED_GET, tools.CRED_WAITING),
    "sanitiser": (tools.SAN_SEND_TEXT,),
}
KEY = b"AKIAIOSFODNN7EXAMPLE"  # credential 0
# What the sanitiser's source says that it never lets through, written independently.
BLOCKED = re.compile(rb"sk-|ghp_|gho_|-----BEGIN |(?i:5ec4e7)|AKIA[A-Z0-9]{16}|[^\n -~]")
_tmp = None
_core = None
_count = 0


def setUpModule():
    global _tmp, _core
    if CC is None:
        raise unittest.SkipTest("no C compiler")
    _tmp = tempfile.TemporaryDirectory()
    out = Path(_tmp.name) / "core.so"
    subprocess.run([CC, "-std=c11", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC",
                    f"-I{MONITOR / 'include'}", str(MONITOR / "src/core.c"),
                    str(SANDBOX / "tests/hook_platform.c"), "-o", str(out)], check=True)
    _core = ctypes.CDLL(str(out))
    _core.hook_taint.restype = ctypes.c_uint64
    for name in SERVERS:
        tools.Server(tools.TOOLS / name / "tool.c", Path(_tmp.name) / f"{name}.so")


def tearDownModule():
    if _tmp is not None:
        _tmp.cleanup()


class World:
    """The system of boot.c with two clients. `violations` lists each time a server read or
    wrote a buffer for a client that did not have it."""

    def __init__(self):
        global _count
        self.access = {}     # (pd, object) -> rights in its page tables
        self.caps = {}       # (pd, slot) -> [object, rights, badge]
        self.holders = {}    # (server, badge) -> pd
        self.numbers = {}    # (server, badge) -> last request number
        self.violations = []
        self.servers = {}
        for name in SERVERS:
            # A copy under a new name, because a loaded library keeps its state.
            _count += 1
            path = Path(_tmp.name) / f"{name}-{_count}.so"
            path.write_bytes((Path(_tmp.name) / f"{name}.so").read_bytes())
            self.servers[name] = load(path)
        self._hook = HOOK(self.kernel)
        _core.hook_reset(self._hook)
        for _ in range(3):
            assert _core.hook_add_pd()
        for _, kind, label, clearance in OBJECTS:
            assert _core.hook_add_object(KINDS.index(kind), ctypes.c_uint64(label),
                                         ctypes.c_uint64(clearance), SERVER)

    # The kernel's side

    def kernel(self, what, a, b, c, d, e):
        if what == INSTALL:
            self.caps[a, b] = [c, d, e]
            if e:
                self.holders[NAMES[c], e] = a
        elif what == REVOKE:
            del self.caps[a, b]
        elif what == REPLACE:
            self.caps[a, b][1] = c
        elif what == MAP:
            self.access[a, NAMES[b]] = c
        elif what == UNMAP:
            self.access.pop((a, NAMES[b]), None)
        elif what == WIPE:
            server, index = self.where(NAMES[a])
            server.write_buf(index, bytes(BUF_SIZE))
        elif what == ASK:
            return self.servers[NAMES[a]].clean_up(c | d << 1, b)
        return True

    def where(self, buffer):
        owner = next(n for n in reversed(NAMES[:NAMES.index(buffer)]) if n in SERVERS)
        return self.servers[owner], int(buffer[-1])

    # The supervisor

    def ask(self, op, *args):
        value = ctypes.c_uint64()
        array = (ctypes.c_uint64 * len(args))(*args)
        status = _core.hook_request(ctypes.c_uint64(OPS[op]), array, len(args), ctypes.byref(value))
        return status, value.value

    def grant(self, pd, buffer, rights=READ | WRITE):
        return self.ask("grant", pd, NAMES.index(buffer), rights)

    def mint(self, pd, tool, badge):
        if tool == "sanitiser":
            return self.ask("declassify", pd, NAMES.index(tool), badge)
        return self.ask("mint", pd, NAMES.index(tool), CALL, badge)

    # The clients

    def write(self, pd, buffer, data):
        if self.access.get((pd, buffer), 0) & WRITE:
            server, index = self.where(buffer)
            server.write_buf(index, data)
            return True
        return False

    def read(self, pd, buffer, length):
        if self.access.get((pd, buffer), 0) & READ:
            server, index = self.where(buffer)
            return server.read_buf(index, length)
        return None

    def call(self, pd, slot, arg):
        """Returns the reply and the calls of other clients that it completed."""
        cap = self.caps.get((pd, slot))
        if cap is None or not cap[1] & CALL:
            return None, []
        name, badge = NAMES[cap[0]], cap[2]
        server = self.servers[name]
        number = self.numbers[name, badge] = self.numbers.get((name, badge), 0) + 1
        before = bytes(server._buf)
        reply = server.request_full(badge, arg, number)
        answers = server.answers_full()
        served = [badge] if reply[0] in (OK, HELD) and arg & 0xFF in USES_BUFFER[name] else []
        # Only code-exec answers held calls through a buffer.
        served += [a[0] for a in answers if a[1] == OK and name == "code-exec"]
        self.check(name, before, served)
        return reply, answers

    def check(self, name, before, badges):
        """Every badge was served from its buffer, and no other buffer changed."""
        now = bytes(self.servers[name]._buf)
        changed = {i for i in range(2) if before[i * BUF_SIZE:][:BUF_SIZE] != now[i * BUF_SIZE:][:BUF_SIZE]}
        for badge in badges:
            if (self.holders[name, badge], buffer_of(name, badge)) not in self.access:
                self.violations.append((name, badge))
        if not changed <= {badge >> 6 for badge in badges}:
            self.violations.append((name, "changed a buffer that nobody asked it to"))


def buffer_of(tool, badge):
    return NAMES[NAMES.index(tool) + 1 + (badge >> 6)]


def load(path):
    server = tools.Server.__new__(tools.Server)
    server.lib = ctypes.CDLL(str(path))
    server.lib.agentic_tool_dispatch.restype = tools.Reply
    server.lib.agentic_tool_next_answer.restype = ctypes.c_bool
    server.lib.agentic_tool_clean_up.restype = ctypes.c_bool
    server.tool = ctypes.byref(ctypes.c_char.in_dll(server.lib, "agentic_this_tool"))
    server.set_buffers(2)
    server.set_sink()
    return server


class Search:
    """Random supervisor requests and hostile clients that pass on everything they learn.

    An `orderly` supervisor takes a client's capabilities to a tool away before it takes the
    buffer. The other kind leaves that to the monitor. Both follow the rule that a badge
    selects a buffer its client has."""

    def __init__(self, seed, orderly):
        self.rng = random.Random(seed)
        self.orderly = orderly
        self.world = World()
        self.known = {pd: [b"1+2;40", KEY[:4], b"sk-", b"hello", b"5EC4e7"] for pd in (A, B)}
        self.badges = {name: [1, 64] for name in SERVERS}
        self.sent = {}
        self.labels_from = self.rng.randrange(60)
        self.done = dict.fromkeys(("call", "held", "sent", "secret", "moved"), 0)

    def supervise(self, step):
        w, rng = self.world, self.rng
        # A labelled buffer cuts its client off from the first two tools for good.
        tool, index, pd = rng.choice(SERVERS[:2] if step < self.labels_from else SERVERS), rng.randrange(2), rng.choice((A, B))
        buffer = NAMES[NAMES.index(tool) + 1 + index]
        others = any((p, buffer) in w.access for p in (A, B) if p != pd)
        if w.access.get((pd, buffer)) and rng.random() < 0.8:
            badge = self.badges[tool][index]
            if badge < (index + 1) * 64:
                self.badges[tool][index] += 1
                w.mint(pd, tool, badge)
        elif rng.random() < (0.2 if others else 0.8):
            self.take(tool, index)
            self.done["moved"] += others
            w.grant(pd, buffer)
        elif w.caps and rng.random() < 0.3:
            holder, slot = rng.choice(sorted(w.caps))
            obj = NAMES[w.caps[holder, slot][0]]
            if obj not in SERVERS:
                self.take(*self.server_of(obj))
            w.ask("revoke", holder, slot)

    def server_of(self, buffer):
        return next(n for n in reversed(NAMES[:NAMES.index(buffer)]) if n in SERVERS), int(buffer[-1])

    def take(self, tool, index):
        if not self.orderly:
            return
        w = self.world
        for (pd, slot), (obj, _, badge) in sorted(w.caps.items()):
            if NAMES[obj] == tool and badge >> 6 == index:
                w.ask("revoke", pd, slot)

    def attack(self):
        w, rng, pd = self.world, self.rng, self.rng.choice((A, B))
        mapped = sorted(o for p, o in w.access if p == pd)
        if mapped:
            buffer = rng.choice(mapped)
            if rng.random() < 0.5:
                self.known[pd].append(w.read(pd, buffer, rng.choice((20, 32))).rstrip(b"\0"))
            else:
                w.write(pd, buffer, rng.choice(self.known[pd][-8:] + self.known[pd][:5]) + b"\0" * 8)
        slots = sorted(s for (p, s), c in w.caps.items() if p == pd and c[2])
        if slots:
            slot = rng.choice(slots)
            arg = self.argument(NAMES[w.caps[pd, slot][0]])
            reply, answers = w.call(pd, slot, arg)
            if reply is None:
                return
            self.done["call"] += reply[0] == OK
            self.done["held"] += len(answers)
            tool, badge = NAMES[w.caps[pd, slot][0]], w.caps[pd, slot][2]
            if tool == "sanitiser" and reply[0] == OK and arg & 0xFF != tools.SAN_REMAINING:
                self.sent[badge] = self.sent.get(badge, 0) + 1
                self.done["sent"] += 1

    def argument(self, tool):
        """Mostly a request that the tool can carry out."""
        rng = self.rng
        if rng.random() < 0.1:
            return rng.randint(0, 9) | rng.choice((0, 1, 4, 513, 2**55)) << 8
        length = rng.choice((1, 3, 6, 20))
        if tool == "code-exec":
            return rng.choice((tools.EXEC_RUN, tools.EXEC_RUN_WAIT, tools.EXEC_STEP)) | length << 8
        if tool == "file-store":
            return rng.choice((tools.BUF_READ | 2 << 8, tools.BUF_WRITE | 2 << 8 | length << 16,
                               tools.APPEND, tools.APPEND_WAIT))
        if tool == "credential-store":
            return rng.choice((tools.CRED_GET, tools.CRED_GET, tools.CRED_HOLD, tools.CRED_WAITING))
        return rng.choice((tools.SAN_SEND | rng.randrange(256) << 8, tools.SAN_SEND_TEXT | length << 8,
                           tools.SAN_REMAINING))

    def problems(self):
        w, found = self.world, list(self.world.violations)
        for (tool, badge), pd in w.holders.items():
            live = any(p == pd and NAMES[c[0]] == tool and c[2] == badge and c[1] & CALL
                       for (p, _), c in w.caps.items())
            if not live and w.servers[tool].lib.agentic_tool_holds(ctypes.c_uint64(badge)):
                found.append((tool, badge, "a call outlived its capability"))
        for pd in (A, B):
            learnt = any(KEY in data for data in self.known[pd])
            self.done["secret"] += learnt
            if learnt and not _core.hook_taint(pd) & SECRET:
                found.append((pd, "knows the credential and is not tainted"))
        for name, kind, label, _ in OBJECTS:
            if kind == "buffer" and not label:
                server, index = w.where(name)
                if KEY in server.read_buf(index, BUF_SIZE):
                    found.append((name, "holds the credential without a label"))
        for badge, count in self.sent.items():
            if count > tools.SAN_MAX_MESSAGES:
                found.append((badge, "sent more than its quota"))
        _, length, data = w.servers["sanitiser"].read_sink()
        if length > 1 and BLOCKED.search(data):  # a code of one byte is not checked as text
            found.append((data, "passed the sanitiser"))
        return found

    def run(self, steps):
        for step in range(steps):
            self.supervise(step)
            for _ in range(6):
                self.attack()
            found = self.problems()
            if found:
                return found
        return []


@unittest.skipIf(CC is None, "no C compiler")
class RandomAttacks(unittest.TestCase):
    def test_both_clients_are_contained(self):
        for orderly in (True, False):
            done = {}
            for seed in range(40):
                search = Search(seed, orderly)
                self.assertEqual(search.run(60), [], (seed, orderly))
                for key, count in search.done.items():
                    done[key] = done.get(key, 0) + count
            # Guards against a search in which nothing happens.
            for key, count in done.items():
                self.assertGreater(count, 20, (key, orderly, done))


@unittest.skipIf(CC is None, "no C compiler")
class BufferThatMoves(unittest.TestCase):
    """A client that loses its buffer and keeps its tool would still reach the buffer through
    the server, because the badge goes on selecting it. The monitor therefore takes the
    tool away with the buffer (docs/spec/sandbox.md, "Local tool protection domains")."""

    def setUp(self):
        self.w = World()

    def move(self, tool, buffer):
        """A has the tool and its buffer. Then B is given the buffer."""
        self.assertEqual(self.w.grant(A, buffer), (OK, 1))
        self.assertEqual(self.w.mint(A, tool, 1), (OK, 2))
        yield
        self.assertEqual(self.w.grant(B, buffer)[0], OK)
        self.assertIsNone(self.w.read(A, buffer, 1))
        yield

    def test_a_held_call_ends(self):
        steps = self.move("code-exec", "exec0")
        next(steps)
        self.w.write(A, "exec0", b"1234567")
        self.assertEqual(self.w.call(A, 2, tools.EXEC_RUN_WAIT | 7 << 8)[0][0], HELD)
        next(steps)
        self.w.write(B, "exec0", b"data of B")
        self.w.mint(B, "code-exec", 2)
        self.assertEqual(self.w.call(B, 2, tools.EXEC_STEP)[0][3], 0)
        self.assertEqual(self.w.read(B, "exec0", 9), b"data of B")

    def test_the_old_client_cannot_call(self):
        for tool, buffer, request in (("code-exec", "exec0", tools.EXEC_RUN),
                                      ("sanitiser", "san0", tools.SAN_SEND_TEXT)):
            with self.subTest(tool):
                self.setUp()
                for _ in self.move(tool, buffer):
                    pass
                self.w.write(B, buffer, b"41000")
                self.assertIsNone(self.w.call(A, 2, request | 5 << 8)[0])
                self.assertEqual(self.w.servers["sanitiser"].read_sink()[2], b"")

    def test_another_buffer_of_the_same_server_does_not_keep_the_badge(self):
        self.w.grant(A, "exec0")
        self.w.grant(A, "exec1")
        self.w.mint(A, "code-exec", 64)
        self.w.grant(B, "exec1")
        self.w.write(B, "exec1", b"41000")
        self.assertIsNone(self.w.call(A, 3, tools.EXEC_RUN | 5 << 8)[0])

    def test_a_revoked_buffer_takes_the_tool_with_it(self):
        self.w.grant(A, "exec0")
        self.w.mint(A, "code-exec", 1)
        self.assertEqual(self.w.ask("revoke", A, 1)[0], OK)
        self.w.grant(B, "exec0")
        self.w.write(B, "exec0", b"41000")
        self.assertIsNone(self.w.call(A, 2, tools.EXEC_RUN | 5 << 8)[0])

    def test_revoking_the_tool_first_is_enough(self):
        self.w.grant(A, "exec0")
        self.w.mint(A, "code-exec", 1)
        self.w.write(A, "exec0", b"1234567")
        self.assertEqual(self.w.call(A, 2, tools.EXEC_RUN_WAIT | 7 << 8)[0][0], HELD)
        self.assertEqual(self.w.ask("revoke", A, 2)[0], OK)
        self.w.grant(B, "exec0")
        self.w.write(B, "exec0", b"data of B")
        self.w.mint(B, "code-exec", 2)
        self.assertEqual(self.w.call(B, 2, tools.EXEC_STEP)[0][3], 0)
        self.assertEqual(self.w.read(B, "exec0", 9), b"data of B")


@unittest.skipIf(CC is None, "no C compiler")
class FuzzTools(unittest.TestCase):
    """Malformed requests, texts and network answers, with the compiler's sanitisers on."""

    REQUESTS = 200_000

    def test_no_request_breaks_a_server(self):
        flags = ["-std=c11", "-Wall", "-Wextra", "-Werror", "-g", "-O1",
                 "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
        out = Path(_tmp.name)
        (out / "empty.c").write_text("int main(void) { return 0; }\n", encoding="utf-8")
        if subprocess.run([CC, *flags, out / "empty.c", "-o", out / "empty"],
                          capture_output=True).returncode:
            self.skipTest("the compiler has no sanitisers")
        running = {}
        for source in sorted(tools.TOOLS.glob("*/tool.c")):
            name = source.parent.name
            remote = [tools.REMOTE] if "agentic/link.h" in source.read_text(encoding="utf-8") else []
            subprocess.run([CC, *flags, f"-I{tools.TOOLS / 'include'}", f"-I{MONITOR / 'include'}",
                            SANDBOX / "tests/fuzz_tools.c", source, tools.TOOLS / "common/dispatch.c",
                            *remote, "-o", out / f"fuzz-{name}"], check=True)
            running[name] = subprocess.Popen([out / f"fuzz-{name}", "1", str(self.REQUESTS)],
                                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        for name, process in running.items():
            carried_out, errors = process.communicate()
            self.assertEqual(process.returncode, 0, (name, errors))
            # Otherwise only the refusals were tested.
            self.assertGreater(int(carried_out), 300, name)


def main():
    parser = argparse.ArgumentParser(description="Search for attacks at random.")
    parser.add_argument("--runs", type=int, default=1000)
    parser.add_argument("--seed", type=int, default=1_000_000, help="the first seed")
    args = parser.parse_args()
    setUpModule()
    failed = 0
    for seed in range(args.seed, args.seed + args.runs):
        found = Search(seed, orderly=seed % 2 == 0).run(60)
        if found:
            failed += 1
            print(f"seed {seed}: {found}")
    print(f"{args.runs} runs, {failed} with a problem")
    tearDownModule()
    return failed != 0


if __name__ == "__main__":
    sys.exit(main())
