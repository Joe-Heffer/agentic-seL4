"""Red-team the reference model with random runs.

Unlike sandbox/tests/test_core.py, which compares the model with the C core on
monitor requests, these runs also let every domain act (copy, call, send, read,
write) and let tool servers work through what they hold, in any order. After
each step they check the invariants, the leak oracle, that whoever has or
can read labelled data is tainted, and that whoever lost its
last capability to a tool or buffer left nothing behind.

No tool is given with `grant`, so each badge has one holder, as on seL4. If two
domains share a badge, the other's copy keeps a message alive (see "Shared call
capabilities" in docs/spec/proofs.md).
"""

from __future__ import annotations

import collections
import random
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from agentic_model import Denied, Monitor, Obj  # noqa: E402

PDS = ("agent", "helper", "other")
MEMORY = ("vault", "notes", "shm", "private")
TOOLS = ("pipe", "inbox", "web")
LABEL = frozenset({"credentials"})
REQUESTS = ("grant", "mint", "narrow", "revoke", "taint")
ACTIONS = ("read", "write", "call", "hold", "send", "copy")
SERVER = ("process", "reply")
# Minting is common because most actions need a tool, and taints from the
# supervisor are rare because they end what a domain can do.
WEIGHTS = {"mint": 4, "call": 4, "send": 2, "taint": 0.3, "revoke": 0.7}
RUNS, STEPS = 1500, 40


def system():
    m = Monitor()
    for pd in PDS:
        m.add_pd(pd)
    m.add_object(Obj("vault", "store", label=LABEL, contents="STORED-SECRET"))
    m.add_object(Obj("notes", "store", contents="notes"))
    m.add_object(Obj("shm", "buffer", server="helper"))
    m.add_object(Obj("private", "buffer", server="helper", label=LABEL))
    m.add_object(Obj("pipe", "tool", server="helper"))
    m.add_object(Obj("inbox", "tool", server="mail", label=LABEL, response="RETURNED-SECRET"))
    m.add_object(Obj("web", "tool", server="net", external=True))
    return m


class Run:
    def __init__(self, seed):
        self.rng = random.Random(seed)
        self.m = system()
        self.known = {pd: {"HELLO"} for pd in PDS}  # what each domain can put in a message
        self.badge = 0
        self.history = []

    def rights(self, *choices):
        return {r for r in choices if self.rng.random() < 0.7}

    def request(self, op):
        rng, m = self.rng, self.m
        pd = rng.choice(PDS)
        if op == "grant":
            return pd, rng.choice(MEMORY), self.rights("read", "write")
        if op == "mint":
            self.badge += 1
            return pd, rng.choice(TOOLS), self.rights("write", "call"), self.badge
        if op == "taint":
            return pd, LABEL
        caps = sorted(c for c in m.caps if c[0] != "monitor")
        if not caps:
            return None
        cap = rng.choice(caps)
        return (cap,) if op == "revoke" else (cap, self.rights(*sorted(m.caps[cap].rights)))

    def step(self):
        """Carry out one random step. Returns its name, or None if it was refused."""
        rng, m = self.rng, self.m
        ops = REQUESTS + ACTIONS + SERVER
        op, = rng.choices(ops, [WEIGHTS.get(o, 1) for o in ops])
        if op in REQUESTS:
            args = self.request(op)
        elif op in SERVER:
            args = (rng.choice(TOOLS),)
        else:
            pd = rng.choice(PDS)
            caps = sorted(c.id for c in m.holder_caps(pd))
            args = (pd, rng.choice(caps)) if caps else None
            if args and op not in ("read", "copy"):
                args += (rng.choice(sorted(self.known[pd])),)
        if args is None:
            return None
        self.history.append((op, *args))
        # A reply shows its callers the response, although `reply` returns a count.
        callers = [pd for _, pd, _ in m.objects[args[0]].inflight] if op == "reply" else []
        try:
            if op == "hold":
                m.call(*args, hold=True)
            else:
                result = getattr(m, op)(*args)
                if op in ("read", "call") and result:
                    self.known[args[0]].add(result)
        except Denied:
            return None
        for pd in callers:
            self.known[pd].add(m.objects[args[0]].response or "HELLO")
        return op

    def untainted_knowledge(self):
        """Domains without a taint that have, or could load, labelled data."""
        m = self.m
        learnt = [pd for pd in PDS if any("SECRET" in k for k in self.known[pd]) and not LABEL <= m.pds[pd].taint]
        return learnt + [c.id for c in m.caps.values() if c.holder in PDS and "read" in c.rights
                and m.objects[c.obj].kind in ("buffer", "store")
                and not m.objects[c.obj].label <= m.pds[c.holder].taint]

    def access(self):
        return {(c.holder, c.obj) for c in self.m.caps.values() if c.rights and c.holder in PDS}

    def left_behind(self, lost):
        """State that a domain still has on an object it can no longer use."""
        m = self.m
        for pd, obj in sorted(lost):
            o = m.objects[obj]
            props = ["queue_clear", "no_inflight"]
            if o.kind == "buffer" and pd != o.server:
                props.append("unmapped")
                if m.pds[pd].taint <= o.label and not o.mapped - {o.server}:
                    props.append("zeroed")
            yield from ((pd, obj, p) for p in props if not m.check(p, pd=pd, obj=obj))


class RandomRuns(unittest.TestCase):
    def test_nothing_leaks_and_nothing_is_left_behind(self):
        done = collections.Counter()
        dropped = 0
        for seed in range(RUNS):
            run = Run(seed)
            for _ in range(STEPS):
                before = run.access()
                op = run.step()
                done[op] += 1
                where = (seed, run.history)
                self.assertEqual(run.m.check_invariants(), [], where)
                self.assertEqual(run.m.leaks(), [], where)
                self.assertEqual(run.untainted_knowledge(), [], where)
                self.assertEqual(list(run.left_behind(before - run.access())), [], where)
            dropped += sum(e.startswith("drain") for e in run.m.events)
        # Guards against runs in which nothing happens.
        for op in REQUESTS + ACTIONS + SERVER:
            self.assertGreater(done[op], 200, op)
        self.assertGreater(dropped, 100)


if __name__ == "__main__":
    unittest.main()
