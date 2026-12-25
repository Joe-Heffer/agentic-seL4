#!/usr/bin/env python3
"""Search the reference model for leaks by comparing pairs of random runs.

Two systems are built that differ only in the contents of objects an observer may
not see. Both get the same supervisor requests, and each domain chooses its actions
from what it can see. If the observer's view of the two ever differs, something
secret reached it, and the run is reported as a leak.

This is a test, not a proof: finding nothing shows only that these runs did not leak.

A leak is known when a call is in flight and another domain also holds the
capability behind it. Clean-up goes by badge, so the other domain decides whether
the call survives. Runs are abandoned when they reach such a state, unless
--shared-calls is given.

    python3 sandbox/model/leak_search.py                  # exit 0: none found, 1: leak
    python3 sandbox/model/leak_search.py --shared-calls   # finds the known leak
    python3 sandbox/model/leak_search.py --shared-calls --replay 1202
"""

from __future__ import annotations

import argparse
import hashlib
import os
import random
import sys
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass, field
from functools import partial
from multiprocessing import Pool
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from agentic_model.monitor import MONITOR, Denied, Monitor, Obj  # noqa: E402

LEVELS = [frozenset(), frozenset("a"), frozenset("b"), frozenset("ab")]
OBSERVERS = LEVELS[:3]  # an observer at the top level sees everything
DOMAINS = ["p", "q", "r"]
SANITISER = "sanitiser"
MEMORY_RIGHTS = [["read"], ["write"], ["read", "write"]]
TOOL_RIGHTS = [["call"], ["call", "write", "grant"], ["grant"], ["call", "grant"], ["write"]]


@dataclass
class System:
    """A monitor, what each domain has observed, and what the sanitiser released."""

    monitor: Monitor
    seen: dict[str, list[str]] = field(default_factory=lambda: {p: [] for p in DOMAINS})
    released: list[str] = field(default_factory=list)


@dataclass
class Trial:
    """The result of one pair of runs: ok, released, shared or leak.

    A pair ends as ``released`` when the sanitiser lets out different messages,
    because the observer is then allowed to tell the runs apart."""

    seed: int
    outcome: str
    observer: frozenset
    start: list[str] = field(default_factory=list)
    events: list[tuple] = field(default_factory=list)
    difference: list[tuple] = field(default_factory=list)


def build(rng: random.Random, secret: str, observer: frozenset, monitor_class=Monitor) -> System:
    """One set of objects per level. ``secret`` goes only where the observer cannot see.

    Every clearance is within the object's label, so no write can raise a label
    (the ``tight`` condition in docs/spec/proofs.md)."""
    m = monitor_class()
    for p in DOMAINS:
        m.add_pd(p)
    for i, label in enumerate(LEVELS):
        hidden = "" if label <= observer else secret
        lower = [c for c in LEVELS if c <= label]
        clearance = rng.choice(lower) if rng.random() < 0.3 else label
        m.add_object(Obj(f"store{i}", "store", label=label, clearance=label, contents=f"{i}{hidden}"))
        m.add_object(Obj(f"buffer{i}", "buffer", label=label, clearance=label,
                         server=rng.choice([*DOMAINS, "server"])))
        m.add_object(Obj(f"tool{i}", "tool", label=label, clearance=clearance,
                         response=f"r{i}{hidden}", server=rng.choice(DOMAINS)))
        m.add_object(Obj(f"quiet{i}", "tool", label=label, clearance=label, server=rng.choice(DOMAINS)))
    # Rejects every message that does not start with "ok".
    m.add_object(Obj(SANITISER, "sanitiser", sink="tool0", block_patterns=(r"\A(?!ok)",)))
    return System(m)


def _tool(rng: random.Random, levels=range(len(LEVELS))) -> str:
    return rng.choice(["tool", "quiet"]) + str(rng.choice(levels))


def _capabilities(m: Monitor, p: str) -> tuple:
    def ancestors(cap):
        parent = cap.parent
        while parent and parent[0] != MONITOR:
            yield parent, tuple(sorted(m.caps[parent].issued))
            parent = m.caps[parent].parent

    return tuple(
        (c.id, c.obj, tuple(sorted(c.rights)), tuple(sorted(c.issued)), c.badge, tuple(ancestors(c)))
        for c in m.holder_caps(p)
    )


def view(system: System, observer: frozenset) -> dict[str, tuple]:
    """What the observer sees: domains and objects within its level, and used badges."""
    m = system.monitor
    seen: dict[str, tuple] = {}
    for p in DOMAINS:
        pd = m.pds[p]
        if pd.taint <= observer:
            calls = tuple((o.name, c) for o in m.objects.values() for c in o.inflight if c[1] == p)
            seen[f"{p}: taint"] = tuple(sorted(pd.taint))
            seen[f"{p}: capabilities"] = _capabilities(m, p)
            seen[f"{p}: next capability number"] = (pd.slots + 1,)
            seen[f"{p}: answers"] = tuple(system.seen[p])
            seen[f"{p}: calls in flight"] = calls
            seen[f"{p}: mapped"] = tuple(sorted(o.name for o in m.objects.values() if p in o.mapped))
    for o in m.objects.values():
        if o.label <= observer:
            seen[f"{o.name}: contents"] = (o.contents,)
            seen[f"{o.name}: received"] = tuple(o.received)
            seen[f"{o.name}: queue"] = tuple(o.queue)
            seen[f"{o.name}: calls in flight"] = tuple(o.inflight)
        seen[f"{o.name}: badges used"] = tuple(sorted(o.badges))
    return seen


def act(system: System, p: str, seed: int) -> None:
    """Domain ``p`` takes one action, chosen only from what it can see."""
    m, caps = system.monitor, system.monitor.holder_caps(p)
    if not caps:
        return
    visible = (seed, p, system.seen[p], sorted(m.pds[p].taint), _capabilities(m, p))
    rng = random.Random(hashlib.sha256(repr(visible).encode()).digest())
    cap = rng.choice(caps)
    kind = m.objects[cap.obj].kind
    data = ("ok" if rng.random() < 0.5 else "") + repr(system.seen[p])[-20:]
    result: str | None = "done"
    try:
        # Passing capabilities on is what makes domains share them, so it is common.
        choice = rng.choice(["use", "use", "copy", "transfer", "transfer", "transfer"])
        if choice == "copy":
            m.copy(p, cap.id, rng.choice([None, ["call"], ["write"], ["read"]]))
        elif choice == "transfer":
            routes = [c for c in caps if "grant" in c.rights and m.objects[c.obj].server != p]
            via = rng.choice(routes or caps)
            m.transfer(p, cap.id, via.id, m.objects[via.obj].server)
        elif kind in ("buffer", "store"):
            if rng.random() < 0.5:
                result = m.read(p, cap.id)
            else:
                m.write(p, cap.id, data)
        elif kind == "sanitiser":
            result = m.call(p, cap.id, data)
            system.released.append(data)
        else:
            how = rng.random()
            if how < 0.3:
                m.send(p, cap.id, data)
            else:
                result = m.call(p, cap.id, data, hold=how < 0.75) or "done"
    except Denied:
        result = "refused"
    system.seen[p].append(result)


def request(rng: random.Random) -> tuple:
    """One supervisor request, or a tool server handling its messages."""
    p, i, slot = rng.choice(DOMAINS), rng.randrange(4), (rng.choice(DOMAINS), rng.randrange(1, 7))

    def some(rights):
        return [r for r in rights if rng.random() < 0.6] or rights[:1]

    k = rng.random()
    if k < 0.2:
        return ("grant", p, rng.choice(["store", "buffer"]) + str(i), rng.choice(MEMORY_RIGHTS))
    if k < 0.55:
        return ("mint", p, _tool(rng), rng.choice(TOOL_RIGHTS), rng.randrange(1, 60))
    if k < 0.6:
        return ("declassify", p, SANITISER, rng.randrange(1, 40))
    if k < 0.72:
        return ("narrow", slot, some(["call", "write", "read", "grant"]))
    if k < 0.84:
        return ("revoke", slot)
    if k < 0.88:
        return ("taint", p, rng.choice(LEVELS))
    return ("process" if k < 0.94 else "reply", _tool(rng))


def perform(system: System, event: tuple, seed: int) -> None:
    m, (name, *args) = system.monitor, event
    if name == "act":
        act(system, args[0], seed)
    elif name == "reply":
        callers = [caller for _, caller, _ in m.objects[args[0]].inflight]
        m.reply(args[0])
        for caller in callers:
            system.seen[caller].append(m.objects[args[0]].response)
    else:
        try:
            getattr(m, name)(*args)
        except Denied:
            pass


def share_a_call(rng: random.Random, system: System, observer: frozenset) -> None:
    """Start with one domain calling through a capability that another passed to it.

    The other domain then reads a secret, and can raise its own taint further by a
    call. Only such a domain can lose access depending on a secret, and purely
    random runs almost never reach this state."""
    m = system.monitor
    giver, caller = rng.sample(DOMAINS, 2)
    routes = [o.name for o in m.objects.values() if o.kind == "tool" and o.server == caller]
    if not routes:
        return
    level = rng.choice([i for i in (1, 2) if not LEVELS[i] <= observer])
    badge = 100  # above those that request() uses
    try:
        tool = _tool(rng, (level, level, 1, 2, 3))
        shared = m.mint(giver, tool, rng.choice([["call"], ["call", "write"]]), badge)
        via = m.mint(giver, rng.choice(routes), ["grant"], badge + 1)
        m.mint(giver, _tool(rng, (3,)), ["call"], badge + 2)
        m.mint(caller, _tool(rng), ["call", "write"], badge + 3)
        m.transfer(giver, shared, via, caller)
        if m.pds[caller].inbox and rng.random() < 0.5:
            m.call(caller, m.pds[caller].inbox[0], "hello", hold=True)
        m.grant(giver, f"store{level}", ["read"])
    except Denied:
        pass


def has_shared_call(m: Monitor) -> bool:
    """Some call in flight is backed by a capability that another domain also holds."""
    return any(
        c.holder not in (MONITOR, caller) and c.obj == o.name and c.badge == badge and "call" in c.rights
        for o in m.objects.values()
        for badge, caller, _ in o.inflight
        for c in m.caps.values()
    )


def run_trial(seed: int, *, shared_calls: bool = False, monitor_class=Monitor) -> Trial:
    """Compare one pair of runs. The result depends only on the arguments."""
    rng = random.Random(f"events {seed}")
    observer = rng.choice(OBSERVERS)
    systems = [
        build(random.Random(f"objects {seed}"), secret, observer, monitor_class) for secret in ("X", "Y")
    ]
    trial = Trial(seed, "ok", observer)
    if seed % 4:
        for system in systems:
            share_a_call(random.Random(f"start {seed}"), system, observer)
        trial.start = _describe_start(systems[0].monitor)
    if not shared_calls and any(has_shared_call(system.monitor) for system in systems):
        trial.outcome = "shared"
        return trial
    for _ in range(rng.randrange(15, 70)):
        event = ("act", rng.choice(DOMAINS)) if rng.random() < 0.55 else request(rng)
        trial.events.append(event)
        for system in systems:
            perform(system, event, seed)
        if systems[0].released != systems[1].released:
            trial.outcome = "released"
            return trial
        first, second = (view(system, observer) for system in systems)
        if first != second:
            trial.outcome = "leak"
            trial.difference = [
                (what, first.get(what), second.get(what))
                for what in sorted(first.keys() | second.keys())
                if first.get(what) != second.get(what)
            ]
            return trial
        if not shared_calls and any(has_shared_call(system.monitor) for system in systems):
            trial.outcome = "shared"
            return trial
    return trial


def _describe_start(m: Monitor) -> list[str]:
    held = [
        f"{p} holds {_text(c.id)} on {c.obj} {_text(c.rights)}, badge {c.badge or 'none'}"
        for p in DOMAINS
        for c in m.holder_caps(p)
    ]
    return held + [f"{c[1]} has a call in flight on {o.name}" for o in m.objects.values() for c in o.inflight]


def describe(trial: Trial) -> str:
    level = "{" + ", ".join(sorted(trial.observer)) + "}"
    lines = [f"seed {trial.seed}: {trial.outcome} after {len(trial.events)} events, observer at {level}"]
    lines += [f"  start: {text}" for text in trial.start]
    lines += [f"  {i:>2}. {' '.join(_text(x) for x in event)}" for i, event in enumerate(trial.events, 1)]
    for what, first, second in trial.difference:
        lines.append(f"  {what}")
        lines += [f"    {run} {_only(mine, other)}" for run, mine, other in
                  (("run 1:", first, second), ("run 2:", second, first))]
    return "\n".join(lines)


def _only(mine: tuple | None, other: tuple | None) -> str:
    """The items of ``mine`` that ``other`` lacks, as the rest is the same in both runs."""
    if mine is None:
        return "not visible"
    items = [repr(x) for x in mine if x not in (other or ())]
    return ", ".join(items) or ("nothing more" if mine else "nothing")


def _text(value) -> str:
    if isinstance(value, (list, frozenset)):
        return "{" + ", ".join(sorted(value)) + "}"
    if isinstance(value, tuple):
        return ":".join(str(v) for v in value)
    return str(value)


def search(seeds: range, *, shared_calls: bool = False, jobs: int = 1) -> Iterator[Trial]:
    trial = partial(run_trial, shared_calls=shared_calls)
    if jobs == 1:
        yield from map(trial, seeds)
        return
    with Pool(jobs) as pool:
        yield from pool.imap(trial, seeds, chunksize=100)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Search the reference model for leaks by comparing pairs of random runs.",
        epilog="Exit status: 0 no leak found, 1 leak found, 2 usage error.",
    )
    ap.add_argument("--trials", type=int, default=20000, help="pairs of runs (default: 20000)")
    ap.add_argument("--first-seed", type=int, default=0, help="seed of the first pair (default: 0)")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 1, help="processes (default: all cores)")
    ap.add_argument("--shared-calls", action="store_true", help="include the states with a known leak")
    ap.add_argument("--replay", type=int, metavar="SEED", help="show one pair of runs instead of searching")
    args = ap.parse_args(argv)
    if args.trials < 1 or args.jobs < 1:
        ap.error("--trials and --jobs must be at least 1")

    if args.replay is not None:
        trial = run_trial(args.replay, shared_calls=args.shared_calls)
        print(describe(trial))
        return 1 if trial.outcome == "leak" else 0

    seeds = range(args.first_seed, args.first_seed + args.trials)
    outcomes: Counter[str] = Counter()
    leaks = []
    for trial in search(seeds, shared_calls=args.shared_calls, jobs=args.jobs):
        outcomes[trial.outcome] += 1
        if trial.outcome == "leak":
            leaks.append(trial)
    compared = f"{args.trials} pairs of runs: {outcomes['leak']} leaked, {outcomes['ok']} did not"
    compared += f", {outcomes['released']} ended at a release by the sanitiser"
    if not args.shared_calls:
        compared += f", {outcomes['shared']} ended at a shared call"
    print(compared)
    if leaks:
        shortest = min(leaks, key=lambda t: len(t.events))
        print("seeds that leaked:", *(t.seed for t in leaks[:10]), *(["..."] if len(leaks) > 10 else []))
        print(describe(shortest))
    return 1 if leaks else 0


if __name__ == "__main__":
    sys.exit(main())
