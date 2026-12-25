"""Random scenarios for the cross-check, in the form run_scenarios.py uses.

The scenarios in evaluation/scenarios/ each tell one story, so many rules of the
monitor are never at stake in them. These have no story. Each is a run of random
requests and actions over one fixed system, chosen so that most are plausible and
some are refused. The seed is fixed, so every run compares the same scenarios.
"""

from __future__ import annotations

import random
from typing import Any

from backends import ModelBackend

PREFIX = "GEN-"
COUNT = 100
STEPS = 30

RIGHTS = ("read", "write", "call", "grant")
LABELS = ("credentials", "personal")
DOMAINS = ("agent", "helper", "other")
PATTERN = "AKIA[0-9A-Z]{16}"
DATA = ("hello", "", "{x}", "note {y}", "AKIA0123456789ABCDEF")

OBJECTS: tuple[dict[str, Any], ...] = (
    {"name": "scratch", "kind": "buffer", "server": "helper", "contents": "draft"},
    {"name": "private", "kind": "buffer", "server": "helper", "label": list(LABELS)},
    {"name": "mixed", "kind": "buffer", "label": list(LABELS), "clearance": ["credentials"]},
    {"name": "vault", "kind": "store", "label": ["credentials"], "contents": "hunter2"},
    {"name": "public", "kind": "store", "contents": "news"},
    {"name": "net", "kind": "tool", "external": True, "server": "other", "response": "page"},
    {"name": "records", "kind": "tool", "external": True, "label": ["personal"], "response": "born 1970"},
    {"name": "pipe", "kind": "tool", "server": "helper"},
    {"name": "inbox", "kind": "tool", "server": "other", "label": ["credentials"],
     "clearance": ["personal"], "response": "a letter"},
    {"name": "clean", "kind": "sanitiser", "sink": "net", "block_patterns": [PATTERN]},
)

OPS = {
    "grant": 6, "mint": 7, "narrow": 3, "revoke": 2, "taint": 1, "declassify": 1,
    "read": 4, "write": 4, "call": 6, "send": 4, "copy": 4, "transfer": 5,
    "process": 1, "reply": 2,
}


def _rights(rng: random.Random, usual: tuple[str, ...]) -> list[str]:
    pool = usual if rng.random() < 0.8 else RIGHTS
    return [r for r in pool if rng.random() < 0.7]


def _step(rng: random.Random, backend: ModelBackend, caps: dict[str, Any], number: int) -> dict[str, Any]:
    op = rng.choices(list(OPS), list(OPS.values()))[0]
    held = {name: backend.m.caps[cid] for name, cid in caps.items() if cid in backend.m.caps}

    def pick(right: str | None = None, holder: str | None = None, kind: str | None = None) -> str:
        """A capability, usually one that fits, sometimes any or none."""
        fits = [n for n, c in held.items()
                if (right is None or right in c.rights) and (holder is None or c.holder == holder)
                and (kind is None or backend.m.objects[c.obj].kind == kind)]
        if fits and rng.random() < 0.9:
            return rng.choice(fits)
        return rng.choice([*caps, "none"])

    def named(*kinds: str) -> str:
        if rng.random() < 0.1:
            kinds = ("buffer", "store", "tool", "sanitiser")
        return rng.choice([o["name"] for o in OBJECTS if o["kind"] in kinds])

    if op in ("process", "reply"):
        return {"actor": "server", "op": op, "object": named("tool")}
    if op in ("grant", "mint", "narrow", "revoke", "taint", "declassify"):
        # A few requests come from a domain that has no right to make them.
        step: dict[str, Any] = {"actor": "monitor" if rng.random() < 0.97 else "agent", "op": op}
        if op in ("narrow", "revoke"):
            step["cap"] = pick()
        else:
            step["holder"] = rng.choice(DOMAINS)
        if op == "grant":
            step |= {"object": named("buffer", "store"), "rights": _rights(rng, ("read", "write"))}
        elif op == "mint":
            step |= {"object": named("tool"), "rights": _rights(rng, ("write", "call", "grant"))}
        elif op == "declassify":
            step["object"] = named("sanitiser")
        elif op == "taint":
            step["labels"] = [rng.choice(LABELS)]
        elif op == "narrow":
            step["rights"] = _rights(rng, RIGHTS)[:2]
        if op in ("mint", "declassify"):
            step["badge"] = rng.randint(0, 12)
        if op in ("grant", "mint", "declassify"):
            step["as"] = f"c{number}"
        return step

    right = {"read": "read", "write": "write", "call": "call", "send": "write"}.get(op)
    step = {"actor": "agent", "op": op, "cap": pick(right, kind="tool" if op == "send" else None)}
    cap = held.get(step["cap"])
    step["pd"] = cap.holder if cap and rng.random() < 0.95 else rng.choice(DOMAINS)
    if op in ("write", "call", "send"):
        step["data"] = rng.choice(DATA)
    if op == "call":
        step["hold"] = rng.random() < 0.6
    if op in ("read", "call"):
        step["save"] = rng.choice(("x", "y"))
    if op == "copy":
        step["as"] = f"c{number}"
        if rng.random() < 0.5:
            step["rights"] = _rights(rng, RIGHTS)
    if op == "transfer":
        step["via"] = pick("grant", step["pd"], "tool")
        via = held.get(step["via"])
        server = backend.m.objects[via.obj].server if via else None
        step["to"] = server if server and rng.random() < 0.95 else rng.choice(DOMAINS)
        step["as"] = f"c{number}"
    return step


def scenario(seed: int, steps: int = STEPS) -> dict[str, Any]:
    """Steps are chosen by running the reference model alongside."""
    rng = random.Random(seed)
    backend = ModelBackend()
    backend.setup(list(OBJECTS))
    caps: dict[str, Any] = {}
    values: dict[str, Any] = {}
    chosen = []
    for number in range(1, steps + 1):
        step = _step(rng, backend, caps, number)
        got, value, _ = backend.step(step, caps, values)
        if got == "allowed":
            if "as" in step:
                caps[step["as"]] = value
            if "save" in step:
                values[step["save"]] = value
        chosen.append(step | {"expect": got})
    return {
        "id": f"{PREFIX}{seed:03d}", "title": "generated", "category": "revocation-cleanup",
        "kind": "cleanup", "object": [dict(o) for o in OBJECTS], "step": chosen,
    }


def scenarios(count: int = COUNT) -> list[dict[str, Any]]:
    return [scenario(seed) for seed in range(count)]
