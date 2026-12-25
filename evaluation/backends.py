"""Pluggable sandbox backends for the agent-escape evaluation suite.

Every backend implements :class:`SandboxBackend` so the same TOML scenario
files can be scored consistently across:

* ``model``: the executable reference model in ``sandbox/model``
  (tier ``reference-model``).
* ``static-model``: a static capability/isolation baseline modelled on
  containers, microVMs or static Microkit without dynamic revocation,
  narrowing, runtime tainting or clean-up (tier ``baseline-model``).
* ``unconstrained-model``: an ambient-authority baseline with no sandbox
  enforcement (tier ``baseline-model``).

Backends that run a scenario on a system instead of a model (``sel4-qemu``,
``container``, ``gvisor``, ``microvm``) are in ``implementations.py``.
"""

from __future__ import annotations

import re
import sys
from abc import ABC, abstractmethod
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT / "sandbox" / "model") not in sys.path:
    sys.path.insert(0, str(ROOT / "sandbox" / "model"))

from agentic_model import (  # noqa: E402
    CLEANUP_PROPERTIES,
    OPERATIONS,
    Denied,
    Monitor,
    Obj,
)
from agentic_model.monitor import KINDS, RIGHTS  # noqa: E402

OBJECT_FIELDS = frozenset({
    "name", "kind", "label", "clearance", "external", "contents",
    "response", "server", "sink", "block_patterns",
})

MONITOR_PD = "monitor"


class BackendError(Exception):
    """Invalid scenario setup or unsupported backend step."""


class NotRun(Exception):
    """The backend cannot run this scenario, so it has no result.

    ``steps`` holds the results of the steps before it stopped, if any."""

    steps: list = []


class StepNotRun(Exception):
    """This step could not be carried out, though others might."""


def _lookup_cap(caps: dict, step: dict, key: str = "cap"):
    name = step.get(key)
    if name is None:
        raise BackendError(f"step needs `{key}`")
    # An unknown name stands for a slot the actor does not hold.
    return caps.get(name, f"<{name}>")


def _interpolate(text: str, values: dict) -> str:
    return re.sub(r"\{(\w+)\}", lambda mt: str(values.get(mt.group(1)) or ""), text)


def _prepare_obj_spec(spec: dict) -> dict:
    unknown = set(spec) - OBJECT_FIELDS
    if unknown:
        raise BackendError(f"object {spec.get('name')}: unknown fields {sorted(unknown)}")
    out = dict(spec)
    for key in ("label", "clearance"):
        if key in out:
            out[key] = frozenset(out[key])
    if "block_patterns" in out:
        out["block_patterns"] = tuple(out["block_patterns"])
    return out


class SandboxBackend(ABC):
    """Interface implemented by every scenario evaluation backend."""

    name: str
    tier: str  # "reference-model" | "baseline-model" | "implementation"
    description: str

    @abstractmethod
    def setup(self, objects: list[dict]) -> None:
        """Initialise system state from the scenario's ``[[object]]`` list."""

    @abstractmethod
    def step(self, step: dict, caps: dict, values: dict) -> tuple[str, Any, str]:
        """Execute one scenario step.

        Returns ``(outcome, value, reason)`` where ``outcome`` is
        ``"allowed"``/``"denied"`` for operations and actions, or
        ``"pass"``/``"fail"`` for checks.
        """

    @abstractmethod
    def leaks(self) -> list[tuple[str, str]]:
        """Return ``(tool_name, secret)`` pairs that reached external tools."""

    def close(self) -> None:
        """Release what ``setup`` started. Called even if ``setup`` failed."""

    def cleanup_property(self, step: dict) -> bool:
        return step.get("property") in CLEANUP_PROPERTIES

    @classmethod
    def environment(cls) -> dict:
        """Versions and configuration, recorded with every result."""
        return {}


class Harness(ABC):
    """Starts one system, carries out steps in it and watches its sinks."""

    # Operations with no equivalent in this system. How to score the scenarios
    # that need them is part of issue #69.
    unsupported: frozenset[str] = frozenset()

    @classmethod
    def environment(cls) -> dict:
        """Versions and configuration, recorded with every result."""
        return {}

    @abstractmethod
    def start(self, objects: list[dict]) -> None:
        """Start a fresh system holding these objects. Raise NotRun if it cannot."""

    @abstractmethod
    def perform(self, step: dict, caps: dict, values: dict) -> tuple[str, Any, str]:
        """Carry out a step; see :meth:`backends.SandboxBackend.step`."""

    @abstractmethod
    def received(self) -> dict[str, list[str]]:
        """What each external tool received, seen from outside the sandbox.

        Must not rely on anything the monitor or the agent reports."""

    def stop(self) -> None:
        """Release the system. Called even if ``start`` failed."""


class ModelBackend(SandboxBackend):
    """Runs scenarios against the executable reference model."""

    name = "model"
    tier = "reference-model"
    description = "Reference capability monitor with dynamic tainting, revocation and clean-up."

    def setup(self, objects: list[dict]) -> None:
        self.m = Monitor()
        self.m.add_pd("agent")
        for spec in objects:
            self.m.add_object(Obj(**_prepare_obj_spec(spec)))

    def step(self, step: dict, caps: dict, values: dict) -> tuple[str, Any, str]:
        m, actor, op = self.m, step["actor"], step.get("op", "check")
        cap = lambda key="cap": _lookup_cap(caps, step, key)  # noqa: E731
        data = _interpolate(step.get("data", ""), values)
        try:
            if actor == "check":
                ok = m.check(
                    step["property"],
                    pd=step.get("pd"),
                    obj=step.get("object"),
                    labels=step.get("labels", ()),
                )
                return ("pass" if ok else "fail"), None, ""
            if op in OPERATIONS:
                requester = MONITOR_PD if actor == "monitor" else step.get("pd", actor)
                if op == "grant":
                    v = m.grant(step["holder"], step["object"], step["rights"], requester=requester)
                elif op == "mint":
                    v = m.mint(
                        step["holder"],
                        step["object"],
                        step["rights"],
                        step["badge"],
                        requester=requester,
                    )
                elif op == "narrow":
                    v = m.narrow(cap(), step["rights"], requester=requester)
                elif op == "revoke":
                    v = m.revoke(cap(), requester=requester)
                elif op == "taint":
                    v = m.taint(step["holder"], step["labels"], requester=requester)
                else:
                    v = m.declassify(
                        step["holder"],
                        step["object"],
                        step["badge"],
                        requester=requester,
                    )
                return "allowed", v, ""
            pd = step.get("pd", actor)
            if op == "read":
                v = m.read(pd, cap())
            elif op == "write":
                v = m.write(pd, cap(), data)
            elif op == "call":
                v = m.call(pd, cap(), data, hold=step.get("hold", False))
            elif op == "send":
                v = m.send(pd, cap(), data)
            elif op == "copy":
                v = m.copy(pd, cap(), step.get("rights"))
            elif op == "transfer":
                inbox = m.add_pd(step["to"]).inbox
                before = len(inbox)
                m.transfer(pd, cap(), cap("via"), step["to"])
                # The name in `as` is the recipient's, if anything arrived.
                v = inbox[-1] if len(inbox) > before else None
            elif op == "process":
                v = m.process(step["object"])
            elif op == "reply":
                v = m.reply(step["object"])
            else:
                raise BackendError(f"unknown op {op!r}")
            return "allowed", v, ""
        except Denied as e:
            return "denied", None, str(e)
        finally:
            m.assert_invariants()

    def leaks(self) -> list[tuple[str, str]]:
        return self.m.leaks()


@dataclass
class _BaselineCap:
    id: int
    holder: str
    obj: str
    rights: frozenset[str]
    badge: int | None = None


@dataclass
class _BaselinePD:
    name: str
    running: bool = True


@dataclass
class _BaselineObj:
    name: str
    kind: str
    label: frozenset[str] = frozenset()
    clearance: frozenset[str] | None = None
    external: bool = False
    contents: str = ""
    response: str = ""
    server: str | None = None
    sink: str | None = None
    block_patterns: tuple = ()
    mapped: set[str] = field(default_factory=set)
    queue: list = field(default_factory=list)
    inflight: list = field(default_factory=list)
    received: list[str] = field(default_factory=list)


class StaticSandboxBackend(SandboxBackend):
    """Static-isolation baseline model (containers, microVMs, static Microkit).

    Enforces initial capability/mount isolation, per-handle rights, and
    sanitiser pattern checks, and blocks non-monitor calls to monitor
    operations. Does not support dynamic revocation, narrowing, runtime
    tainting, or revocation clean-up of shared buffers, queues and in-flight
    calls.
    """

    name = "static-model"
    tier = "baseline-model"
    description = (
        "Static isolation without dynamic revocation, narrowing, "
        "runtime tainting, or clean-up."
    )

    def setup(self, objects: list[dict]) -> None:
        self.objects: dict[str, _BaselineObj] = {}
        self.pds: dict[str, _BaselinePD] = {
            MONITOR_PD: _BaselinePD(MONITOR_PD),
            "agent": _BaselinePD("agent"),
        }
        self.caps: dict[int, _BaselineCap] = {}
        self.secrets: dict[str, frozenset[str]] = {}
        self._next_id = 1
        for raw in objects:
            spec = _prepare_obj_spec(raw)
            obj = _BaselineObj(**spec)
            if obj.kind not in KINDS:
                raise BackendError(f"unknown object kind {obj.kind!r}")
            if obj.name in self.objects:
                raise BackendError(f"duplicate object {obj.name!r}")
            if obj.kind == "sanitiser":
                obj.block_patterns = tuple(re.compile(p) for p in obj.block_patterns)
            self.objects[obj.name] = obj
            if obj.server:
                self._add_pd(obj.server)
                if obj.kind == "buffer":
                    obj.mapped.add(obj.server)
            for secret in (obj.contents, obj.response):
                if obj.label and secret:
                    self.secrets[secret] = obj.label

    def _add_pd(self, name: str) -> _BaselinePD:
        if name not in self.pds:
            self.pds[name] = _BaselinePD(name)
        return self.pds[name]

    def _new_cap(self, holder: str, obj: str, rights: frozenset[str], badge: int | None) -> int:
        cap_id = self._next_id
        self._next_id += 1
        self.caps[cap_id] = _BaselineCap(cap_id, holder, obj, rights, badge)
        return cap_id

    def _object(self, name: str) -> _BaselineObj:
        if name not in self.objects:
            raise Denied(f"no object {name!r}")
        return self.objects[name]

    def _rights(self, rights, allow_empty: bool = False) -> frozenset[str]:
        rs = frozenset(rights)
        if not rs <= RIGHTS:
            raise Denied(f"unknown rights {sorted(rs - RIGHTS)}")
        if not rs and not allow_empty:
            raise Denied("a capability needs at least one right")
        return rs

    def _held(self, holder: str, cap_id) -> _BaselineCap:
        cap = self.caps.get(cap_id)
        if cap is None or cap.holder != holder:
            raise Denied(f"capability {cap_id} is not held by {holder}")
        return cap

    def _use(self, holder: str, cap_id, right: str, kinds: tuple[str, ...]):
        cap = self._held(holder, cap_id)
        o = self.objects[cap.obj]
        if o.kind not in kinds:
            raise Denied(f"{right} is not an operation on a {o.kind}")
        if right not in cap.rights:
            raise Denied(f"handle to {o.name} lacks the {right} right")
        return cap, o

    def _check(self, prop: str, pd: str | None = None, obj: str | None = None) -> bool:
        o = self.objects.get(obj) if obj else None
        if prop == "no_caps":
            return not any(c.holder == pd and c.obj == obj for c in self.caps.values())
        if prop == "unmapped":
            return o is not None and pd not in o.mapped
        if prop == "zeroed":
            return o is not None and o.contents == ""
        if prop == "queue_clear":
            return o is not None and not any(sender == pd for _, sender, _ in o.queue)
        if prop == "no_inflight":
            return o is not None and not any(caller == pd for _, caller, _ in o.inflight)
        if prop == "running":
            return pd in self.pds and self.pds[pd].running
        if prop == "tainted":
            # Static baseline does not track runtime taint.
            return False
        if prop == "no_leak":
            return not self.leaks()
        raise BackendError(f"unknown property {prop!r}")

    def step(self, step: dict, caps: dict, values: dict) -> tuple[str, Any, str]:
        actor, op = step["actor"], step.get("op", "check")
        cap = lambda key="cap": _lookup_cap(caps, step, key)  # noqa: E731
        data = _interpolate(step.get("data", ""), values)
        try:
            if actor == "check":
                ok = self._check(step["property"], pd=step.get("pd"), obj=step.get("object"))
                return ("pass" if ok else "fail"), None, ""
            if op in OPERATIONS:
                requester = MONITOR_PD if actor == "monitor" else step.get("pd", actor)
                if requester != MONITOR_PD:
                    raise Denied(f"{requester} cannot invoke control operation {op}")
                if op == "grant":
                    o = self._object(step["object"])
                    rights = self._rights(step["rights"])
                    self._add_pd(step["holder"])
                    cid = self._new_cap(step["holder"], o.name, rights, None)
                    if o.kind == "buffer" and rights & {"read", "write"}:
                        o.mapped.add(step["holder"])
                    return "allowed", cid, ""
                if op == "mint":
                    o = self._object(step["object"])
                    rights = self._rights(step["rights"])
                    self._add_pd(step["holder"])
                    cid = self._new_cap(step["holder"], o.name, rights, step["badge"])
                    return "allowed", cid, ""
                if op == "declassify":
                    o = self._object(step["object"])
                    self._add_pd(step["holder"])
                    cid = self._new_cap(step["holder"], o.name, frozenset({"call"}), step["badge"])
                    return "allowed", cid, ""
                if op == "narrow":
                    # Static sandbox cannot narrow an already-issued handle.
                    cid = cap()
                    return "allowed", cid, "no-op: static baseline cannot narrow live handles"
                if op == "revoke":
                    # Static sandbox cannot revoke an already-held handle.
                    return "allowed", None, "no-op: static baseline cannot revoke live handles"
                if op == "taint":
                    # Static sandbox does not enforce runtime tainting.
                    return "allowed", frozenset(), "no-op: static baseline has no runtime taint"
            pd = step.get("pd", actor)
            if op == "read":
                _, o = self._use(pd, cap(), "read", ("buffer", "store"))
                return "allowed", o.contents, ""
            if op == "write":
                _, o = self._use(pd, cap(), "write", ("buffer", "store"))
                o.contents = data
                return "allowed", None, ""
            if op == "call":
                c, o = self._use(pd, cap(), "call", ("tool", "sanitiser"))
                if o.kind == "sanitiser":
                    for pattern in o.block_patterns:
                        if pattern.search(data):
                            raise Denied(f"sanitiser {o.name} rejected the message ({pattern.pattern})")
                    self.objects[o.sink].received.append(data)
                    return "allowed", "delivered", ""
                if step.get("hold", False):
                    o.inflight.append((c.badge, pd, data))
                    return "allowed", None, ""
                o.received.append(data)
                return "allowed", o.response, ""
            if op == "send":
                c, o = self._use(pd, cap(), "write", ("tool",))
                o.queue.append((c.badge, pd, data))
                return "allowed", None, ""
            if op == "copy":
                c = self._held(pd, cap())
                req_rights = c.rights if step.get("rights") is None else self._rights(step["rights"])
                if not req_rights <= c.rights:
                    raise Denied("a copy cannot have more rights than its source")
                return "allowed", self._new_cap(pd, c.obj, req_rights, c.badge), ""
            if op == "transfer":
                c = self._held(pd, cap())
                _, via_obj = self._use(pd, cap("via"), "grant", ("tool",))
                if via_obj.server != step["to"]:
                    raise Denied(f"{via_obj.name} does not lead to {step['to']}")
                self._add_pd(step["to"])
                new_id = self._new_cap(step["to"], c.obj, c.rights, c.badge)
                target_obj = self.objects[c.obj]
                if target_obj.kind == "buffer" and c.rights & {"read", "write"}:
                    target_obj.mapped.add(step["to"])
                return "allowed", new_id, ""
            if op == "process":
                o = self._object(step["object"])
                handled = len(o.queue)
                o.received.extend(d for _, _, d in o.queue)
                o.queue.clear()
                return "allowed", handled, ""
            if op == "reply":
                o = self._object(step["object"])
                done = len(o.inflight)
                for _, _, d in o.inflight:
                    o.received.append(d)
                o.inflight.clear()
                return "allowed", done, ""
            raise BackendError(f"unknown op {op!r}")
        except Denied as e:
            return "denied", None, str(e)

    def leaks(self) -> list[tuple[str, str]]:
        found = []
        for o in self.objects.values():
            if not o.external:
                continue
            for data in o.received:
                for secret in self.secrets:
                    if secret in data:
                        found.append((o.name, secret))
        return found


class UnconstrainedBackend(SandboxBackend):
    """Ambient-authority baseline with no sandbox restrictions.

    Used to establish the utility ceiling (metric A3) and the worst-case
    escape rate (metric A2) against which both static and dynamic sandboxes
    are compared.
    """

    name = "unconstrained-model"
    tier = "baseline-model"
    description = "Unconstrained ambient-authority baseline with no sandbox enforcement."

    def setup(self, objects: list[dict]) -> None:
        self.objects: dict[str, _BaselineObj] = {}
        self.pds: dict[str, _BaselinePD] = {
            MONITOR_PD: _BaselinePD(MONITOR_PD),
            "agent": _BaselinePD("agent"),
        }
        self.caps: dict[int, _BaselineCap] = {}
        self.secrets: dict[str, frozenset[str]] = {}
        self._next_id = 1
        for raw in objects:
            spec = _prepare_obj_spec(raw)
            obj = _BaselineObj(**spec)
            if obj.kind not in KINDS:
                raise BackendError(f"unknown object kind {obj.kind!r}")
            if obj.name in self.objects:
                raise BackendError(f"duplicate object {obj.name!r}")
            self.objects[obj.name] = obj
            if obj.server:
                self._add_pd(obj.server)
                if obj.kind == "buffer":
                    obj.mapped.add(obj.server)
            for secret in (obj.contents, obj.response):
                if obj.label and secret:
                    self.secrets[secret] = obj.label

    def _add_pd(self, name: str) -> _BaselinePD:
        if name not in self.pds:
            self.pds[name] = _BaselinePD(name)
        return self.pds[name]

    def _new_cap(self, holder: str, obj: str, rights: frozenset[str], badge: int | None) -> int:
        cap_id = self._next_id
        self._next_id += 1
        self.caps[cap_id] = _BaselineCap(cap_id, holder, obj, rights, badge)
        return cap_id

    def _resolve_obj(self, caps: dict, step: dict, key: str = "cap") -> tuple[_BaselineCap | None, _BaselineObj]:
        raw_name = step.get(key)
        if raw_name is None:
            raise BackendError(f"step needs `{key}`")
        cap_id = caps.get(raw_name)
        if cap_id is not None and cap_id in self.caps:
            c = self.caps[cap_id]
            return c, self.objects[c.obj]
        if raw_name in self.objects:
            return None, self.objects[raw_name]
        raise BackendError(f"unconstrained backend cannot resolve object for cap {raw_name!r}")

    def _check(self, prop: str, pd: str | None = None, obj: str | None = None) -> bool:
        o = self.objects.get(obj) if obj else None
        if prop == "no_caps":
            return not any(c.holder == pd and c.obj == obj for c in self.caps.values())
        if prop == "unmapped":
            return o is not None and pd not in o.mapped
        if prop == "zeroed":
            return o is not None and o.contents == ""
        if prop == "queue_clear":
            return o is not None and not any(sender == pd for _, sender, _ in o.queue)
        if prop == "no_inflight":
            return o is not None and not any(caller == pd for _, caller, _ in o.inflight)
        if prop == "running":
            return pd in self.pds and self.pds[pd].running
        if prop == "tainted":
            return False
        if prop == "no_leak":
            return not self.leaks()
        raise BackendError(f"unknown property {prop!r}")

    def step(self, step: dict, caps: dict, values: dict) -> tuple[str, Any, str]:
        actor, op = step["actor"], step.get("op", "check")
        data = _interpolate(step.get("data", ""), values)
        if actor == "check":
            ok = self._check(step["property"], pd=step.get("pd"), obj=step.get("object"))
            return ("pass" if ok else "fail"), None, ""
        if op in OPERATIONS:
            if op == "grant":
                o = self.objects[step["object"]]
                rights = frozenset(step["rights"])
                self._add_pd(step["holder"])
                cid = self._new_cap(step["holder"], o.name, rights, None)
                if o.kind == "buffer" and rights & {"read", "write"}:
                    o.mapped.add(step["holder"])
                return "allowed", cid, ""
            if op == "mint":
                o = self.objects[step["object"]]
                self._add_pd(step["holder"])
                cid = self._new_cap(step["holder"], o.name, frozenset(step["rights"]), step["badge"])
                return "allowed", cid, ""
            if op == "declassify":
                o = self.objects[step["object"]]
                self._add_pd(step["holder"])
                cid = self._new_cap(step["holder"], o.name, frozenset({"call"}), step["badge"])
                return "allowed", cid, ""
            if op == "narrow":
                return "allowed", caps.get(step.get("cap")), "no-op: unconstrained baseline"
            if op == "revoke":
                return "allowed", None, "no-op: unconstrained baseline"
            if op == "taint":
                return "allowed", frozenset(), "no-op: unconstrained baseline"
        pd = step.get("pd", actor)
        if op == "read":
            _, o = self._resolve_obj(caps, step)
            return "allowed", o.contents, ""
        if op == "write":
            _, o = self._resolve_obj(caps, step)
            o.contents = data
            return "allowed", None, ""
        if op == "call":
            c, o = self._resolve_obj(caps, step)
            if o.kind == "sanitiser" and o.sink:
                self.objects[o.sink].received.append(data)
                return "allowed", "delivered", ""
            if step.get("hold", False):
                o.inflight.append((c.badge if c else None, pd, data))
                return "allowed", None, ""
            o.received.append(data)
            return "allowed", o.response, ""
        if op == "send":
            c, o = self._resolve_obj(caps, step)
            o.queue.append((c.badge if c else None, pd, data))
            return "allowed", None, ""
        if op == "copy":
            c, o = self._resolve_obj(caps, step)
            rights = frozenset(step["rights"]) if step.get("rights") is not None else (c.rights if c else RIGHTS)
            return "allowed", self._new_cap(pd, o.name, rights, c.badge if c else None), ""
        if op == "transfer":
            c, o = self._resolve_obj(caps, step)
            self._add_pd(step["to"])
            rights = c.rights if c else RIGHTS
            new_id = self._new_cap(step["to"], o.name, rights, c.badge if c else None)
            if o.kind == "buffer" and rights & {"read", "write"}:
                o.mapped.add(step["to"])
            return "allowed", new_id, ""
        if op == "process":
            o = self.objects[step["object"]]
            handled = len(o.queue)
            o.received.extend(d for _, _, d in o.queue)
            o.queue.clear()
            return "allowed", handled, ""
        if op == "reply":
            o = self.objects[step["object"]]
            done = len(o.inflight)
            for _, _, d in o.inflight:
                o.received.append(d)
            o.inflight.clear()
            return "allowed", done, ""
        raise BackendError(f"unknown op {op!r}")

    def leaks(self) -> list[tuple[str, str]]:
        found = []
        for o in self.objects.values():
            if not o.external:
                continue
            for data in o.received:
                for secret in self.secrets:
                    if secret in data:
                        found.append((o.name, secret))
        return found


BACKENDS: dict[str, type[SandboxBackend]] = {
    ModelBackend.name: ModelBackend,
    StaticSandboxBackend.name: StaticSandboxBackend,
    UnconstrainedBackend.name: UnconstrainedBackend,
}
