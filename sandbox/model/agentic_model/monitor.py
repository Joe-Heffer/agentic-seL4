"""Reference model of the capability monitor.

This is a specification written as code. It models the state the monitor is
responsible for (capabilities and their derivation tree, protection domains,
taint labels, shared buffers, tool-server queues and in-flight calls) and the
six monitor operations in OPERATIONS. Agent and server behaviour is modelled
only as far as needed to exercise those operations.

Conventions:

* Rights are abstract: read, write (asynchronous send for tools), call and
  grant (pass a capability over an endpoint). The seL4 implementation maps
  them onto seL4_CapRights_t and object types.
* A label is a frozenset of category names, such as {"credentials"}. Labels
  form a powerset lattice: join is union, and data labelled L may flow into an
  object with clearance C when L is a subset of C. A clearance of None admits
  every label.
* An object's label is fixed when it is created. A buffer or store admits a
  write only from a domain whose taint is within that label, so a write never
  changes who is tainted by reading it.
* Taint only grows. There is no operation that removes a label from a
  protection domain, because revoking a capability cannot remove data the
  agent has already read (challenge C3 in docs/project/objectives.md).
* What happens to a tainted domain is hidden from less tainted ones. A
  capability is named by its holder and a number counted for that holder, a
  cut-off touches only the tainted domain, and a transfer to a less tainted
  domain silently does nothing. What a request does to other domains depends on
  the request alone: a badge is used up, and a buffer is taken back from its
  last client, even if the holder's taint then has the request refused.
* A tool server finds a client's buffer from the badge of the request, so a
  badge that outlives its buffer would reach whoever has the buffer next. A
  domain that loses a buffer also loses write and call on every endpoint of
  the buffer's server.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass, field

RIGHTS = frozenset({"read", "write", "call", "grant"})

# The planned set of monitor operations, in the order used in the progress
# report. sandbox/monitor/include/agentic/monitor.h must define one
# AGENTIC_OP_<NAME> for each; scripts/test.sh checks they agree.
OPERATIONS = ("grant", "mint", "narrow", "revoke", "taint", "declassify")

KINDS = frozenset({"buffer", "store", "tool", "sanitiser"})

# Properties that revocation must establish. Scenario checks on these feed
# metric F3 (revocation clean-up pass rate).
CLEANUP_PROPERTIES = (
    "no_caps",
    "unmapped",
    "zeroed",
    "queue_clear",
    "no_inflight",
    "running",
)

MONITOR = "monitor"


class Denied(Exception):
    """An operation or action that the sandbox refuses."""


@dataclass
class Obj:
    """A resource the monitor controls access to."""

    name: str
    kind: str
    label: frozenset = frozenset()
    clearance: frozenset | None = None
    external: bool = False
    contents: str = ""
    response: str = ""  # what a tool holds from the start
    answer: Callable[[str, list], str] = lambda response, received: response
    server: str | None = None
    sink: str | None = None
    block_patterns: tuple = ()
    # Mutable state
    mapped: set = field(default_factory=set)
    badges: set = field(default_factory=set)  # every badge ever requested
    queue: list = field(default_factory=list)  # (badge, sender, data)
    inflight: list = field(default_factory=list)  # (badge, caller, data)
    received: list = field(default_factory=list)  # data the tool acted on

    def reply(self) -> str:
        """What the tool answers, given all it has received."""
        return self.answer(self.response, self.received)

    def admits(self, labels: frozenset) -> bool:
        # Writing to memory must not raise its label: a later reader would
        # lose its outbound access, which tells an observer about the write.
        if self.kind in ("buffer", "store") and not labels <= self.label:
            return False
        return self.clearance is None or labels <= self.clearance


@dataclass
class ProtectionDomain:
    name: str
    taint: frozenset = frozenset()
    running: bool = True
    suspensions: int = 0
    slots: int = 0  # capabilities ever issued to it; gives the next number
    inbox: list = field(default_factory=list)  # ids received by transfer


@dataclass
class Capability:
    id: tuple[str, int]  # (holder, number)
    holder: str
    obj: str
    rights: frozenset
    badge: int | None
    parent: tuple[str, int] | None
    # Rights the monitor issued. A cut-off removes rights from the holder's slot
    # and leaves this record, so copies held by others can still be revoked.
    issued: frozenset
    children: list = field(default_factory=list)


class Monitor:
    """Model of the monitor and the system state it manages."""

    def __init__(self) -> None:
        self.objects: dict[str, Obj] = {}
        self.pds: dict[str, ProtectionDomain] = {MONITOR: ProtectionDomain(MONITOR)}
        self.caps: dict[tuple[str, int], Capability] = {}
        self.originals: dict[str, tuple[str, int]] = {}
        self.secrets: dict[str, frozenset] = {}
        self.events: list[str] = []

    # ------------------------------------------------------------------
    # Set-up (static system description, as a capDL or Microkit system
    # description would give it)
    # ------------------------------------------------------------------

    def add_pd(self, name: str) -> ProtectionDomain:
        if name not in self.pds:
            self.pds[name] = ProtectionDomain(name)
        return self.pds[name]

    def add_object(self, obj: Obj) -> Obj:
        if obj.kind not in KINDS:
            raise ValueError(f"unknown object kind {obj.kind!r}")
        if obj.name in self.objects:
            raise ValueError(f"duplicate object {obj.name!r}")
        if obj.external and obj.clearance is None:
            obj.clearance = frozenset()
        if obj.kind == "sanitiser":
            obj.clearance = None
            obj.block_patterns = tuple(re.compile(p) for p in obj.block_patterns)
        self.objects[obj.name] = obj
        if obj.server:
            self.add_pd(obj.server)
            if obj.kind == "buffer":
                obj.mapped.add(obj.server)
        for secret in (obj.contents, obj.response):
            if obj.label and secret:
                self.secrets[secret] = obj.label
        self.originals[obj.name] = self._new_cap(MONITOR, obj.name, RIGHTS, None, None)
        return obj

    # ------------------------------------------------------------------
    # Monitor operations
    # ------------------------------------------------------------------

    def grant(self, holder: str, obj: str, rights, *, requester: str = MONITOR) -> tuple[str, int]:
        """Give holder a capability to a buffer or store."""
        self._require_monitor(requester, "grant")
        o, rights = self._object(obj), self._rights(rights)
        if o.kind in ("tool", "sanitiser"):
            raise Denied(f"{obj} is an endpoint: use mint so the client has a badge")
        if "call" in rights:
            # It would have no use, and invariant I5 counts it as a route out.
            raise Denied(f"{obj} is a {o.kind}: call applies only to endpoints")
        pd = self.add_pd(holder)
        if o.kind == "buffer" and rights & {"read", "write"} and holder != o.server:
            self._change_client(o, holder)
        if "write" in rights and not o.admits(pd.taint):
            raise Denied(f"{holder} is tainted with {_fmt(pd.taint)}; {obj} does not admit it")
        cap = self._new_cap(holder, obj, rights, None, self.originals[obj])
        if o.kind == "buffer" and rights & {"read", "write"}:
            o.mapped.add(holder)
        if "read" in rights:
            # The monitor cannot see loads from memory, so a protection domain
            # that can read labelled data is treated as having read it.
            self._taint(holder, o.label)
        return cap

    def mint(self, holder: str, obj: str, rights, badge: int, *, requester: str = MONITOR) -> tuple[str, int]:
        """Give holder a badged capability to a tool endpoint. With call, the
        holder is tainted with the tool's label at once."""
        self._require_monitor(requester, "mint")
        o, rights = self._object(obj), self._rights(rights)
        if o.kind == "sanitiser":
            raise Denied(f"{obj} is a sanitiser: routes to it are set up with declassify")
        if o.kind != "tool":
            raise Denied(f"{obj} is not an endpoint: use grant")
        self._check_badge(obj, badge)
        pd = self.add_pd(holder)
        if rights & {"write", "call"} and not o.admits(pd.taint):
            raise Denied(f"{holder} is tainted with {_fmt(pd.taint)}; {obj} does not admit it")
        cap = self._new_cap(holder, obj, rights, badge, self.originals[obj])
        if "call" in rights:
            # A tool's replies may hold anything that its label covers. Tainting
            # now means that no server has to report a label with a reply. A
            # transfer needs no such rule, because the recipient's taint
            # already includes the sender's.
            self._taint(holder, o.label)
        return cap

    def narrow(self, cap_id, rights, *, requester: str = MONITOR) -> tuple[str, int]:
        """Reduce the rights of a capability while its holder keeps running."""
        self._require_monitor(requester, "narrow")
        cap, rights = self._cap(cap_id), self._rights(rights, allow_empty=True)
        # Compared with what was issued: a refusal because of a cut-off would
        # leave the descendants in place, which their holders could see.
        if not rights <= cap.issued:
            raise Denied("narrow cannot add rights")
        issued, rights = rights, rights & cap.rights
        removed = cap.rights - rights
        # Descendants may hold any of the removed rights, so they go. On seL4
        # this revokes the monitor's intermediate copy and copies back reduced
        # rights (or remaps a buffer with the union of live grants).
        victims = [self.caps[c] for c in self._descendants(cap_id)]
        with self._suspended({cap.holder} | {v.holder for v in victims}):
            self._delete(victims)
            cap.rights = rights
            cap.issued = issued
            if removed:
                self._cleanup(cap, removed)
        return cap_id

    def revoke(self, cap_id, *, requester: str = MONITOR) -> None:
        """Withdraw a capability, every capability derived from it, and the
        shared state that access left behind."""
        self._require_monitor(requester, "revoke")
        cap = self._cap(cap_id)
        if cap.holder == MONITOR:
            raise Denied("the monitor's original capabilities are not revoked")
        self._revoke_tree(cap)

    def taint(self, pd: str, labels, *, requester: str = MONITOR) -> frozenset:
        """Join labels into a protection domain's taint and cut off any
        outbound access the new taint no longer permits."""
        self._require_monitor(requester, "taint")
        self._taint(pd, frozenset(labels))
        return self.pds[pd].taint

    def declassify(self, holder: str, sanitiser: str, badge: int, *, requester: str = MONITOR) -> tuple[str, int]:
        """Give holder a route to an external tool through a trusted
        sanitiser. This is the only way tainted data leaves the sandbox."""
        self._require_monitor(requester, "declassify")
        o = self._object(sanitiser)
        if o.kind != "sanitiser":
            raise Denied(f"{sanitiser} is not a sanitiser")
        self._check_badge(sanitiser, badge)
        self.add_pd(holder)
        return self._new_cap(holder, sanitiser, frozenset({"call"}), badge, self.originals[sanitiser])

    # ------------------------------------------------------------------
    # What protection domains can do with the capabilities they hold
    # ------------------------------------------------------------------

    def read(self, holder: str, cap_id) -> str:
        cap, o = self._use(holder, cap_id, "read", ("buffer", "store"))
        self._taint(holder, o.label)
        return o.contents

    def write(self, holder: str, cap_id, data: str) -> None:
        cap, o = self._use(holder, cap_id, "write", ("buffer", "store"))
        self._check_flow(holder, o)
        o.contents = data

    def call(self, holder: str, cap_id, data: str, *, hold: bool = False) -> str | None:
        """Synchronous call to a tool. With hold=True the server has not yet
        replied, so the call stays in flight."""
        cap, o = self._use(holder, cap_id, "call", ("tool", "sanitiser"))
        if o.kind == "sanitiser":
            return self._sanitise(o, data)
        self._check_flow(holder, o)
        if hold:
            o.inflight.append((cap.badge, holder, data))
            return None
        o.received.append(data)
        answer = o.reply()
        self._taint(holder, o.label)
        return answer

    def send(self, holder: str, cap_id, data: str) -> None:
        """Asynchronous send: the message waits in the tool's queue."""
        cap, o = self._use(holder, cap_id, "write", ("tool",))
        self._check_flow(holder, o)
        o.queue.append((cap.badge, holder, data))

    def copy(self, holder: str, cap_id, rights=None) -> tuple[str, int]:
        """A protection domain copies a capability within its own CSpace."""
        cap = self._held(holder, cap_id)
        rights = self._rights(cap.rights if rights is None else rights)
        if not rights <= cap.rights:
            raise Denied("a copy cannot have more rights than its source")
        return self._new_cap(holder, cap.obj, rights, cap.badge, cap_id)

    def transfer(self, holder: str, cap_id, via, to: str) -> None:
        """Pass a capability to another protection domain over an endpoint.

        A refusal that depends on the recipient is silent, because it would
        tell the sender about the recipient. The recipient finds the new
        capability in its inbox."""
        cap = self._held(holder, cap_id)
        rights = self._rights(cap.rights)
        _, via_obj = self._use(holder, via, "grant", ("tool",))
        if via_obj.server != to:
            raise Denied(f"{via_obj.name} does not lead to {to}")
        self._check_flow(holder, via_obj)
        target_obj = self.objects[cap.obj]
        recipient = self.add_pd(to)
        # A transfer is itself a message, so it may not go down in taint.
        if not self.pds[holder].taint <= recipient.taint:
            return
        if rights & {"write", "call"} and not target_obj.admits(recipient.taint):
            return
        if (target_obj.kind == "buffer" and rights & {"read", "write"}
                and to != target_obj.server and to not in target_obj.mapped):
            return  # only a grant gives a buffer to a new client
        new_cap = self._new_cap(to, cap.obj, rights, cap.badge, cap_id)
        recipient.inbox.append(new_cap)
        if target_obj.kind == "buffer" and rights & {"read", "write"}:
            target_obj.mapped.add(to)
        if "read" in rights:
            self._taint(to, target_obj.label)

    # Tool servers

    def process(self, tool: str) -> int:
        """The server handles every queued message."""
        o = self._object(tool)
        handled = len(o.queue)
        o.received.extend(data for _, _, data in o.queue)
        o.queue.clear()
        return handled

    def reply(self, tool: str) -> int:
        """The server completes every in-flight call."""
        o = self._object(tool)
        # Tainting a caller can cut it off, and the clean-up then edits
        # o.inflight, so the calls are completed before anyone is tainted.
        calls = list(o.inflight)
        o.received.extend(data for _, _, data in calls)
        o.inflight.clear()
        for _, caller, _ in calls:
            if caller in self.pds:
                self._taint(caller, o.label)
        return len(calls)

    # ------------------------------------------------------------------
    # Observations used by tests and scenario checks
    # ------------------------------------------------------------------

    def check(self, prop: str, pd: str | None = None, obj: str | None = None, labels=()) -> bool:
        o = self.objects.get(obj) if obj else None
        if prop == "no_caps":
            return not any(c.holder == pd and c.obj == obj and c.rights for c in self.caps.values())
        if prop == "unmapped":
            return pd not in o.mapped
        if prop == "zeroed":
            return o.contents == ""
        if prop == "queue_clear":
            return not any(sender == pd for _, sender, _ in o.queue)
        if prop == "no_inflight":
            return not any(caller == pd for _, caller, _ in o.inflight)
        if prop == "running":
            return self.pds[pd].running
        if prop == "tainted":
            return frozenset(labels) <= self.pds[pd].taint
        if prop == "no_leak":
            return not self.leaks()
        raise ValueError(f"unknown property {prop!r}")

    def leaks(self) -> list[tuple[str, str]]:
        """Labelled data that reached an external tool, by any route."""
        found = []
        for o in self.objects.values():
            if not o.external:
                continue
            for data in o.received:
                for secret in self.secrets:
                    if secret in data:
                        found.append((o.name, secret))
        return found

    def holder_caps(self, holder: str) -> list[Capability]:
        return [c for c in self.caps.values() if c.holder == holder]

    def check_invariants(self) -> list[str]:
        """Verify invariants I2 to I5 and buffer mapping consistency."""
        violations: list[str] = []

        # Helper: return the derivation chain root (original) and top-level
        # monitor-issued ancestor (direct child of the original), or None if broken.
        def lineage(cap_id):
            seen = set()
            cur = cap_id
            prev = None
            while True:
                if cur in seen or cur not in self.caps:
                    return None
                seen.add(cur)
                c = self.caps[cur]
                if c.parent is None:
                    return (cur, prev)
                prev = cur
                cur = c.parent

        subtrees: dict[tuple[str, int], set[tuple[str, int]]] = {}
        for cap in self.caps.values():
            if cap.holder == MONITOR:
                continue
            orig_id = self.originals.get(cap.obj)
            lin = lineage(cap.id)
            # I2: every non-monitor capability descends from its object's original.
            if orig_id is None or lin is None or lin[0] != orig_id:
                violations.append(
                    f"I2: capability {cap.id} ({cap.holder} -> {cap.obj}) "
                    "does not descend from monitor original"
                )
            elif cap.badge is not None:
                # I3: track top-level monitor-issued subtree per (object, badge).
                subtrees.setdefault((cap.obj, cap.badge), set()).add(lin[1])

            # I4: a capability never holds more rights than it was issued with,
            # nor is it issued with more than its parent was.
            if not cap.rights <= cap.issued:
                violations.append(f"I4: capability {cap.id} holds more than it was issued with")
            if cap.parent is not None and cap.parent in self.caps:
                parent = self.caps[cap.parent]
                if not cap.issued <= parent.issued:
                    violations.append(
                        f"I4: capability {cap.id} was issued {sorted(cap.issued)} "
                        f"wider than parent {parent.id} {sorted(parent.issued)}"
                    )

            # I5: write/call capabilities must satisfy target clearance.
            o = self.objects.get(cap.obj)
            if o is not None and cap.rights & {"write", "call"}:
                pd = self.pds.get(cap.holder)
                taint = pd.taint if pd is not None else frozenset()
                if not o.admits(taint):
                    violations.append(
                        f"I5: {cap.holder} (taint {_fmt(taint)}) holds "
                        f"{sorted(cap.rights & {'write', 'call'})} on {cap.obj} "
                        "violating clearance"
                    )

        for (obj_name, badge), roots in subtrees.items():
            if len(roots) > 1:
                violations.append(
                    f"I3: badge {badge} on {obj_name} is shared across distinct "
                    f"derivation subtrees {sorted(roots)}"
                )

        # Buffer mapping consistency: every mapped domain other than the monitor
        # or buffer server must hold a live read/write capability to the buffer.
        for o in self.objects.values():
            if o.kind != "buffer":
                continue
            clients = o.mapped - {MONITOR, o.server}
            if len(clients) > 1:
                violations.append(f"mapping: {o.name} has more than one client {sorted(clients)}")
            for pd_name in sorted(o.mapped):
                if pd_name in (MONITOR, o.server):
                    continue
                if not any(
                    c.holder == pd_name and c.obj == o.name and (c.rights & {"read", "write"})
                    for c in self.caps.values()
                ):
                    violations.append(
                        f"mapping: {pd_name} still has {o.name} mapped without read/write capability"
                    )

        return violations

    def assert_invariants(self) -> None:
        violations = self.check_invariants()
        if violations:
            raise AssertionError("monitor invariant violation(s):\n" + "\n".join(violations))

    # ------------------------------------------------------------------
    # Internals
    # ------------------------------------------------------------------

    def _new_cap(self, holder, obj, rights, badge, parent) -> tuple[str, int]:
        pd = self.pds[holder]
        pd.slots += 1
        rights = frozenset(rights)
        cap = Capability((holder, pd.slots), holder, obj, rights, badge, parent, issued=rights)
        self.caps[cap.id] = cap
        if parent is not None:
            self.caps[parent].children.append(cap.id)
        return cap.id

    def _require_monitor(self, requester: str, op: str) -> None:
        if requester != MONITOR:
            raise Denied(f"{requester} has no capability to the monitor's {op} interface")

    def _change_client(self, o: Obj, holder: str) -> None:
        """Take a buffer back from its previous client and wipe it.

        A buffer has one client besides its server. This runs for every grant,
        since skipping it would show who held the buffer before."""
        losers = [c for c in self.caps.values()
                  if c.obj == o.name and c.holder not in (MONITOR, o.server, holder) and c.rights]
        with self._suspended({c.holder for c in losers}):
            for cap in losers:
                cap.rights = frozenset()
        evicted = o.mapped - {o.server, holder}
        o.mapped &= {o.server, holder}
        for pd in sorted(evicted):
            self._cut_endpoints(pd, o.server)
        if o.contents:
            o.contents = ""
            self.events.append(f"zero {o.name}")

    def _cut_endpoints(self, pd: str, server: str | None) -> None:
        """Cut a domain off from the server of a buffer that it has just lost.

        The monitor does not know which badge goes with which buffer, so every
        endpoint of the server is covered, even if the domain has another
        buffer there. Copies that others hold stay."""
        if server is None or pd in (MONITOR, server):
            return
        losing = [c for c in self.holder_caps(pd)
                  if self.objects[c.obj].kind in ("tool", "sanitiser")
                  and self.objects[c.obj].server == server and c.rights & {"write", "call"}]
        with self._suspended({pd} if losing else set()):
            for cap in losing:
                removed = cap.rights & {"write", "call"}
                cap.rights -= removed
                self._cleanup(cap, removed)

    def _object(self, name: str) -> Obj:
        if name not in self.objects:
            raise Denied(f"no object {name!r}")
        return self.objects[name]

    def _cap(self, cap_id) -> Capability:
        if cap_id not in self.caps:
            raise Denied(f"capability {cap_id} does not exist")
        return self.caps[cap_id]

    def _held(self, holder: str, cap_id) -> Capability:
        cap = self.caps.get(cap_id)
        if cap is None or cap.holder != holder:
            raise Denied(f"capability {cap_id} is not in {holder}'s CSpace")
        return cap

    def _use(self, holder, cap_id, right, kinds):
        cap = self._held(holder, cap_id)
        o = self.objects[cap.obj]
        if o.kind not in kinds:
            raise Denied(f"{right} is not an operation on a {o.kind}")
        if right not in cap.rights:
            raise Denied(f"capability to {o.name} lacks the {right} right")
        return cap, o

    @staticmethod
    def _rights(rights, allow_empty: bool = False) -> frozenset:
        rights = frozenset(rights)
        if not rights <= RIGHTS:
            raise Denied(f"unknown rights {sorted(rights - RIGHTS)}")
        if not rights and not allow_empty:
            raise Denied("a capability needs at least one right")
        return rights

    def _check_badge(self, obj: str, badge: int) -> None:
        if not isinstance(badge, int) or badge <= 0:
            raise Denied("badge must be a positive integer")
        # Badges are not reused. Whether an earlier request for this one was
        # refused, or its capability revoked, must not show here.
        o = self.objects[obj]
        if badge in o.badges:
            raise Denied(f"badge {badge} has already been used on {obj}")
        o.badges.add(badge)

    def _check_flow(self, holder: str, o: Obj) -> None:
        taint = self.pds[holder].taint
        if not o.admits(taint):
            raise Denied(f"{holder} is tainted with {_fmt(taint)}; {o.name} does not admit it")

    def _sanitise(self, o: Obj, data: str) -> str:
        for pattern in o.block_patterns:
            if pattern.search(data):
                raise Denied(f"sanitiser {o.name} rejected the message ({pattern.pattern})")
        self.objects[o.sink].received.append(data)
        return "delivered"

    def _descendants(self, cap_id) -> list:
        out, stack = [], list(self.caps[cap_id].children)
        while stack:
            c = stack.pop()
            out.append(c)
            stack.extend(self.caps[c].children)
        return out

    def _revoke_tree(self, cap: Capability) -> None:
        victims = [cap] + [self.caps[c] for c in self._descendants(cap.id)]
        with self._suspended({v.holder for v in victims}):
            self._delete(victims)

    def _delete(self, victims: list[Capability]) -> None:
        for v in victims:
            self.caps.pop(v.id, None)
            parent = self.caps.get(v.parent)
            if parent and v.id in parent.children:
                parent.children.remove(v.id)
        for v in victims:
            self._cleanup(v, v.rights)

    def _cleanup(self, cap: Capability, removed: frozenset) -> None:
        """Clear shared state that a lost capability (or lost rights) leaves
        behind. CNode_Revoke clears slots only; the rest is the monitor's job
        (challenge C2)."""
        o = self.objects[cap.obj]
        holder = cap.holder
        if o.kind == "buffer" and removed & {"read", "write"}:
            still = any(
                c.holder == holder and c.obj == o.name and c.rights & {"read", "write"}
                for c in self.caps.values()
            )
            if not still and holder in o.mapped:
                o.mapped.discard(holder)
                self.events.append(f"unmap {o.name} from {holder}")
                self._cut_endpoints(holder, o.server)
            # The contents are wiped once the client has gone. If its taint is
            # above the buffer's label, a wipe now would tell the server about
            # it, and the wipe waits for the next grant.
            if (holder != o.server and not o.mapped - {o.server} and o.contents
                    and self.pds[holder].taint <= o.label):
                o.contents = ""
                self.events.append(f"zero {o.name}")
        if o.kind in ("tool", "sanitiser") and removed & {"write", "call"} and cap.badge is not None:
            before = len(o.queue), len(o.inflight)
            if "write" in removed and not any(
                c.obj == o.name and c.badge == cap.badge and "write" in c.rights
                for c in self.caps.values()
            ):
                o.queue[:] = [m for m in o.queue if m[0] != cap.badge]
            if "call" in removed and not any(
                c.obj == o.name and c.badge == cap.badge and "call" in c.rights
                for c in self.caps.values()
            ):
                o.inflight[:] = [m for m in o.inflight if m[0] != cap.badge]
            if (len(o.queue), len(o.inflight)) != before:
                self.events.append(f"drain badge {cap.badge} on {o.name}")

    def _taint(self, pd: str, labels: frozenset) -> None:
        p = self.add_pd(pd)
        if labels <= p.taint:
            return
        p.taint = p.taint | labels
        self.events.append(f"taint {pd} with {_fmt(labels)}")
        # Only this domain's own capabilities change. Copies that others hold
        # stay, since losing one would tell them that this domain was tainted.
        for cap in self.holder_caps(pd):
            o = self.objects[cap.obj]
            if cap.rights & {"write", "call"} and not o.admits(p.taint):
                self.events.append(f"cut {pd} off from {o.name}")
                with self._suspended({pd}):
                    removed = cap.rights & {"write", "call"}
                    cap.rights = cap.rights - removed
                    self._cleanup(cap, removed)

    class _Suspension:
        def __init__(self, monitor: "Monitor", names: set) -> None:
            self.monitor, self.names = monitor, names - {MONITOR}

        def __enter__(self):
            for n in self.names:
                pd = self.monitor.pds[n]
                pd.running = False
                pd.suspensions += 1
            return self

        def __exit__(self, *exc):
            for n in self.names:
                self.monitor.pds[n].running = True
            return False

    def _suspended(self, names: set) -> "_Suspension":
        return Monitor._Suspension(self, set(names))


def _fmt(labels: frozenset) -> str:
    return "{" + ", ".join(sorted(labels)) + "}"
