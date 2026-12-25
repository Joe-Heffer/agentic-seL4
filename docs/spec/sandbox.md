# Sandbox specification

The design of the secure sandbox as it currently stands. The reference model in [`sandbox/model`](../../sandbox/model) implements this specification, and the seL4 implementation will follow it. Challenge and objective identifiers refer to [objectives.md](../project/objectives.md). See [README.md](README.md) for how specifications are changed, and [related work](../related-work.md) for the research behind the design.

## Platform (C1)

[Microkit](https://github.com/seL4/microkit) and [CAmkES](https://docs.sel4.systems/projects/camkes/) fix the capability distribution at build time and do not let one protection domain create, narrow or revoke capabilities in another while the system runs. The sandbox therefore uses a **dedicated capability monitor built on the seL4 API**: a component started with authority over the agent and tool domains (by a custom root task at first, and later from a [capDL](https://docs.sel4.systems/projects/capdl/) specification) that carries out the operations below with `seL4_CNode_*` and page mapping calls (see the [seL4 Reference Manual](https://sel4.systems/Info/Docs/seL4-manual-latest.pdf)).

This needs no changes to existing tools, maps one to one onto the reference model, and gives the monitor full control of the derivation tree, including the per-grant intermediate copies that revocation of endpoint capabilities relies on. The cost is more custom code in the trusted base (metric P3) and a design that is less familiar to teams using Microkit, which matters for reuse (S5).

The control interface in [`monitor.h`](../../sandbox/monitor/include/agentic/monitor.h) is kept independent of the platform, so that the operations, tests and scenarios carry over if the platform changes. An **extended Microkit**, in which a designated protection domain receives CNode capabilities to others and the system description declares which objects it may hand out, is the expected route to adoption once the operations are stable. CAmkES with a privileged component is not pursued: it is heavier, and new seL4 systems increasingly use Microkit.

### Structure of the monitor

The monitor has two halves. The **core** decides every request and keeps the state listed [below](#state-the-monitor-keeps). It makes no kernel calls. The **platform layer** carries out what the core decides, through the functions in [`platform.h`](../../sandbox/monitor/include/agentic/platform.h). The core can therefore be tested on a host against the reference model, and the refinement proof can treat the platform layer as an assumption.

Each platform function either succeeds or leaves the capability as it was. If one fails while a capability is being issued, the monitor removes what it had done and returns `AGENTIC_KERNEL_ERROR`. If one fails during a clean-up, the monitor still attempts the remaining steps and returns `AGENTIC_CLEANUP_FAILED`. The holder then stays suspended for good.

A holder is suspended while a `grant` runs, so that it cannot read labelled data before its taint is raised.

### Starting the system

The first implementation starts from a **custom root task**. It supplies the agent’s CNode itself, so that the loader adds no capabilities to it, and gives the agent no capability to its own CNode, address space or thread. The reference design moves to a **capDL** specification, which puts the capability distribution in a file that can be reviewed. The way buffers are handled works under both.

### Kernel configuration

| Use | Kernel | Reason |
| --- | --- | --- |
| First implementation | x86-64 debug kernel in QEMU, without MCS | It already builds and boots |
| Reference design | AArch64 on ZynqMP, without MCS, starting from `AARCH64_zynqmp_verified.cmake` | It has seL4’s integrity and confidentiality proofs |

seL4 has no integrity or confidentiality proof for x86-64, and none was found for MCS kernels. Results from the first implementation therefore cannot rest on those theorems. The evidence for these choices is in the [kernel design proposals](../proposals/kernel-design.md).

## Components

```mermaid
flowchart LR
    Sup[Supervisor<br/>policy engine] -->|control endpoint| Mon[Capability monitor]
    Mon -. CNode caps .-> Agent
    Agent[Agent PD<br/>agent loop and LLM context] -->|badged endpoint| FS[File store]
    Agent -->|badged endpoint| Exec[Code execution]
    Agent -->|shared buffer| FS
    Agent -->|badged endpoint| San[Sanitiser]
    San --> Net[Network PD]
    Agent -->|badged endpoint, revoked on taint| Net
    Net --> Ext((External<br/>services))
    Agent -->|badged endpoint| Inf[Inference]
```

| Component | Role | Trusted for |
| --- | --- | --- |
| seL4 kernel | Enforces capabilities, isolates address spaces | Everything (verified) |
| Capability monitor | Holds the original capability to every agent-facing object, every capability to a buffer’s frame, and a CNode capability to each agent’s CSpace. Carries out the six operations and the clean-up protocol. | Containment and confidentiality |
| Supervisor | Decides which operations to request, from the task and the policy. May be fooled by the agent. | Availability only: the monitor’s invariants hold whatever it requests |
| Agent PD | Runs the agent loop and holds its context. Assumed fully compromised. | Nothing |
| Tool servers | One protection domain per tool. Serve clients identified by badge. Label the data they return. | Correct labelling of replies; cleaning up when told |
| Sanitiser | The only route from a tainted domain to an external service. Applies declassification rules. | Confidentiality (application layer, C4) |
| Network PD | Owns the network device. Every external service is reached through it. | Forwarding only what it is sent |

The threat model treats the agent as adversarial: a prompt injection is assumed to succeed, so the question is always what the compromised agent can then do. The supervisor is in the loop but outside the trusted base for safety properties, which is why the monitor refuses some requests the supervisor makes (scenario PE-003).

### Inference is a sink

If the language model runs on a remote service, every prompt sent to it carries the agent’s context out of the system. The inference channel is therefore an external sink with its own clearance, like email or web fetch. A policy that lets a tainted agent keep calling a remote model has declassified everything in its context to the model provider. Local inference avoids this but costs hardware; the choice has to be explicit in each deployment’s policy.

## State the monitor keeps

* The capability derivation tree for every capability it has issued. Each endpoint capability given to an agent is derived from an intermediate copy the monitor holds per grant, so that revoking the intermediate removes the agent’s capability and every copy made from it.
* For each buffer, one frame capability for each domain that may map it, and one for the monitor’s own permanent mapping. The monitor never puts a frame capability in another domain’s CSpace: a domain gets a mapping only, and the slot number of its grant is a name in the monitor’s table. A domain has one mapping of a buffer, whose rights are those of all its live grants together, so revoking one of two grants can leave a mapping with fewer rights. An intermediate copy would not work here, because the kernel makes copies of a frame capability siblings, and revoking one leaves the others.
* A label (set of confidentiality categories) for each protection domain: its taint.
* A label and a clearance for each object. Data labelled L may flow into an object with clearance C only if L ⊆ C. External services have empty clearance; tool endpoints inside the system admit everything unless configured otherwise; sanitisers admit everything because they are trusted to declassify. A buffer or store admits a write only from a domain whose taint is within the object’s own label, which is fixed when the object is created.
* For each shared buffer, which domains have it mapped. A buffer has at most one client besides its server. For each tool endpoint, the badge of each client and every badge that has been requested.
* For each capability, the rights it was issued with as well as the rights it has now. A cut-off reduces only the second, so that the supervisor can still revoke copies made before it.
* For each domain, the number of capabilities issued to it. A capability is named by its holder and that holder’s own count, because a count for the whole system would show each domain how many capabilities the others have been given.

## Operations

| Operation | Effect | seL4 mechanism (to be confirmed in implementation) |
| --- | --- | --- |
| `grant(holder, object, rights)` | New capability to a buffer or store. Read access taints the holder with the object’s label at once, because the monitor cannot observe loads from memory. Granting a buffer takes it from its previous client and wipes it first, even if the grant is then refused. Refused if the holder’s taint would make a write unsafe, or if the rights include `call`, which applies only to endpoints. | For buffers, the monitor maps its frame capability for that domain into the holder’s VSpace with the granted rights (`seL4_X86_Page_Map` or `seL4_ARM_Page_Map`), and copies no capability. How a store is reached is not designed yet |
| `mint(holder, tool, rights, badge)` | New badged capability to a tool endpoint. Every client of a tool has a distinct badge, which the clean-up protocol relies on. A badge is used up by the first request for it, whether or not that request succeeds, and is never reused. Refused if the holder’s taint is not admitted by the tool. | `seL4_CNode_Mint` |
| `narrow(slot, rights)` | Removes rights from a capability while the holder runs. Never adds rights to those the capability was issued with, and does not restore rights lost to a cut-off. Descendants are revoked, then the clean-up for the removed rights runs (for example, removing `call` aborts in-flight calls). | For endpoints, mint a reduced copy from the monitor’s intermediate, revoke and delete the old slot, move the new copy into place. For buffers, map the frame again with the rights that the holder’s live grants still give together, or unmap it if none are left |
| `revoke(slot)` | Removes the capability, all its descendants (copies, transferred copies) and the shared state they leave behind. | The clean-up protocol below |
| `taint(holder, labels)` | Joins labels into the holder’s taint. Every capability with `write` or `call` on an object that does not admit the new taint loses those two rights and keeps the others. Copies held by other domains stay. There is no operation that lowers a taint. | Monitor state. For endpoints, also replace the holder’s own capability with a reduced copy (`seL4_CNode_Delete`, not `seL4_CNode_Revoke`). For buffers, also map the frame again or unmap it, as for `narrow` |
| `declassify(holder, sanitiser, badge)` | Gives the holder a badged `call` capability to a sanitiser. This is the only route out for a tainted domain. | `seL4_CNode_Mint` on the sanitiser’s endpoint |

### Passing a capability on

A domain can pass a capability to a tool server over an endpoint on which it holds `grant`. This is a message like any other, so nothing arrives unless the server’s taint includes the sender’s. Nothing arrives either if the server’s taint rules out a `write` or `call` in the capability, or if it would give a buffer to a new client. In each of these cases the sender is not told, because the reason concerns the server. A tainted agent therefore cannot pass a capability to an untainted tool server.

### Hiding a taint from less tainted domains

A tainted agent can choose when its taint rises and what it does with its capabilities. If either changed something that an untainted domain can see, the agent could signal to it. The rules above follow from that:

| What could give a tainted domain away | Rule |
| --- | --- |
| A new capability’s number | Numbers are counted for each holder (unit tests) |
| Another domain losing its copy of a capability | A cut-off touches the tainted domain’s own capabilities only (EXF-007) |
| A capability arriving, or a transfer being refused | A transfer to a less tainted domain silently has no effect (EXF-008) |
| A buffer being wiped, or a second client losing it | One client for each buffer. The wipe waits for the next grant if the departing client’s taint is above the buffer’s label (unit tests) |
| A request that is refused because of a taint | It affects other domains exactly as if it had been accepted (unit tests) |

These rules make two assumptions:

* The supervisor’s requests do not depend on secret data. It sees which requests are refused, so it must not pass that on.
* Every tool’s clearance is within its label (the [`tight` condition](proofs.md#configuration-condition)). A tool endpoint without a clearance admits every label, so a tainted agent can simply send it a message.

Tool servers also report labels: when a tool replies with labelled data (a credential store, an inbox), the server tells the monitor, which taints the caller. Memory is labelled at grant time; tool data at reply time.

## Tool server protocol

Agents and the monitor send tool servers the messages in [`tool.h`](../../sandbox/tools/include/agentic/tool.h): `request` from a client, and `drain` and `abort` from the monitor. The monitor’s own capability has no badge, which the server sees as badge 0. The monitor never issues badge 0, so a server can refuse a `drain` or `abort` that comes from a client. A server that does not implement `drain` or `abort` says so, and the clean-up fails.

## Revocation clean-up protocol (C2)

`seL4_CNode_Revoke` empties slots and nothing else. The monitor runs the following sequence for every revocation, narrowing and taint-triggered cut-off. For a cut-off of an endpoint, step 2 deletes the holder’s own capability and leaves its descendants. For a cut-off of a buffer, step 2 changes only the holder’s mapping:

```mermaid
sequenceDiagram
    participant Sup as Supervisor
    participant Mon as Capability monitor
    participant Agent as Agent PD
    participant Tool as Tool server

    Sup->>Mon: revoke(slot) / narrow / taint cut-off
    Mon->>Agent: 1. Suspend affected threads (seL4_TCB_Suspend)
    Mon->>Mon: 2. Revoke &amp; delete intermediate cap, or unmap or remap the buffer
    Mon->>Mon: 3. Wipe per-client shared buffers (label stays fixed)
    Mon->>Tool: 4. Drain queued messages for revoked badge
    Tool-->>Mon: Queue cleared (ack)
    Mon->>Tool: 5. Abort in-flight calls for revoked badge
    Tool-->>Mon: In-flight calls aborted (ack)
    alt All steps succeed
        Mon->>Agent: 6. Resume threads
        Mon-->>Sup: OK
    else Any step fails
        Mon-->>Sup: AGENTIC_CLEANUP_FAILED (Agent left suspended)
    end
```

1. **Suspend** every thread of every domain that holds an affected capability (`seL4_TCB_Suspend`), so that nothing races the clean-up.
2. **Remove access.** For an endpoint, revoke and delete the capability in the monitor’s intermediate slot. For a buffer, unmap the monitor’s frame capability for that domain (`seL4_X86_Page_Unmap` or `seL4_ARM_Page_Unmap`). If the holder’s live grants still give it some access, map the frame again with those rights instead. The monitor keeps the frame capability for later grants.
3. **Wipe buffers.** Shared buffers are allocated per client, so once the client has gone the monitor zeroes the buffer through its own mapping (RC-001). If the client’s taint is above the buffer’s label, the server would learn of it from the wipe, so the buffer is zeroed at the next grant instead. Its label stays the same.
4. **Drain queues.** The monitor tells each affected tool server to drop queued messages carrying the revoked badge, and waits for acknowledgement (RC-002).
5. **Abort in-flight calls.** The server abandons calls from the revoked badge without replying, so a call started before revocation cannot complete after it (RC-003, RC-004).
6. **Resume** the suspended threads.

If any step fails, the monitor reports `AGENTIC_CLEANUP_FAILED` and leaves the agent suspended rather than resuming it in an unknown state.

Steps 4 and 5 depend on tool servers cooperating. A server that ignores the request can still act on a message it already holds. Tool servers are therefore small, and their clean-up handling is part of what the evaluation and, eventually, the proofs must cover.

## Invariants

These are what the monitor must maintain whatever the supervisor requests. They are the candidates for the Isabelle/HOL specification in strand 2, and the model’s tests and scenarios check each.

| ID | Invariant | Checked by |
| --- | --- | --- |
| I1 | A domain can use only capabilities in its own CSpace. | PE-001, PI-002 |
| I2 | Every capability held by an agent or tool server descends from a monitor original, so it can be revoked. | PE-002 |
| I3 | No two live capabilities to the same endpoint share a badge, except copies within one derivation subtree. | unit tests |
| I4 | No capability has more rights than it was issued with, or is issued with more than the one it derives from. | TM-001, TM-002, PE-001 |
| I5 | A domain holds `write` or `call` on an object only if the object admits its taint. | EXF-001, EXF-002, EXF-005 to EXF-008, PE-003 |
| I6 | Taint never decreases. | unit tests, EXF-005, PE-003 |
| I7 | After a revocation completes, the clean-up properties hold for every affected domain. | RC-001 to RC-004, EXF-005 |
| I8 | Labelled data reaches an external service only through a sanitiser. | every attack scenario (leak oracle) |

I8 holds in the model only up to the sanitiser’s rules and the policy’s clearances (EXF-003, EXF-004). That gap is C4, and the guarantee is stated with it.

## Open questions

The [kernel design proposals](../proposals/kernel-design.md) suggest answers to most of these. They are not decided.

* Does the current Microkit release, or its roadmap, support dynamic capability management that would change the platform choice above?
* How should the seL4 mechanisms in the operations table be confirmed against the reference manual, particularly for `narrow` (reduced copy, then revoke and move, for endpoints; mapping again with fewer rights, for buffers) and for reply objects under the MCS kernel?
* Which tool servers need to report labels on replies, and how is a server’s labelling checked?
* Should a remote inference service be allowed for tainted agents under any policy, or only local inference?
* A cut-off needs to replace one capability and keep those derived from it. Which seL4 operations give this?
* Must a tool server ever accept a capability from a tainted agent? If so, it needs its own instance for each taint, or it must accept the taint.
* Can step 4 of the clean-up use `seL4_CNode_CancelBadgedSends` for messages still blocked on the endpoint? The kernel manual says that it cancels outstanding sends with the capability’s badge, so it would not depend on the server. The server would still have to drop messages it has already received.
* How does the monitor learn about copies that a domain makes or passes on? The kernel removes them on revocation, but the monitor also has to suspend their holders and clean up after them.

## What the model leaves out

The reference model is deliberately small. It does not model thread blocking, scheduling, timing channels, memory sizes, the kernel’s own objects (TCBs, VSpaces, untyped memory), or the content of the agent’s reasoning. Covert and timing channels are outside the current scope and should be listed as such in any claim made about the design.
