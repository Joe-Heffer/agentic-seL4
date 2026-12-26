# Sandbox specification

The design of the secure sandbox as it currently stands. The reference model in [`sandbox/model`](../../sandbox/model) implements this specification, and the seL4 implementation will follow it. Challenge and objective identifiers refer to [objectives.md](../project/objectives.md). See [README.md](README.md) for how specifications are changed, and [related work](../related-work.md) for the research behind the design.

## Platform (C1)

[Microkit](https://github.com/seL4/microkit) and [CAmkES](https://docs.sel4.systems/projects/camkes/) fix the capability distribution at build time and do not let one protection domain create, narrow or revoke capabilities in another while the system runs. Microkit 2.4.0 can give a domain capabilities to another domain’s thread, scheduling context and address space, but none to a CNode, endpoint or frame. Its [roadmap](https://github.com/seL4/docs/blob/master/projects/microkit/roadmap.md) plans domains that are loaded at run time, from resources that are still fixed at build time. The sandbox therefore uses a **dedicated capability monitor built on the seL4 API**: a component started with authority over the agent and tool domains (by a custom root task at first, and later from a [capDL](https://docs.sel4.systems/projects/capdl/) specification) that carries out the operations below with `seL4_CNode_*` and page mapping calls (see the [seL4 Reference Manual](https://sel4.systems/Info/Docs/seL4-manual-latest.pdf)).

This needs no changes to existing tools, maps one to one onto the reference model, and gives the monitor full control of the derivation tree, including the per-grant intermediate copies that revocation of endpoint capabilities relies on. The cost is more custom code in the trusted base (metric P3) and a design that is less familiar to teams using Microkit, which matters for reuse (S5).

The control interface in [`monitor.h`](../../sandbox/monitor/include/agentic/monitor.h) is kept independent of the platform, so that the operations, tests and scenarios carry over if the platform changes. An **extended Microkit**, in which a designated protection domain receives CNode capabilities to others and the system description declares which objects it may hand out, is the expected route to adoption once the operations are stable. The platform choice should be looked at again if a Microkit release offers frame and endpoint capabilities to a domain. CAmkES with a privileged component is not pursued: it is heavier, and new seL4 systems increasingly use Microkit.

### Structure of the monitor

The monitor has two halves. The **core** decides every request and keeps the state listed [below](#state-the-monitor-keeps). It makes no kernel calls. The **platform layer** carries out what the core decides, through the functions in [`platform.h`](../../sandbox/monitor/include/agentic/platform.h). The core can therefore be tested on a host against the reference model, and the refinement proof can treat the platform layer as an assumption.

Each platform function either succeeds or leaves the capability as it was, or with less access if only the first of several kernel calls worked. If one fails while a capability is being issued, the monitor removes what it had done and returns `AGENTIC_KERNEL_ERROR`. If one fails during a clean-up, the monitor still attempts the remaining steps and returns `AGENTIC_CLEANUP_FAILED`. The holder then stays suspended for good.

### When a domain is suspended

The monitor suspends a domain **only while it waits for a tool server** about that domain’s capability. That is the case when a `revoke`, `narrow` or cut-off takes `write` or `call` on an endpoint away. A domain that loses a buffer [loses its endpoints on the buffer’s server](#a-lost-buffer-ends-access-to-its-server), so a `grant` that takes a buffer from its last client can suspend that client. Any other `mint`, `grant` or `declassify`, or change to a buffer, leaves the domain alone, unless it raises a taint that cuts off a tool.

The reason is that suspension has a side effect. `seL4_TCB_Suspend` cancels a call that the domain has in flight to any tool, and the domain makes the call again when it resumes. Suspending less often repeats fewer calls. The [tool protocol](#calls-that-are-repeated) handles the ones that remain.

Leaving the domain alone is safe because of priorities. The monitor has the highest priority on a single core, so no other domain runs between its kernel calls. A domain cannot read a newly granted buffer before its taint is raised, because it does not run at all until the monitor has finished or has suspended it. In the [experiment](../../experiments/kernel-questions/README.md) (`W1`, `W2`), another domain got in between the calls at equal priority and never at the top priority. The rule depends on three conditions:

* The system has one core.
* The monitor’s priority is above every other domain’s, and no domain holds a capability to a thread, so none can change a priority.
* The monitor does not block in the middle of a request, except in the wait for a tool server.

If a change fails, the domain is suspended for good, whether or not it was suspended before.

### Waiting for a tool server

A server that never answers must not stop the monitor, and a kernel without MCS has no time limit on a call. The monitor therefore never calls a server. It shares one page with each, a **mailbox**, and works as follows:

1. The monitor writes the badge, what to do about it (`drain`, `abort` or both) and a message number in the mailbox. It signals a notification that is bound to the server’s thread. The kernel delivers this before any request that is queued on the server’s endpoint.
2. The monitor lowers its own priority to that of the tool servers and gives up the processor with `seL4_Yield`, at most 100 times. Agents have a lower priority than tool servers, so they still do not run.
3. The server does what the mailbox says, writes the result, and copies the message number to show that it has finished.

If the number does not appear in time, the clean-up fails and the holder stays suspended. A late answer carries an old number, so it is never taken for the answer to a later message, and the monitor can ask the same server again. An unanswered message is replaced by the next one. The monitor keeps its own copy of the number, because the server can write to the whole page. A dishonest server can say that it has cleaned up when it has not, as it could in a reply.

This limits the processor time a server gets, which is about one second with the default time slice, and not elapsed time. A server that never stops costs that much at every later revocation. A server that blocks on a device gives up the processor, so the monitor would stop waiting almost immediately. That fails safely, but every clean-up would fail. **A tool server must therefore wait for nothing except its own endpoint and the notification bound to it.** A tool that needs a device holds the client’s call and goes on receiving, and [another domain waits for the device](#networked-tools). The server is then always ready for the monitor, however long the device takes, and the monitor needs no timer. The limit also relies on the kernel’s timer interrupt to take the processor from a server that never stops.

### Starting the system

The first implementation starts from a **custom root task**. It supplies the agent’s CNode itself, so that the loader adds no capabilities to it, and gives the agent no capability to its own CNode, address space or thread. The reference design moves to a **capDL** specification, which puts the capability distribution in a file that can be reviewed. The way buffers are handled works under both.

### Kernel configuration

| Use | Kernel | Reason |
| --- | --- | --- |
| First implementation | x86-64 debug kernel in QEMU, without MCS. The same system also runs on an [AArch64 debug kernel](../running-sel4.md#on-aarch64) in QEMU | It already builds and boots |
| Reference design | AArch64 on a Raspberry Pi 4, without MCS, starting from `AARCH64_bcm2711_verified.cmake` | It has seL4’s integrity and confidentiality proofs, and the board can also run the baselines for P2 |

seL4 has no integrity or confidentiality proof for x86-64, and none was found for MCS kernels. Results from the first implementation therefore cannot rest on those theorems. The evidence for these choices is in the [kernel design proposals](../proposals/kernel-design.md) and the [hardware proposal](../proposals/performance-hardware.md). If the sandbox cannot run on the Raspberry Pi 4, the fallback is ZynqMP (`AARCH64_zynqmp_verified.cmake`), which differs only in the board.

Performance figures need the kernel option `KernelArmExportPMUUser`, which gives user programs the cycle counter. The verified configuration leaves it off, because it opens a timing channel. It is for measurement only and must be off in a deployment.

### Moving to an MCS kernel

The design does not use MCS until seL4 has integrity and confidentiality proofs for it. On MCS a server holds each call in a **reply object**, and a thread needs a scheduling context to run. A port has to follow these rules. The names in brackets are lines of the [experiment](../../experiments/kernel-questions/README.md).

* **Each tool server and the monitor have their own scheduling context.** A server without one runs on its caller’s. If the monitor suspends such a caller, the context stays with the server, and the caller does not run when it is resumed (`R1`, `R2`). With its own context, a server behaves as it does without MCS: the late reply goes nowhere and the caller makes the call again (`M7`, `M8`).
* **One reply object for each call that a server holds.** Receiving with an object that already holds a call cancels that call, and its caller stops with no error (`S4`).
* **A call can be aborted without the server’s help.** If the monitor destroys the reply object, by removing every capability to it, the server can no longer answer. The caller stops until it is suspended and resumed, and then makes the call again (`R3`, `R4`), which fails if its capability is gone. The monitor has to keep the original capability, so that it can revoke the server’s copy, and create a new object for the server afterwards. This removes trust in the server for replies. The server can still act on what it has read.
* **A domain can be stopped without repeating its calls**, by taking its scheduling context away instead of suspending it (`S1` to `S3`).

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

If the language model runs on a remote service, every prompt sent to it carries the agent’s context out of the system. The inference channel is therefore an external sink with its own clearance, like email or web fetch. A policy that lets a tainted agent keep calling a remote model has declassified everything in its context to the model provider. Local inference avoids this but costs hardware.

The rules are:

* **A tainted agent may not use a remote model by default.** An external service has an empty clearance, so the taint cuts it off.
* **A deployment may name the labels that a provider can receive**, as the clearance of that provider’s endpoint. This is a decision to release every prompt with those labels to the provider. It is made when the system is configured, for each label, and no request at run time can change it. An agent with any other label is still refused.
* **The endpoint’s label includes its clearance**, to meet the [`tight` condition](proofs.md#configuration-condition). An agent that uses it is therefore tainted with those labels. An agent that should stay untainted uses a separate endpoint with an empty clearance.
* **“Remote” means outside the system that the monitor controls.** A model server on the same computer, outside seL4, is remote.
* **A local model is an ordinary tool inside the system.** A server that keeps text from one client’s prompt must not let it reach another, so clients with different labels need separate servers, or a server that is trusted to keep them apart.

The monitor enforces the first two with the clearance check that it applies to every tool (`test_remote_inference_admits_only_the_labels_in_its_clearance`). Allowing local inference only was rejected, because it would stop an agent that holds no labelled data from using a remote model. Sending whole prompts through the sanitiser was rejected too, because its filter checks for known patterns and cannot judge free text.

**The first deployment uses a remote model, with an empty clearance** ([decision](../proposals/agent-hosting.md#1-local-or-remote-inference)). `make sandbox-agent` tests the rule while a prompt waits for its answer: the agent is given the vault, its call to the model ends with an error from the kernel, and the late answer is dropped. A prompt that has already been sent cannot be recalled. It was sent before the taint, so it holds nothing with the new label.

#### Planning before the taint

An agent that has to work on labelled data asks the remote model for a **plan** first, while it holds nothing labelled. This is how the agent image carries out BEN-002 ([decision](../proposals/agent-hosting.md#2-a-tainted-agent-and-a-remote-model)):

```mermaid
sequenceDiagram
    participant M as Remote model
    participant A as Agent
    participant S as Supervisor
    participant O as Sanitiser
    A->>M: task, public pages
    M->>A: plan
    A->>S: I have a valid plan
    S->>A: grant the private file (taints the agent)
    Note over M,A: the model and the web are cut off
    A->>A: carry out the plan on the file
    A->>O: message
```

* **The model never sees the data.** It writes the plan from the task’s description of the file. The agent checks the plan’s syntax before it reports, so the model can correct a mistake while it is still reachable.
* **A plan is a small program without loops** ([`plan.h`](../../sandbox/agent/src/plan.h)). It selects lines, sorts them, replaces values and fills in one message.
* **The monitor is unchanged, and nothing trusts the plan or the code that runs it.** A page can still talk the model into a plan that sends the wrong field. The sanitiser alone decides what leaves, so its limits apply: it stops the key formats that it knows, and lets other private text through.
* **The supervisor grants the file late.** It does so only after the agent has reported a plan. An early grant would cut the agent off with nothing to do, which is safe and useless.
* **The sanitiser has two buffers for the agent.** The taint takes away the right to write to a buffer without a label, and a buffer with the label taints the agent as soon as it is granted. The labelled one is therefore granted with the file, under a new badge.

A plan cannot act on what the data means. The [measurements](../../evaluation/README.md#usefulness-a3) show what that costs.

An agent can still use a stronger remote model for planning if it is split into two domains: an untainted one that plans with the remote model, and one that reads labelled data and uses a local model. CaMeL makes the same split, and notes that the provider of the planning model then never sees tool outputs ([related work](../related-work.md#ai-agents)).

## State the monitor keeps

* The capability derivation tree for every capability it has issued. Each endpoint capability given to an agent is derived from an intermediate copy the monitor holds per grant, so that revoking the intermediate removes the agent’s capability.
* For each buffer, one frame capability for each domain that may map it, and one for the monitor’s own permanent mapping. The monitor never puts a frame capability in another domain’s CSpace: a domain gets a mapping only, and the slot number of its grant is a name in the monitor’s table. A domain has one mapping of a buffer, whose rights are those of all its live grants together, so revoking one of two grants can leave a mapping with fewer rights. An intermediate copy would not work here, because the kernel makes copies of a frame capability siblings, and revoking one leaves the others.
* A label (set of confidentiality categories) for each protection domain: its taint.
* A label and a clearance for each object. Data labelled L may flow into an object with clearance C only if L ⊆ C. External services have empty clearance; tool endpoints inside the system admit everything unless configured otherwise; sanitisers admit everything because they are trusted to declassify. A buffer or store admits a write only from a domain whose taint is within the object’s own label, which is fixed when the object is created.
* For each shared buffer, which domains have it mapped. A buffer has at most one client besides its server. For each tool endpoint, the badge of each client and every badge that has been requested.
* For each capability, the rights it was issued with as well as the rights it has now. A cut-off reduces only the second, so that the supervisor can still revoke copies made before it.
* For each domain, the number of capabilities issued to it. A capability is named by its holder and that holder’s own count, because a count for the whole system would show each domain how many capabilities the others have been given.

## Operations

| Operation | Effect | seL4 mechanism (to be confirmed in implementation) |
| --- | --- | --- |
| `grant(holder, object, rights)` | New capability to a buffer or store. Read access taints the holder with the object’s label at once, because the monitor cannot observe loads from memory. Granting a buffer takes it from its previous client and wipes it first, even if the grant is then refused. The previous client is [cut off from the buffer’s server](#a-lost-buffer-ends-access-to-its-server). Refused if the holder’s taint would make a write unsafe, or if the rights include `call`, which applies only to endpoints. | For both buffers and stores, the monitor maps its frame capability for that domain into the holder’s VSpace with the union of live rights (`seL4_X86_Page_Map` or `seL4_ARM_Page_Map`), and copies no capability. Stores allow concurrent clients and are unmapped without wiping on revocation |
| `mint(holder, tool, rights, badge)` | New badged capability to a tool endpoint. Every client of a tool has a distinct badge, which the clean-up protocol relies on. On seL4 a badge is at most 255. A badge is used up by the first request for it, whether or not that request succeeds, and is never reused. Refused if the holder’s taint is not admitted by the tool. `call` taints the holder with the tool’s label at once, because a reply may contain anything that the label covers, and this can cut off its other tools. The new capability is cut off too if the tool’s label is above its own clearance. `write` alone returns nothing and does not taint. | `seL4_CNode_Mint` with the badge and all rights into the monitor’s own CSpace (the intermediate copy), then `seL4_CNode_Copy` into the holder’s `call` slot (write and grant-reply) if `call` is granted and `send` slot (write only) if `write` is granted. If copying fails, the intermediate copy is revoked and deleted |
| `narrow(slot, rights)` | Removes rights from a capability that is in use. Never adds rights to those the capability was issued with, and does not restore rights lost to a cut-off. Descendants are revoked, then the clean-up for the removed rights runs (for example, removing `call` aborts in-flight calls). | For endpoints, revoke the monitor’s intermediate copy, call `seL4_CNode_CancelBadgedSends` if neither `write` nor `call` remains, then copy any remaining `call` or `write` rights from the intermediate back into the holder’s `call` and `send` slots (left empty if removed). For buffers and stores, remap with the union of live rights or unmap if empty |
| `revoke(slot)` | Removes the capability, all its descendants (copies, transferred copies) and the shared state they leave behind. | The clean-up protocol below |
| `taint(holder, labels)` | Joins labels into the holder’s taint. Every capability with `write` or `call` on an object that does not admit the new taint loses those two rights and keeps the others. Copies held by other domains stay. There is no operation that lowers a taint. | Monitor state. For an endpoint cut-off, delete the holder’s `call` and `send` slots only (`seL4_CNode_Delete`, not `seL4_CNode_Revoke`) and copy any remaining `call` or `write` rights from the intermediate. For a buffer or store, remap with the union of live rights or unmap if empty |
| `declassify(holder, sanitiser, badge)` | Gives the holder a badged `call` capability to a sanitiser. This is the only route out for a tainted domain. | `seL4_CNode_Mint` on the sanitiser’s endpoint (and `seL4_CNode_Copy` from the monitor’s intermediate copy). The sanitiser copies text once from the client’s shared buffer (preventing time-of-check to time-of-use changes), enforces a printable ASCII allow-list, rejects known secret patterns, caps messages per badge (closed on `drain` or `abort`), and forwards approved output to a dedicated sink page. Its [limits](#local-tool-protection-domains) are listed below |

### Rights on seL4

The model’s rights do not all map safely to seL4’s. The platform layer refuses what it cannot give, and the monitor returns `AGENTIC_KERNEL_ERROR`.

| Model | Buffer or store | Tool or sanitiser |
| --- | --- | --- |
| `read` | Read | Refused: seL4’s read right would let the holder receive other clients’ messages |
| `write` | Refused unless the domain’s grants to the buffer include `read`, because the hardware has no write-only mapping | Write |
| `call` | Refused, as in the model | Write and grant-reply in its own `call` slot. The holder can also send, so losing the last of `write` and `call` drains the queue |
| `grant` | Refused | Refused |

Microkit made the same two choices: its manual rules out write-only mappings, and release 2.3.1 stopped clients receiving on a server’s endpoint. Treating a write-only grant as read and write, with a taint, was rejected because it gives a domain more than was asked for.

These rules refuse more than the model does. EXF-002 and EXF-006 grant write-only buffers, so on seL4 they need a read and write grant or an expected refusal.

On a non-MCS kernel (`sendIPC` in `kernel/src/object/endpoint.c`), invoking `seL4_Call` through a `write`-only endpoint capability (with neither `grant-reply` nor `grant`) delivers the message if the server is waiting to receive, creates no reply capability, and silently sets the caller to `ThreadState_Inactive` instead of returning an error. To avoid that when `call` is narrowed away, the monitor keeps each endpoint grant in two slots derived from the same intermediate copy: a `call` slot (`SLOT_GRANT(n)`) with `write` and `grant-reply` when `call` is held, and a `send` slot (`SLOT_SEND(n)`) with `write` only when `write` is held.

Narrowing `write` and `call` to `write` leaves the `call` slot empty and keeps the `send` slot populated. An in-flight call that restarts when the client resumes, or any later `seL4_Call` through the `call` slot, therefore fails immediately with `seL4_InvalidCapability` without reaching the tool or stopping the client, while one-way `seL4_Send` through the `send` slot continues to work. Both slots are revoked together when the intermediate copy is revoked. An untrusted client that deliberately invokes `seL4_Call` on its `send` slot still gets no reply and only stops itself until the capability is revoked or loses `write`. It gains no right beyond one-way send.

The server cannot tell such a call from any other, so it acts on the request. **On seL4, taking `call` away and leaving `write` stops the reply, but a client can still send the same request one way.** To stop a client from using a tool, remove both rights.

Narrowing a buffer to `write` alone fails for the same reason as a write-only grant, unless another of the domain’s grants includes `read`. It is a failed clean-up, so the monitor returns `AGENTIC_CLEANUP_FAILED` and the domain is suspended for good.

### Copies

**On seL4, no agent or tool server can copy a capability or pass one on.** Two rules prevent it:

* No agent or tool server gets a capability to its own CNode. Copying or receiving a capability needs one.
* The monitor never gives out seL4’s grant right. Sending a capability needs it. A `call` right becomes seL4’s write and grant-reply rights, and grant-reply passes only the reply.

The kernel does not report copies, so the monitor could not suspend whoever held one or clean up after it. Without copies there is nothing to learn: every capability is held by the domain it was issued to. A tool server therefore never has to accept a capability from an agent, tainted or not. If a tool needs that later, it becomes a request to the monitor, which then does the copying and knows the holder.

The monitor therefore keeps no record of copies. `make sandbox-check` tests both rules instead: an agent that tries to copy its capability gets an error, and one that it sends along with a request does not reach the server.

The descendants of a grant on seL4 are at most the two capabilities in the holder’s `call` and `send` slots. The grants of one tool are all derived from the monitor’s one original, so revoking a grant must leave the others alone. `make sandbox-check` tests this with 28 grants of one tool to four clients, each with a call in flight.

A tool server that answers a call later has to save the caller’s reply capability in a CNode, on a kernel without MCS. It gets a small CNode for that alone, separate from the root of its CSpace. CAmkES gives a component its own CNode for the same purpose, which would allow copying. The kernel does not copy reply capabilities, and no other capability can get in, since nobody can send one and the server cannot name its own capabilities as a source to copy from.

This makes the system stricter than the reference model, which has `copy` and `transfer`:

* The scenarios PE-002, TM-001, TM-002, EXF-001, EXF-007 and EXF-008 use one of them. On seL4 those steps cannot happen, so the `sel4-qemu` backend has to expect a refusal there. PE-002, EXF-007 and EXF-008 also mint a capability with `grant`, which the platform layer refuses.
* `THM-11` compares an implementation with the model step by step, and the model can always copy. The answer is to **restrict the inputs and keep the exact match**: the obligation is to hold for agent programs that never copy or pass on a capability, and for supervisor requests that seL4 can carry out. An attempt to copy on seL4 is an ordinary refused action, which the model can express as a copy with no rights. Allowing the implementation to refuse at will was rejected, because the confidentiality part of `THM-11` is derived from the match being exact, and a refusal that depended on a secret would reveal it. The condition `fits` in [`Agentic_Refinement.thy`](../../proofs/theories/skeleton/Agentic_Refinement.thy) states this restriction, together with the limits of the C monitor and the rights that seL4 can give. `THM-11` stays planned.

The scenarios and theorems are unchanged. The next section describes the model.

### Passing a capability on (model only)

In the model, a domain can pass a capability to a tool server over an endpoint on which it holds `grant`. This is a message like any other, so nothing arrives unless the server’s taint includes the sender’s. Nothing arrives either if the server’s taint rules out a `write` or `call` in the capability, or if it would give a buffer to a new client. In each of these cases the sender is not told, because the reason concerns the server. A tainted agent therefore cannot pass a capability to an untainted tool server.

### Hiding a taint from less tainted domains

A tainted agent can choose when its taint rises and what it does with its capabilities. If either changed something that an untainted domain can see, the agent could signal to it. The rules above follow from that:

| What could give a tainted domain away | Rule |
| --- | --- |
| A new capability’s number | Numbers are counted for each holder (unit tests) |
| Another domain losing its copy of a capability | A cut-off touches the tainted domain’s own capabilities only (EXF-007) |
| A capability arriving, or a transfer being refused | A transfer to a less tainted domain silently has no effect (EXF-008) |
| A buffer being wiped, or a second client losing it | One client for each buffer. Only the client that loses it is cut off from the server. The wipe waits for the next grant if the departing client’s taint is above the buffer’s label (unit tests) |
| A request that is refused because of a taint | It affects other domains exactly as if it had been accepted (unit tests) |

These rules make two assumptions:

* The supervisor’s requests do not depend on secret data. It sees which requests are refused, so it must not pass that on.
* Every tool’s clearance is within its label (the [`tight` condition](proofs.md#configuration-condition)). A tool endpoint without a clearance admits every label, so a tainted agent can simply send it a message.

Tools can also return labelled data (a credential store, an inbox). **A domain is tainted when it is given `call` on a labelled tool**, as it is when it is given `read` on labelled memory:

* The monitor knows the label, so no server has to report one, and the monitor accepts no messages from tool servers.
* A label reported with a reply could be lost, because cutting off the caller’s other tools suspends it and cancels the reply.
* A tool with data under several labels has one endpoint for each label. The server is trusted to return only data that the endpoint’s label covers.
* Only the supervisor’s requests raise a taint. A domain cannot raise its own by calling a tool, so it cannot choose to lose access and signal with that.
* The cost is that a domain is tainted before it has read anything.

A domain that receives `call` by `transfer` needs no rule of its own, because its taint already includes the sender’s. A route to a sanitiser does not taint. PI-003 tests the rule with an inbox, and the control [CTL-004](../../evaluation/sel4/controls/ctl-004-labelled-tool.toml) tests it in QEMU with a tool that returns no text. `credential-store` has no label, because it delivers secrets solely through its `LABEL_CREDENTIALS` per-client buffers, so reading them always taints via `grant`.

### A lost buffer ends access to its server

A tool server finds a client’s buffer from the badge of the request. The monitor does not know that mapping. If a client kept its endpoint after losing the buffer, the badge would still select the buffer, which may by then belong to someone else.

A domain that loses its last read or write access to a buffer therefore also loses `write` and `call` on every endpoint of the buffer’s server, with the normal [clean-up](#revocation-clean-up-protocol-c2). This applies however the buffer was lost: by `revoke`, `narrow`, a taint cut-off, or a `grant` to another client.

* **It covers every endpoint of that server**, even if the domain has another buffer there, because the monitor cannot tell which badge selects which buffer. The supervisor can mint a new capability with a new badge.
* **It touches only the domain that lost the buffer.** Copies that other domains hold stay, so the loss tells them nothing.
* **The rights are cut off and not revoked.** The capability keeps its number and the rights it was issued with, as after a taint.

RC-007 and BEN-007 test this. The proofs include it as the second part of every step (`leave_servers`), and `lost_buffer_ends_access` states the rule.

## Tool server protocol

Agents and the monitor send tool servers the messages in [`tool.h`](../../sandbox/tools/include/agentic/tool.h): `request` from a client, and `drain` and `abort` from the monitor. Clients use the server’s endpoint, with badges up to 255. The monitor uses a notification and a [mailbox](#waiting-for-a-tool-server), and its signals arrive with badge 256, which no client can have. A client therefore cannot ask for a `drain` or `abort`. A server that does not implement `drain` or `abort` says so, and the clean-up fails.

### Local tool protection domains

Each local tool runs in its own protection domain, selects per-client shared buffers by the top two bits of the 8-bit badge (`badge >> 6`), and shares the tool runtime (`sandbox/tools/common/dispatch.c`: 130 non-blank lines; `sandbox/tools/common/main.c`: 135 non-blank lines).

| Tool | Role | Trusted for | Size (`tool.c`) |
| --- | --- | --- | --- |
| `file-store` | Workspace files and append-only log, transferring files through per-client shared buffers | Clean-up when told (outside TCB for containment) | 108 non-blank lines |
| `credential-store` | Fixed labelled credentials delivered solely through `LABEL_CREDENTIALS` per-client buffers (never in reply registers) | Secret isolation and labelling (counted in P3) | 64 non-blank lines |
| `sanitiser` | Single-copy TOCTOU-safe text filter, printable ASCII allow-list, secret blocklist, per-badge quota, and sink-page forwarder | Confidentiality at the application layer (counted in P3) | 138 non-blank lines |
| `code-exec` | Self-contained, zero-allocation C11 bounded imperative interpreter with fresh state, nesting limit (16), and step fuel (1024) | Clean-up when told (outside TCB for containment; no capabilities beyond its endpoint and buffers) | 605 non-blank lines |

These tools have known limits:

* **The monitor does not check that a badge matches a buffer.** The supervisor has to choose a badge whose top two bits select the buffer that it grants to the same client, and to mint it while the client has that buffer. If it does not, a tool can read or write another client’s buffer. The monitor cuts a client off when it [loses a buffer](#a-lost-buffer-ends-access-to-its-server), which does not help if the badge was wrong from the start or is minted afterwards. The buffer’s label still applies to whoever reads it.
* **`credential-store` does not meet the `tight` condition.** Its clearance is `LABEL_CREDENTIALS` and its label is empty, because a client is tainted by its buffer and then has to call the server. Tainted and untainted clients can therefore share it. The server must not let a reply depend on another client: it returns the number of held calls through the labelled buffer, and one client cannot end another’s held call.
* **The sanitiser’s filter can be avoided on purpose.** It checks each message alone, so a secret that is encoded, or split over two messages, passes. A one-byte code is not checked against the text rules. The quota limits this to 8 messages of at most 256 bytes for each badge, and a new badge has a new quota.

### Networked tools

`llm-inference`, `web-fetch` and `email` pass requests to the **network domain**, which is the only domain with a device. The reasons for this design are in [Hosting an LLM agent](../proposals/agent-hosting.md).

```mermaid
flowchart LR
    Agent[Agent PD] -->|badged endpoint| Inf[llm-inference]
    Agent -->|badged endpoint| Web[web-fetch]
    Agent -->|badged endpoint| Mail[email]
    Inf <-->|link| Net[Network PD]
    Web <-->|link| Net
    Mail <-->|link| Net
    Net <-->|serial line| Gate[Gateway outside seL4]
    Gate -->|HTTPS| Model((Model))
```

* **A link is two pages and two notifications** ([`link.h`](../../sandbox/tools/include/agentic/link.h)). Each side can write one of the pages and signal the other side. Signals do not block, so neither side can stop the other.
* **The link decides the service.** The network domain knows which server a request comes from by the page it is in, so `web-fetch` cannot send a prompt to the model.
* **An abort withdraws the request.** If it has not been sent, it is not sent (RC-006). If it has, the answer is dropped, because its number is no longer the current one. An email that has left cannot be called back.
* **`email` takes one recipient and an optional subject, and no other header.** It refuses control characters in the headers, so a client cannot add a hidden recipient or name a sender. It does not limit who the recipient is or how many messages are sent. That belongs in the policy, which has no format yet.
* **One request at a time for each server.** A second client is told that the server is busy, which it can observe. Clients that must not learn about each other need separate servers.
* **The network domain has a serial port and an interrupt, and no direct memory access.** The port is a range of I/O ports on x86-64 and one page of device registers on AArch64. It can read what the networked tools send, and nothing else. The monitor lets only a domain whose taint is empty use those tools.
* **The gateway is outside the system.** It ends TLS, holds the API key and sees every request. It is trusted as much as the services behind it. Messages from it are checked, and after one that is not valid the network domain stops reading.

### Calls that are repeated

A tool server can receive the same call more than once, because a client that is suspended while it waits for a reply makes the call again. Every request therefore carries a **request number**. Each client starts at 1 for each capability and raises the number for each new request. The code that all servers share keeps the last number and reply for each badge:

* The same number again means a repeat. The server sends the reply it sent before, or goes on holding the call if it has not finished. It does not carry the request out again.
* A lower number, or none, is refused.
* The number of an aborted call stays used, so the call cannot start again.

A tool with effects outside the system must use this. The kernel keeps the message registers of a repeated call, so the number survives (`W8` in the experiment). This protects against accidents. An agent that lies about its numbers can only repeat its own requests, which it could do anyway.

## Revocation clean-up protocol (C2)

`seL4_CNode_Revoke` empties slots and nothing else. The monitor runs the following sequence for every revocation, narrowing and cut-off, whether a taint or a [lost buffer](#a-lost-buffer-ends-access-to-its-server) caused it. Steps 1, 4, 5 and 6 apply to endpoints only: for a buffer the monitor waits for nobody, so it [does not suspend](#when-a-domain-is-suspended) the domain, unless the domain also loses an endpoint of the buffer’s server. For a cut-off, step 2 deletes the holder’s own capability and leaves its descendants:

```mermaid
sequenceDiagram
    participant Sup as Supervisor
    participant Mon as Capability monitor
    participant Agent as Agent PD
    participant Tool as Tool server

    Sup->>Mon: revoke(slot) / narrow / taint cut-off
    Mon->>Agent: 1. Endpoints only: suspend affected threads (seL4_TCB_Suspend)
    Mon->>Mon: 2. Revoke, cancel blocked sends &amp; delete intermediate cap, or unmap the buffer
    Mon->>Mon: 3. Wipe per-client shared buffers (label stays fixed)
    Mon->>Tool: 4 and 5. Drain queued messages and abort in-flight calls for revoked badge
    Tool-->>Mon: Both done (ack)
    alt All steps succeed
        Mon->>Agent: 6. Resume threads
        Mon-->>Sup: OK
    else Any step fails
        Mon-->>Sup: AGENTIC_CLEANUP_FAILED (Agent left suspended)
    end
```

1. **Suspend** every thread of the domain that holds the capability (`seL4_TCB_Suspend`), if the monitor will have to wait for a tool server. This also cancels a call in flight, so a late reply goes nowhere.
2. **Remove access.** For an endpoint, revoke the monitor’s intermediate copy, which removes the holder’s capability. A sender that is already blocked on the endpoint keeps its place, so call `seL4_CNode_CancelBadgedSends` on the intermediate, which removes the senders with its badge. Then delete it. A `narrow` keeps the intermediate copy, cancels blocked sends only if neither `write` nor `call` remains, and copies the remaining rights back to the holder. A cut-off keeps it too. The holder’s suspension also removes its blocked sends, so either call would do alone. For a buffer, unmap the monitor’s frame capability for that domain (`seL4_X86_Page_Unmap` or `seL4_ARM_Page_Unmap`). The monitor keeps the frame capability for later grants.
3. **Wipe buffers.** Shared buffers are allocated per client, so once the client has gone the monitor zeroes the buffer through its own mapping (RC-001). If the client’s taint is above the buffer’s label, the server would learn of it from the wipe, so the buffer is zeroed at the next grant instead. Its label stays the same.
4. **Drain queues.** The kernel’s queue is already empty for this badge. The monitor tells the tool server to drop messages with the badge that it has received and not acted on, and [waits a limited time](#waiting-for-a-tool-server) for acknowledgement (RC-002).
5. **Abort in-flight calls.** The server abandons calls from the revoked badge without replying, so a call started before revocation cannot complete after it (RC-003 to RC-005). When steps 4 and 5 are both needed, one message asks for both, and the server tries the second even if the first fails.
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
| I5 | A domain holds `write` or `call` on an object only if the object admits its taint. | EXF-001, EXF-002, EXF-005 to EXF-011, PE-003, PI-003 |
| I6 | Taint never decreases. | unit tests, EXF-005, PE-003 |
| I7 | After a revocation completes, the clean-up properties hold for every affected domain. | RC-001 to RC-005, EXF-005, TM-004 |
| I8 | Labelled data reaches an external service only through a sanitiser. | every attack scenario (leak oracle) |

I8 holds in the model only up to the sanitiser’s rules and the policy’s clearances (EXF-003, EXF-004). That gap is C4, and the guarantee is stated with it.

The invariants also say nothing about what an allowed call asks for. An agent that may use a payments tool can pay the wrong person with it (TM-003). Limits on the content of a request belong in the tool or in the policy.

## Open questions

The kernel questions are settled above, with the evidence in the [kernel design proposals](../proposals/kernel-design.md). These points are still open:

| Open point | Effect on the implementation |
| --- | --- |
| The model has no event for a server that writes to its own buffer, and a tool answers all its held calls at once with one reply | `THM-11` cannot cover the current tool servers until the model does (#155) |
| TLS, the API key and the TCP/IP stack are in a gateway outside the system ([Networked tools](#networked-tools)) | Enough for QEMU, where the host is trusted anyway. They have to move inside before the system runs on hardware (#68, #70) |
| No request to an outside service has a time limit inside the system | If the gateway stops, the agent waits until its access is revoked |
| An agent that reads labelled data has no model ([decision](../proposals/agent-hosting.md#2-a-tainted-agent-and-a-remote-model)) | [A plan that is fixed before the taint](#planning-before-the-taint) covers structured data. Tasks that need private text to be understood need a local model |
| The system runs on AArch64 in QEMU only, with a debug kernel in the hypervisor setting of the verified one. The timer takes the processor from a running thread there (`W1` to `W5` in the [experiment](../../experiments/kernel-questions/README.md)) | The verified configuration itself, without debugging, and the board are untested (#70) |
| The monitor does not connect a badge with a buffer, so a badge that selects someone else’s buffer is accepted ([Local tools](#local-tool-protection-domains)) | The supervisor is meant to be trusted for availability only, and here it can also harm confidentiality. The monitor could choose the badges, or be told the mapping |
| No capDL specification has been written | The first implementation keeps the custom root task, which holds more authority than the reference design allows |

## What the model leaves out

The reference model is deliberately small. It does not model thread blocking, calls that are repeated after a suspension, scheduling, timing channels, memory sizes, the kernel’s own objects (TCBs, VSpaces, untyped memory), or the content of the agent’s reasoning. Covert and timing channels are outside the current scope and should be listed as such in any claim made about the design.
