# Core concepts

This page introduces the ideas behind `agentic-seL4` in plain English before you dive into the formal specifications for the [sandbox](spec/sandbox.md) and [proofs](spec/proofs.md).

## Why seL4 for AI agents?

AI agents that read external documents, web pages or tool outputs are vulnerable to **indirect prompt injection**: malicious instructions hidden inside data can hijack the agent’s reasoning and ask it to exfiltrate secrets or misuse tools. Benchmarks such as [AgentDojo](https://github.com/ethz-spylab/agentdojo) and [InjecAgent](https://github.com/uiuc-kang-lab/InjecAgent) show that model-level defences alone cannot guarantee containment.

`agentic-seL4` therefore **assumes the agent is already compromised** and enforces security underneath it in the operating system:

* **Conventional sandboxes** (such as containers or microVMs like [Firecracker](https://firecracker-microvm.github.io/) and [gVisor](https://gvisor.dev/)) usually give a workload static permissions at start-up. Taking away an open file descriptor, wiping a shared buffer or cancelling an in-flight tool request while the agent continues running is awkward or incomplete.
* **Object-capability systems** such as [seL4](https://sel4.systems/) have no ambient authority: a protection domain (PD) can touch only the kernel objects and communication endpoints for which it holds an explicit capability token. The kernel enforces those tokens with machine-checked correctness proofs.

This project is part of [ARIA’s Safeguarded AI programme](https://www.aria.org.uk/programme-safeguarded-ai/) and asks whether an agent can be given **dynamic, revocable and formally verified** permissions on seL4.

## How the two strands fit together

The repository connects a **runtime sandbox strand** and a **formal proving strand** through a single machine-readable register (`project/plan.toml`):

```mermaid
flowchart TB
    Plan["project/plan.toml<br/>Objectives, criteria, metrics &amp; theorems"]

    subgraph S1["Strand 1: Secure sandbox (O1–O5)"]
        Spec1["docs/spec/sandbox.md<br/>Design &amp; invariants I1–I8"]
        Model["sandbox/model/<br/>Python reference model"]
        MonitorH["sandbox/monitor/include/agentic/monitor.h<br/>C11 control interface"]
        Eval["evaluation/<br/>Agent-escape scenarios &amp; gates"]
        Spec1 --> Model
        Spec1 --> MonitorH
        Model --> Eval
    end

    subgraph S2["Strand 2: Formal proving (O6–O10)"]
        Spec2["docs/spec/proofs.md<br/>Dynamic policy &amp; declassification"]
        Theories["proofs/theories/<br/>Isabelle/HOL theories"]
        Audit["proofs/audit.py<br/>Axioms, witnesses &amp; AI provenance"]
        Prover["proofs/prover/<br/>Premise search &amp; AI orchestrator"]
        Spec2 --> Theories
        Theories --> Audit
        Prover --> Theories
    end

    Plan --> S1
    Plan --> S2
    Model -. "mirrored by" .-> Theories
    Eval -. "cross-checks" .-> Theories
```

* **Strand 1** pins down what the sandbox must do via the [sandbox specification](spec/sandbox.md), an executable Python reference model ([`sandbox/`](../sandbox/README.md)) and an attack/clean-up/benign scenario suite ([`evaluation/`](../evaluation/README.md)).
* **Strand 2** formalises those rules in [Isabelle/HOL](https://isabelle.in.tum.de/), checks them with a strict static auditor (`proofs/audit.py`), and evaluates AI-assisted proof automation under explicit provenance rules ([`proofs/`](../proofs/README.md)).

## Capabilities, badges and the CDT

In seL4, a **capability** combines a reference to an object (a frame, endpoint or thread) with a set of **rights** (such as `read`, `write` or `call`). Capabilities live inside kernel-managed **CNodes** that make up a domain’s capability space (**CSpace**).

When a supervisor (via the capability monitor) hands an agent a copy of a capability, seL4 records the parent-child link in the **capability derivation tree (CDT)**. It can also attach a **badge**—an unforgeable integer label delivered to a tool server on every call—so the server always knows which client sent a message.

For a tool endpoint, the monitor holds an intermediate copy for every grant, and revoking it deletes both the agent’s capability and every copy the agent made from it. For a shared buffer, the monitor keeps every frame capability and gives the agent only a mapping, which it removes to revoke access. See [Capabilities and the CDT](capabilities-and-cdt.md) for the exact `seL4_CNode_*` calls and a visual tree diagram.

## Dynamic permissions, monotonic taint and sanitisation

Revoking a read capability does **not** erase secrets the agent has already loaded into its memory or LLM context window (challenge **C3** in [objectives.md](project/objectives.md)). The sandbox handles this with **monotonic taint** and **sanitised declassification**:

```mermaid
flowchart LR
    Untainted["Agent PD<br/>(untainted)"] -->|"reads labelled data<br/>(e.g. credentials)"| Tainted["Agent PD<br/>(tainted: credentials)"]
    Tainted -->|"monitor cuts off"| Net["Network PD<br/>(revoked: clearance ∅)"]
    Tainted -->|"declassify: badged call"| San["Sanitiser PD<br/>(trusted filter)"]
    San -->|"redacted output"| Ext(("External service"))
```

1. **Labels and clearances:** every object carries a confidentiality *label* (what sensitive categories it holds) and a *clearance* (what categories may flow into it). External services have empty clearance; internal stores admit more; sanitisers admit everything because they are trusted to filter output.
2. **Taint rises, never falls:** reading a labelled store or receiving a labelled tool reply permanently joins those labels into the domain’s taint. There is no operation to lower taint (`I6`).
3. **Automatic cut-off:** whenever taint rises, the monitor revokes every `write` or `call` capability targeting an object whose clearance no longer admits the agent’s taint (`I5`).
4. **Controlled exit:** a tainted agent can still complete useful work (such as sending a redacted summary) only by calling a trusted **sanitiser** (`I8`), which applies application-layer declassification rules.

Note that if the LLM itself runs on a remote API, every prompt carries the agent’s context outside the machine—so inference must be treated as an external sink with its own clearance. See [Inference is a sink](spec/sandbox.md#inference-is-a-sink).

## Why kernel revocation alone is not enough

In seL4, `seL4_CNode_Revoke` empties capability slots and nothing else (challenge **C2**). If an agent already mapped a shared memory buffer, queued a message or started a blocking tool call, those side effects would linger.

The monitor therefore treats revocation, narrowing and taint cut-off as a **six-step clean-up protocol**:

1. **Suspend** the affected domain, if the monitor will have to wait for a tool server.
2. **Remove access:** revoke and delete the monitor’s intermediate endpoint capability, or unmap the buffer.
3. **Wipe** per-client shared buffers before reuse (their label stays fixed).
4. **Drain** queued messages carrying the revoked badge from tool servers.
5. **Abort** in-flight calls from the revoked badge without replying.
6. **Resume** the suspended threads (or leave them suspended and report failure if any step fails).

The full interaction sequence is shown in [Revocation clean-up protocol (C2)](spec/sandbox.md#revocation-clean-up-protocol-c2).

## From invariants to machine-checked proofs

The sandbox specification defines eight core invariants (`I1`–`I8`) that must hold even if the supervisor is fooled by the agent:

| Invariant | Plain-English meaning | Where it appears in Strand 2 |
| --- | --- | --- |
| `I1` | A domain can use only capabilities in its own CSpace | `THM-01` (authority confinement) |
| `I2` | Every agent capability descends from a monitor original | `THM-02` (CDT revocability) |
| `I3` | Distinct endpoint clients hold distinct badges | `THM-03` (badge isolation) |
| `I4` | Copying and narrowing never add rights | `THM-04` (rights monotonicity) |
| `I5` | `write`/`call` access always respects clearance vs taint | `THM-05` (flow admissibility) |
| `I6` | Taint only grows, never shrinks | `THM-06` (taint monotonicity) |
| `I7` | Revocation completes the clean-up properties | `THM-07`, `THM-10`, `THM-13` & `THM-14` (clean-up & non-interference) |
| `I8` | Labelled data leaves only through a sanitiser | `THM-08`, `THM-09` & `THM-12` (declassification & dynamic flow) |

* **Why standard seL4 proofs need extending (C5):** the classic [`l4v`](https://github.com/seL4/l4v) information-flow proofs assume a *static* communication graph fixed at boot. `agentic-seL4` extends this to *dynamic* permissions, already proved at the abstract level in `THM-12` (`Agentic_Dynamic_Flow.thy`).
* **Declassification (O8):** strict non-interference forbids even harmless redacted summaries. Strand 2 models controlled release drawing on [Bounded-Deducibility Security](https://isa-afp.org/entries/Bounded_Deducibility_Security.html) from the [Archive of Formal Proofs](https://www.isa-afp.org/) (not yet connected to the AFP framework).
* **Axiom discipline and non-vacuity (C8):** Isabelle’s kernel guarantees every proved step is logically valid, but cannot spot a trivialised or contradictory theorem statement—especially when AI assists with proving. `proofs/audit.py` therefore enforces zero new axioms/oracles, requires proved **non-vacuity witness** lemmas for dynamic-policy theorems, and checks TOML provenance records for AI-generated proofs.

## Known limits of the guarantee

Kernel and monitor proofs cannot stop an agent from leaking secrets through an **authorised** output channel at the application layer (challenge **C4**, tested by scenarios `EXF-003` and `EXF-004`). Similarly, the current reference model leaves out scheduling, timing channels and kernel object allocation. Keeping those limits explicit prevents overstated security claims.

---

**Navigation:** Previous: [Getting started](getting-started.md) | [Documentation hub](README.md) | Next: [Capabilities and the CDT](capabilities-and-cdt.md) or [Sandbox specification](spec/sandbox.md)
