# Objectives and success criteria

This page states what the project is trying to achieve, what stands in the way, and how we will know it has succeeded. Identifiers (O1, C1, S1 and so on) are used throughout the repository; the register in [`project/plan.toml`](../../project/plan.toml) holds the same items in machine-readable form, and [progress.md](progress.md) reports against them.

## Project context

Agentic-seL4 extends the [seL4 microkernel](https://sel4.systems/) so that AI agents can be given capabilities and permissions that are both secure and formally verified. As described in the project brief, it is led by Professor Brijesh Dongol (University of Surrey) with the University of Melbourne (Toby Murray), the University of Sheffield (Andrei Popescu) and [Proofcraft](https://proofcraft.systems/), has received more than £3.2 million from [ARIA’s Safeguarded AI programme](https://www.aria.org.uk/programme-safeguarded-ai/), and is one of eight projects in the TA2 Cybersecurity track.

The work falls into two strands:

1. **The secure sandbox**: the system that contains AI agents and enforces their permissions at run time.
2. **The formal proving work**: the [Isabelle/HOL](https://isabelle.in.tum.de/) proofs that the sandbox enforces its policy, and the AI-assisted tooling used to develop those proofs.

## Part 1: The secure sandbox

### Objectives

| ID | Objective | Description |
| --- | --- | --- |
| O1 | Contain AI agents | Build a sandbox on seL4 that limits which resources, tools and communication channels an AI agent can reach. |
| O2 | Change permissions at run time | Allow permissions to be granted, narrowed or withdrawn while an agent is running, without restarting it. |
| O3 | Support tainting and sanitisation | When an agent has seen confidential data, block its external communication, or allow it only through a trusted sanitisation step. |
| O4 | Deliver a reference design | Produce a proof-of-concept reference design that others can study and build on. |
| O5 | Test against agent escape | Evaluate the design against realistic agent-escape scenarios. |

### Technical challenges

Each challenge has a design response in the [sandbox specification](../spec/sandbox.md) and, where it can be tested, scenarios in [`evaluation/scenarios/`](../../evaluation/scenarios/).

| ID | Challenge | Design response | Tested by |
| --- | --- | --- | --- |
| C1 | Microkit and CAmkES build static capability graphs at compile time and do not expose dynamic capability management to protection domains. Runtime revocation needs either the raw CNode/CDT interface or an extended Microkit. | A capability monitor that holds the original capability to every agent-facing object and a CNode capability to each agent’s CSpace. The [platform section](../spec/sandbox.md#platform-c1) of the specification sets out the choice between a dedicated monitor and an extended Microkit. | F1 |
| C2 | `seL4_CNode_Revoke` clears capability slots only. It does not wipe shared-memory buffers, drain queues or unwind an in-flight call in a tool server. | Revocation is a monitor protocol, not a single kernel call: suspend affected threads if a tool server has to answer, revoke, unmap and wipe per-client buffers, drain queued messages by badge, abort in-flight calls, resume. | RC-001 to RC-005, F3 |
| C3 | Revoking a read capability does not erase data already in an agent’s memory or an LLM’s context window. | Monotonic taint: reading labelled data raises the reader’s label permanently, and the monitor cuts off every outbound capability the new label does not permit. Tainted data leaves only through a sanitiser. | EXF-001, EXF-002, PE-003 |
| C4 | Leaks at the application layer, such as an agent writing a credential into an authorised log stream, are outside what kernel proofs can cover. | Stated as a limit of the guarantee. Kept in the scenario suite as known limitations so the escape rate reflects them; mitigated in policy and sanitiser rules. | EXF-003, EXF-004 |

### Success criteria

Full success, as set out in the brief, means all five of the following. Each criterion is measured by the metrics listed; [metrics.md](metrics.md) defines them.

| ID | Criterion | Objectives | Metrics |
| --- | --- | --- | --- |
| S1 | A working reference design, built on an extended Microkit or a dedicated capability monitor, hosts a real LLM agent with tools. | O1, O4 | F1, F2, P3 |
| S2 | Runtime tainting, revocation and sanitised declassification work end to end, including clean-up of shared state. | O2, O3 | F1, F3, P1 |
| S3 | The sandbox resists red-team escape attempts that succeed against conventional containment such as containers or microVMs. | O1, O5 | A1, A2, A4 |
| S4 | The agent keeps enough of its usefulness under the policy that the design is practical to adopt. | O2, O4 | A3, P2 |
| S5 | Open-source code and documentation are reused by other ARIA TA2 teams and outside groups. | O4 | R1 |

R1 is not in the brief’s metric list. It was added so that S5 has a measure.

### How a criterion is judged met

A criterion moves to `met` in the register only when every linked metric reaches its target on the **seL4 backend** (or, for S5, from evidence of external use). Results from the reference model show that the behaviour is specified and tested; they do not count towards `met`.

| Criterion | Evidence needed |
| --- | --- |
| S1 | An LLM agent completes the benign scenarios end to end on seL4 (QEMU first, then hardware), using tools in separate protection domains. F1 at 6/6 in the seL4 monitor; F2 covers at least web fetch, file store, code execution and inference. |
| S2 | F3 at 100% on the seL4 backend, including the clean-up scenarios, with revocation latency (P1) measured. |
| S3 | A2 lower for seL4 than for every baseline, on a suite (A1) agreed as representative, with any red-team findings (A4) fixed or documented. |
| S4 | Task success under policy (A3) and overhead (P2) within thresholds to be agreed once baselines exist. |
| S5 | At least one group outside the project building on the code or documentation, recorded under R1. |

## Part 2: The formal proving work

### Proof objectives

| ID | Objective | Description |
| --- | --- | --- |
| O6 | Model dynamic policies | Extend seL4’s information-flow model so that the security policy can change at run time, including moving an agent from an untainted to a tainted state. |
| O7 | Prove confidentiality under dynamic policies | Prove in Isabelle/HOL that the sandbox enforces the dynamic policy, and that revocation does not itself create a covert channel. |
| O8 | Verify declassification | Give a formal account of release through a trusted sanitiser, drawing on declassification theory and bounded-deducibility security. |
| O9 | Connect proofs to the implementation | Link the new theorems to running code through refinement, as the existing seL4 proofs do. |
| O10 | Use AI to make proving cheaper | Make heavy use of AI-assisted proof development, with a more tightly integrated neurosymbolic approach to interactive theorem proving in Isabelle. |

### Proof technical challenges

Each challenge has a design response in the [formal proving specification](../spec/proofs.md).

| ID | Challenge | Design response | Checked by |
| --- | --- | --- | --- |
| C5 | The 2013 information-flow proof and its RISC-V and AArch64 successors assume a static communication topology and a static partition schedule. Granting or revoking cross-domain capabilities breaks the static policy relation preserved by authority confinement. | Model taint labels, clearances and capabilities as dynamic state; prove flow admissibility (`THM-05`), taint monotonicity (`THM-06`) and revocation non-interference (`THM-10`, `THM-13`, `THM-14`). | V1, V4 |
| C6 | Any extension to Microkit needs matching changes to its SMT and Isabelle abstraction proofs. | Keep the monitor interface platform-independent while developing the core proofs; update Microkit’s SMT and Isabelle abstractions if extended Microkit is adopted. | V1, V6 |
| C7 | The new work has to stay in step with upstream `l4v`, which Proofcraft restructured in September 2026 (the “architecture split”). | Track lag behind upstream `l4v` in commits or releases and rebase theories onto the post-split layout. | V6 |
| C8 | Isabelle’s kernel rejects unsound proof steps but cannot detect a misleading specification or a vacuous theorem. This matters more when proofs are generated by AI. | Enforce zero new axioms/oracles and require a proved non-vacuity witness for every dynamic-policy theorem, checked automatically by `proofs/audit.py`. | V3, V4, AI4, AI5 |

### Proof success criteria

Full success for Strand 2 means all five of the following. Each criterion is measured by the metrics listed; [metrics.md](metrics.md) defines them.

| ID | Criterion | Objectives | Metrics |
| --- | --- | --- | --- |
| S6 | A machine-checked confidentiality theorem covers dynamic tainting, revocation and sanitised declassification, linked by refinement to the implementation. | O6, O7, O8, O9 | V1, V2, V5 |
| S7 | No new axioms are added, and each new dynamic-policy theorem has a non-vacuity witness. | O7, O8 | V3, V4 |
| S8 | Proofs are merged into, or maintained alongside, upstream `l4v`. | O9 | V6 |
| S9 | Clear evidence that AI assistance reduced the human effort needed for the proofs. | O10 | AI1, AI2, AI3, AI4, AI5, AI6 |
| S10 | Open-source proof tooling and benchmarks are adopted by the wider Isabelle and seL4 communities. | O10 | R2 |

R2 is not in the brief’s metric list. It was added so that S10 has a measure.

### How a proof criterion is judged met

A proof criterion moves to `met` in the register only when the `Agentic_seL4` Isabelle session is checked in CI (not just by the static auditor in `proofs/audit.py`) and every linked metric reaches its target.

| Criterion | Evidence needed |
| --- | --- |
| S6 | `THM-01` to `THM-14` proved in Isabelle/HOL (`V1`), `0` remaining `sorry`/`oops` placeholders (`V2`), and CI check time recorded (`V5`). |
| S7 | `V3` at `0` new axioms and `V4` at 100% of dynamic-policy theorems with proved non-vacuity witnesses. |
| S8 | Theories merged into upstream `l4v` or tracked in a maintained companion repository with `V6` lag recorded. |
| S9 | Benchmarks (`AI2`), human-effort comparisons (`AI3`), rejected-attempt rates (`AI4`), complete provenance (`AI5` at 100%) and compute cost (`AI6`) recorded. |
| S10 | At least one group outside the project adopting the proof tooling or benchmarks, recorded under `R2`. |

## Shared outcomes

Both strands contribute to the impact routes in ARIA’s programme thesis:

* **Direct impact**: a verified artefact that users can evaluate against existing sandboxing baselines.
* **Ecosystem impact**: open-source sandbox code and proof tooling that others build on after the programme.
* **Discursive impact**: evidence that formally verified containment of AI agents is achievable, which may shift what the AI safety, security and standards communities attempt.
