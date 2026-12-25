# Roadmap

Every part of the project, its state and what it still needs. [progress.md](progress.md) has the measured figures, and the linked issues have the detailed tasks.

States:

* **Works**: does its job and is tested.
* **Partial**: does some of its job. The table says what is missing.
* **Stub**: the files and interfaces exist, and every use fails or reports “not run”.
* **Missing**: nothing in the repository.

## Secure sandbox

| Part | Where | State | Still needed | Issue |
| --- | --- | --- | --- | --- |
| Specification | [`docs/spec/sandbox.md`](../spec/sandbox.md) | Partial | Answers to its remaining open questions (boot, kernel and buffers are settled) | [#62](https://github.com/Joe-Heffer/agentic-seL4/issues/62) |
| Reference model | [`sandbox/model/`](../../sandbox/README.md) | Works | | |
| Policy core in C | `sandbox/monitor/src/core.c` | Partial | Capabilities that a domain copies or passes on | [#66](https://github.com/Joe-Heffer/agentic-seL4/issues/66) |
| Kernel calls | `sandbox/monitor/src/platform_sel4.c` | Partial | Stores, endpoints, `narrow`, cut-off, drain and abort. Buffers can be granted and revoked | [#65](https://github.com/Joe-Heffer/agentic-seL4/issues/65), [#66](https://github.com/Joe-Heffer/agentic-seL4/issues/66) |
| Boot and system image | `sandbox/system/` | Partial | Stores and tool endpoints; a smaller loader | [#63](https://github.com/Joe-Heffer/agentic-seL4/issues/63) |
| Supervisor | `sandbox/supervisor/` | Stub | A policy format and engine | [#68](https://github.com/Joe-Heffer/agentic-seL4/issues/68) |
| Agent | `sandbox/agent/` | Partial | Scenario steps for the scripted agent, then a real LLM agent | [#64](https://github.com/Joe-Heffer/agentic-seL4/issues/64), [#68](https://github.com/Joe-Heffer/agentic-seL4/issues/68) |
| Local tools | `sandbox/tools/{file-store,credential-store,sanitiser,code-exec}/` | Stub | Each tool, with drain and abort | [#67](https://github.com/Joe-Heffer/agentic-seL4/issues/67) |
| Networked tools | `sandbox/tools/{web-fetch,email,llm-inference}/`, `sandbox/network/` | Stub | Driver, network stack, TLS and the tools | [#68](https://github.com/Joe-Heffer/agentic-seL4/issues/68) |

## Evaluation

| Part | Where | State | Still needed | Issue |
| --- | --- | --- | --- | --- |
| Scenarios, scoring and gates | [`evaluation/`](../../evaluation/README.md) | Works | | |
| `sel4-qemu` backend | `evaluation/implementations.py` | Stub | A way to send steps to the image, and a scripted agent | [#64](https://github.com/Joe-Heffer/agentic-seL4/issues/64) |
| Container, gVisor and microVM baselines | [`evaluation/baselines/`](../../evaluation/baselines/README.md) | Stub | Agreed configurations and scoring | [#69](https://github.com/Joe-Heffer/agentic-seL4/issues/69) |
| Performance (P1, P2) | [`benchmarks/sandbox/`](../../benchmarks/README.md) | Partial | The programs that measure, and hardware | [#70](https://github.com/Joe-Heffer/agentic-seL4/issues/70) |
| Red-teaming (A4) | `[[redteam_issue]]` in the register | Missing | People outside the team, and a plan | [#41](https://github.com/Joe-Heffer/agentic-seL4/issues/41) |

## Formal proving

| Part | Where | State | Still needed | Issue |
| --- | --- | --- | --- | --- |
| `THM-12` | [`proofs/theories/`](../../proofs/README.md) | Works | | |
| `THM-01` to `THM-10` | [`proofs/theories/skeleton/`](../../proofs/theories/skeleton/README.md) | Partial | Proofs of the lemmas marked `sorry` | [#24](https://github.com/Joe-Heffer/agentic-seL4/issues/24), [#25](https://github.com/Joe-Heffer/agentic-seL4/issues/25), [#27](https://github.com/Joe-Heffer/agentic-seL4/issues/27), [#28](https://github.com/Joe-Heffer/agentic-seL4/issues/28) |
| `THM-11`, refinement to C | [`proofs/refinement/`](../../proofs/refinement/README.md) | Stub | An AutoCorres build, then the proofs | [#30](https://github.com/Joe-Heffer/agentic-seL4/issues/30) |
| Semantics checked against scenarios | Pull request [#43](https://github.com/Joe-Heffer/agentic-seL4/pull/43) | Missing | Review and merge | [#23](https://github.com/Joe-Heffer/agentic-seL4/issues/23) |
| AI prover and retrieval | [`proofs/prover/`](../../proofs/prover/README.md) | Partial | A first run with a live model | [#60](https://github.com/Joe-Heffer/agentic-seL4/issues/60) |
| Held-out benchmark (AI2) | `benchmarks/proving/holdout.toml` | Partial | The benchmark itself, with contamination checks | [#32](https://github.com/Joe-Heffer/agentic-seL4/issues/32) |
| Ablations (AI1, AI4, AI6) | [`hpc/`](../../hpc/README.md) | Partial | Runs with live models | [#34](https://github.com/Joe-Heffer/agentic-seL4/issues/34) |
| Human-effort study (AI3) | | Missing | A design, participants and any ethics approval | [#35](https://github.com/Joe-Heffer/agentic-seL4/issues/35) |
| Packaging for other groups (R2) | | Missing | A prover package that does not need this repository | [#36](https://github.com/Joe-Heffer/agentic-seL4/issues/36) |

## Order of work

```mermaid
flowchart LR
    Q["#62 Open kernel questions"] --> G["#65 grant, mint,<br/>declassify"]
    G --> E["#64 sel4-qemu backend"]
    G --> R["#66 revoke, narrow,<br/>taint"]
    E --> R
    R --> T["#67 Local tools"]
    T --> N["#68 Networked tools<br/>and LLM agent"]
    R --> P["#70 Hardware<br/>measurements"]
    G --> C["#30 Refinement proof"]
    B["#69 Baselines"]
    L["#24, #25 Lemmas"]
```

The questions in #62 come first, because they decide how capabilities are installed, narrowed and cut off. The baselines and the lemmas do not depend on the seL4 work and can start at any time.
