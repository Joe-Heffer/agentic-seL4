# External resources and further reading

A curated list of upstream documentation, repositories, tools and benchmarks relevant to `agentic-seL4`, ordered roughly from introductory to advanced within each section. For the research literature the design builds on, see [Related work](related-work.md).

## Project announcements and talks

* [Safeguarded AI formal methods sprint team: Sheffield, Surrey + Melbourne introduce Agentic-seL4 (YouTube)](https://www.youtube.com/watch?v=D-W5iO245EQ) (ARIA, December 2026) — short video introducing the project, dynamic permissions and formal verification goals.
* [Surrey leads £3.2m project in collaboration with Sheffield and Melbourne to develop provably secure sandbox for AI agents](https://www.surrey.ac.uk/news/surrey-leads-ps32m-project-collaboration-sheffield-and-melbourne-develop-provably-secure-sandbox-ai) (University of Surrey, 15 October 2026) — press release covering the £3.2 million+ ARIA Safeguarded AI (TA2 Cybersecurity) grant led by Professor Brijesh Dongol.

## seL4 and capability-based microkernels

* [seL4 homepage](https://sel4.systems/) — overview of the verified microkernel, its ecosystem and publications.
* [seL4 Documentation Hub](https://docs.sel4.systems/) — entry point for kernel concepts, build tools and platform guides.
* [seL4 Tutorials](https://docs.sel4.systems/Tutorials/) and [`seL4/sel4-tutorials`](https://github.com/seL4/sel4-tutorials) — hands-on exercises including the `capabilities` and `ipc` tutorials used in this repository.
* [seL4 Reference Manual (PDF)](https://sel4.systems/Info/Docs/seL4-manual-latest.pdf) — authoritative specification of system calls, CNodes, capabilities, IPC and MCS reply objects (always verify C calls against this or the pinned `workspace/` sources).
* [seL4 Microkit](https://github.com/seL4/microkit) — lightweight static system framework for seL4, noted as the expected adoption path once dynamic capabilities are supported (challenge `C1`).
* [CAmkES](https://docs.sel4.systems/projects/camkes/) — component architecture framework for seL4 systems (referenced for comparison in [sandbox.md](spec/sandbox.md#platform-c1)).
* [capDL](https://docs.sel4.systems/projects/capdl/) — capability distribution language used to describe the initial state of seL4 systems and tutorials.
* [`seL4/seL4-CAmkES-L4v-dockerfiles`](https://github.com/seL4/seL4-CAmkES-L4v-dockerfiles) — source for the `trustworthysystems/camkes` Docker image used by our scripts and CI.
* [`seL4/sel4-tutorials-manifest`](https://github.com/seL4/sel4-tutorials-manifest) — upstream `repo` manifest mirrored and pinned in [`sel4/tutorials-manifest.xml`](../sel4/tutorials-manifest.xml).

## Formal verification and Isabelle/HOL

* [Isabelle/HOL](https://isabelle.in.tum.de/) — the interactive theorem prover used for Strand 2 (`Isabelle2025-2`).
* [Isabelle documentation](https://isabelle.in.tum.de/documentation.html) — official manuals covering Isar, Sledgehammer, Nitpick and the Isabelle server protocol.
* [Concrete Semantics (Nipkow & Klein)](http://concrete-semantics.org/) — free introductory textbook for learning Isabelle/HOL.
* [Archive of Formal Proofs (AFP)](https://www.isa-afp.org/) — curated library of Isabelle/HOL developments indexed by `proofs.prover search`.
* [AFP: Bounded-Deducibility Security](https://isa-afp.org/entries/Bounded_Deducibility_Security.html) — formalisation of declassification bounds and triggers. `THM-08` (sanitised release) draws on it but does not import it.
* [`seL4/l4v`](https://github.com/seL4/l4v) — official seL4 verification proofs in Isabelle/HOL (tracked for upstream alignment under challenge `C7` and metric `V6`).
* [`seL4/verification-manifest`](https://github.com/seL4/verification-manifest) — pinned manifest tracking compatible versions of `isabelle`, `l4v` and `seL4`.
* [Proofcraft](https://proofcraft.systems/) — formal verification partner maintaining upstream `l4v` and collaborating on `agentic-seL4`.

## AI agent security and benchmarks

* [ARIA Safeguarded AI programme](https://www.aria.org.uk/programme-safeguarded-ai/) — the UK funding programme supporting `agentic-seL4` within the TA2 Cybersecurity track.
* [AgentDojo](https://github.com/ethz-spylab/agentdojo) — dynamic benchmark for evaluating prompt injection attacks and utility trade-offs in LLM agents; inspires scenarios in [`evaluation/scenarios/`](../evaluation/README.md).
* [InjecAgent](https://github.com/uiuc-kang-lab/InjecAgent) — benchmark of indirect prompt injection attacks against tool-integrated LLM agents.

## Sandboxing baselines and tooling

* [Firecracker](https://firecracker-microvm.github.io/) — lightweight microVM sandbox planned as a comparison baseline (`microvm` backend, metric `P2`).
* [gVisor](https://gvisor.dev/) — application-kernel container sandbox planned as a comparison baseline (`container` backend, metric `P2`).
* [QEMU](https://www.qemu.org/) — machine emulator used to boot and test seL4 tutorials and prototypes (`pc99` and `zynq7000`).
* [Snakemake](https://snakemake.readthedocs.io/) — workflow engine powering reproducible experiment sweeps in [`hpc/`](../hpc/README.md).
* [Apptainer](https://apptainer.org/) — rootless container runtime used on HPC worker nodes.
* [Slurm](https://slurm.schedmd.com/) — cluster workload manager used by `hpc/stanage/*.sbatch`.
* [University of Sheffield Stanage HPC documentation](https://docs.hpc.shef.ac.uk/en/latest/stanage/) — hardware queues, storage quotas and Apptainer guidance for the cluster targeted by [`hpc/stanage/`](../hpc/stanage/README.md).

---

**Navigation:** [Documentation hub](README.md) | [Core concepts](concepts.md) | [Getting started](getting-started.md)
