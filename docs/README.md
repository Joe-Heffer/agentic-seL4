# Documentation

Welcome to the `agentic-seL4` documentation. The pages below are arranged as a **simple-to-complex** learning path: start with orientation and hands-on quick checks, move through plain-English mental models, and then dive into the runtime sandbox specification, formal proofs and cluster workflows.

## Learning path

```mermaid
flowchart LR
    S1["1. Orientation<br/>README &amp; Getting started"] --> S2["2. Core concepts<br/>Mental models &amp; CDT"]
    S2 --> S3["3. Sandbox &amp; evaluation<br/>Spec, model &amp; scenarios"]
    S2 --> S4["4. Formal verification<br/>Proof spec, theories &amp; prover"]
    S3 --> S5["5. Governance &amp; scale<br/>Plan, metrics, HPC &amp; logs"]
    S4 --> S5
```

### Path from simple to complex

| Stage | Guide | What you will learn | Audience | Prerequisites |
| --- | --- | --- | --- | --- |
| 1 | [Project overview](../README.md) | What `agentic-seL4` is, its two strands and repository layout | Everyone | None |
| 1 | [Getting started](getting-started.md) | Progressive quick start from Python-only checks to seL4, Isabelle and HPC | New contributors | Python 3.11+ for tier 1 |
| 1 | [Primer videos](../videos/README.md) | The main ideas in six short videos, with their scripts | Everyone | None |
| 2 | [Core concepts](concepts.md) | Threat model, capabilities, monotonic taint, revocation clean-up and how invariants become proofs | Readers new to seL4 or formal methods | Stage 1 |
| 2 | [Capabilities and the CDT](capabilities-and-cdt.md) | How `seL4_CNode_*` calls shape the capability derivation tree (CDT) and enable revocation | Developers starting the seL4 tutorials | [Core concepts](concepts.md) |
| 3 | [Sandbox specification](spec/sandbox.md) | Authoritative design of the capability monitor, six operations, clean-up protocol and invariants `I1`–`I8` | Sandbox engineers and reviewers | Stage 2 |
| 3 | [Secure sandbox code](../sandbox/README.md) | Python reference model (`agentic_model`), and the skeleton of the seL4 monitor, tools and boot image | Developers implementing or testing the monitor | [Sandbox specification](spec/sandbox.md) |
| 3 | [Agent-escape evaluation](../evaluation/README.md) | TOML scenario format, multi-backend scoring, leak oracle and safeguarding gates `G1`–`G10` | Security testers and red teamers | [Sandbox specification](spec/sandbox.md) |
| 3 | [Running seL4](running-sel4.md) & [Tutorials](../tutorials/README.md) | Building and booting pinned seL4 tutorials in Docker/QEMU (and cloud sessions) | Developers working with seL4 | Docker (or native toolchain) |
| 4 | [Formal proving specification](spec/proofs.md) | Dynamic policy model, non-interference (`THM-12`), declassification (`THM-08`), `l4v` alignment and axiom discipline | Formal-methods engineers | Stage 2 |
| 4 | [Formal proving work](../proofs/README.md) | Isabelle/HOL theories, static auditor, single-snippet checker and premise search | Proof engineers | [Formal proving specification](spec/proofs.md) |
| 4 | [AI prover orchestrator](../proofs/prover/README.md) & [Provenance](../proofs/provenance/README.md) | Deterministic worker pool, failure taxonomy, frozen benchmarks and AI provenance records (`AI5`) | Tooling and ML researchers | [Formal proving work](../proofs/README.md) |
| 5 | [Project framework](project/README.md) | How [objectives](project/objectives.md), [metrics](project/metrics.md), [`project/plan.toml`](../project/plan.toml) and the generated [progress report](project/progress.md) connect | Maintainers and reviewers | Stage 1 |
| 5 | [HPC workflows](../hpc/README.md) & [Docker worker pool](../proofs/docker/README.md) | Containerised Isabelle server pools and reproducible Snakemake/Slurm sweeps on Stanage | Infrastructure and experiment runners | Stage 4 |
| 5 | [Agent activity log](../agentlog/README.md) & [Benchmarks](../benchmarks/README.md) | Observing coding and prover agents (`make agents`) and storing benchmark suites/results | Operators and contributors | Stage 1 |

For the research literature behind the design, see [Related work](related-work.md); for authoritative upstream documentation, tools and benchmarks, see [External resources and further reading](resources.md).

## Lookup by task

| I want to… | Start here |
| --- | --- |
| See what is planned, in progress and blocked | [GitHub project](https://github.com/users/Joe-Heffer/projects/1) |
| Run all fast checks without Docker or Isabelle | [Getting started — Tier 1](getting-started.md#tier-1-python-only-no-docker-or-isabelle) |
| Understand why seL4 and dynamic tainting are used | [Core concepts](concepts.md) |
| Read the research literature behind the design | [Related work](related-work.md) |
| Run the `capabilities` or `ipc` seL4 tutorial | [Getting started — Tier 2](getting-started.md#tier-2-sel4-tutorials-with-docker-and-qemu) and [Running seL4](running-sel4.md) |
| Red-team the sandbox, or see what no test covers yet | [Red-teaming proposal](proposals/red-teaming.md) |
| Run an agent that a language model drives, or see why it is built this way | [The agent image](../sandbox/README.md#the-agent-image) and [Hosting an LLM agent](proposals/agent-hosting.md) |
| Measure the prover on lemmas its model has not seen | [Held-out benchmark protocol](proposals/holdout-protocol.md) |
| Choose or set up hardware for performance figures | [Performance hardware proposal](proposals/performance-hardware.md) |
| Write a new agent-escape scenario | [Agent-escape evaluation](../evaluation/README.md#scenario-format) |
| Inspect or change the monitor’s C interface | [`sandbox/monitor/include/agentic/monitor.h`](../sandbox/monitor/include/agentic/monitor.h) and [Sandbox specification](spec/sandbox.md) |
| Check a single Isabelle snippet or search `l4v`/AFP facts | [Formal proving work](../proofs/README.md#checking-one-snippet) and [Searching for facts](../proofs/README.md#searching-for-facts) |
| Run the AI proof harness in offline mock mode | [AI prover orchestrator](../proofs/prover/README.md#usage) |
| Record progress, a measurement or a red-team finding | [Project framework — Routine changes](project/README.md#routine-changes) |
| Change a design specification | [Specifications guide](spec/README.md#changing-a-specification) |
| Launch a reproducible sweep on Stanage HPC | [HPC workflows](../hpc/README.md) and [Stanage scripts](../hpc/stanage/README.md) |
| Look up seL4, Isabelle/HOL, AFP or benchmark references | [External resources](resources.md) |

## Building the documentation site

The repository’s Markdown guides are published to GitHub Pages with [MkDocs Material](https://squidfunk.github.io/mkdocs-material/). To preview or build the site locally:

```sh
pip install -r docs-site/requirements.txt
make docs-serve   # stage Markdown, rewrite links and serve with live reload
make docs         # validate and build strictly into site/
```

Without installing MkDocs, `make test` still verifies all staged sources, rewritten links, `#anchors` and `mkdocs.yml` navigation coverage via [`scripts/build_docs.py`](../scripts/build_docs.py).

## Repository conventions

* **Living specifications**: files under [`docs/spec/`](spec/README.md) describe the system as it is now and are updated in the same pull request as the code, model or scenarios they affect.
* **Generated progress report**: never edit [`docs/project/progress.md`](project/progress.md) by hand; run `make progress` after changing [`project/plan.toml`](../project/plan.toml), the reference model, scenarios or proofs.
* **External links**: curated references are collected in [resources.md](resources.md) and linked inline where concepts first appear.
