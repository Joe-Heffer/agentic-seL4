# Secure seL4 interaction with AI agents

> [!IMPORTANT]
> **This repository has moved to [Joe-Heffer-Shef/agentic-seL4](https://github.com/Joe-Heffer-Shef/agentic-seL4).** This copy is no longer updated.

_ARIA Trust Everything, Everywhere: Safeguarded AI._

[![CI](https://github.com/Joe-Heffer-Shef/agentic-seL4/actions/workflows/ci.yml/badge.svg)](https://github.com/Joe-Heffer-Shef/agentic-seL4/actions/workflows/ci.yml)
[![Citations](https://github.com/Joe-Heffer-Shef/agentic-seL4/actions/workflows/citations.yml/badge.svg)](https://github.com/Joe-Heffer-Shef/agentic-seL4/actions/workflows/citations.yml)
[![DeepWiki](https://img.shields.io/badge/DeepWiki-Joe--Heffer--Shef%2Fagentic--seL4-blue.svg?logo=data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAACwAAAAyCAYAAAAnWDnqAAAAAXNSR0IArs4c6QAAA05JREFUaEPtmUtyEzEQhtWTQyQLHNak2AB7ZnyXZMEjXMGeK/AIi+QuHrMnbChYY7MIh8g01fJoopFb0uhhEqqcbWTp06/uv1saEDv4O3n3dV60RfP947Mm9/SQc0ICFQgzfc4CYZoTPAswgSJCCUJUnAAoRHOAUOcATwbmVLWdGoH//PB8mnKqScAhsD0kYP3j/Yt5LPQe2KvcXmGvRHcDnpxfL2zOYJ1mFwrryWTz0advv1Ut4CJgf5uhDuDj5eUcAUoahrdY/56ebRWeraTjMt/00Sh3UDtjgHtQNHwcRGOC98BJEAEymycmYcWwOprTgcB6VZ5JK5TAJ+fXGLBm3FDAmn6oPPjR4rKCAoJCal2eAiQp2x0vxTPB3ALO2CRkwmDy5WohzBDwSEFKRwPbknEggCPB/imwrycgxX2NzoMCHhPkDwqYMr9tRcP5qNrMZHkVnOjRMWwLCcr8ohBVb1OMjxLwGCvjTikrsBOiA6fNyCrm8V1rP93iVPpwaE+gO0SsWmPiXB+jikdf6SizrT5qKasx5j8ABbHpFTx+vFXp9EnYQmLx02h1QTTrl6eDqxLnGjporxl3NL3agEvXdT0WmEost648sQOYAeJS9Q7bfUVoMGnjo4AZdUMQku50McDcMWcBPvr0SzbTAFDfvJqwLzgxwATnCgnp4wDl6Aa+Ax283gghmj+vj7feE2KBBRMW3FzOpLOADl0Isb5587h/U4gGvkt5v60Z1VLG8BhYjbzRwyQZemwAd6cCR5/XFWLYZRIMpX39AR0tjaGGiGzLVyhse5C9RKC6ai42ppWPKiBagOvaYk8lO7DajerabOZP46Lby5wKjw1HCRx7p9sVMOWGzb/vA1hwiWc6jm3MvQDTogQkiqIhJV0nBQBTU+3okKCFDy9WwferkHjtxib7t3xIUQtHxnIwtx4mpg26/HfwVNVDb4oI9RHmx5WGelRVlrtiw43zboCLaxv46AZeB3IlTkwouebTr1y2NjSpHz68WNFjHvupy3q8TFn3Hos2IAk4Ju5dCo8B3wP7VPr/FGaKiG+T+v+TQqIrOqMTL1VdWV1DdmcbO8KXBz6esmYWYKPwDL5b5FA1a0hwapHiom0r/cKaoqr+27/XcrS5UwSMbQAAAABJRU5ErkJggg==)](https://deepwiki.com/Joe-Heffer-Shef/agentic-seL4)

> [!NOTE]
> **This is not the official Agentic-seL4 research project repository or website.** I am a collaborator who has not yet started work on the project. This is my own preparation for it. The designs, objectives, plans and progress reports here are mine to learn and experiment with, and do not represent the project or its partners.

_**A sandbox for exploring safeguarded AI agents in environments based on the [seL4 microkernel](https://sel4.systems/).**_

The Agentic-seL4 research project aims to extend seL4 so that AI agents can be given capabilities and permissions that are both secure and formally verified. It is a collaboration between the Universities of Surrey, Sheffield and Melbourne funded through [ARIA’s Safeguarded AI programme](https://www.aria.org.uk/programme-safeguarded-ai/) ([University of Surrey announcement](https://www.surrey.ac.uk/news/surrey-leads-ps32m-project-collaboration-sheffield-and-melbourne-develop-provably-secure-sandbox-ai), [ARIA introduction video](https://www.youtube.com/watch?v=D-W5iO245EQ)). The work here follows two strands: the **secure sandbox** that contains agents and enforces their permissions at run time, and the **formal proving work** in [Isabelle/HOL](https://isabelle.in.tum.de/). This repository holds:

* the project framework: [objectives and success criteria](docs/project/objectives.md), [progress metrics](docs/project/metrics.md) and a generated [progress report](docs/project/progress.md), all driven by the register in [`project/plan.toml`](project/plan.toml);
* the [sandbox specification](docs/spec/sandbox.md) and an executable [reference model](sandbox/) of the capability monitor;
* the [formal proving specification](docs/spec/proofs.md), Isabelle/HOL starter theories and a static proof auditor in [`proofs/`](proofs/);
* an [agent-escape scenario suite](evaluation/) covering prompt injection, data exfiltration, tool misuse, privilege escalation and revocation clean-up;
* tooling for the official [seL4 tutorials](https://github.com/seL4/sel4-tutorials), starting with **capabilities** and **IPC**, built and booted in [QEMU](https://www.qemu.org/).

## Progress summary

<!-- `make progress` writes what is between these two comments. -->
<!-- headline -->
[![0/10 success criteria met. 5 in progress · proposed criteria](https://raw.githubusercontent.com/Joe-Heffer-Shef/agentic-seL4/main/docs/project/badges/criteria.svg)](https://github.com/Joe-Heffer-Shef/agentic-seL4/blob/main/docs/project/progress.md#at-a-glance)
[![6/6 kernel conditions proved. Confidentiality needs all of them](https://raw.githubusercontent.com/Joe-Heffer-Shef/agentic-seL4/main/docs/project/badges/kernel.svg)](https://github.com/Joe-Heffer-Shef/agentic-seL4/blob/main/docs/project/progress.md#at-a-glance)
[![0/8 expert reviews done. Of definitions and assumptions](https://raw.githubusercontent.com/Joe-Heffer-Shef/agentic-seL4/main/docs/project/badges/reviews.svg)](https://github.com/Joe-Heffer-Shef/agentic-seL4/blob/main/docs/project/progress.md#at-a-glance)
[![21/24 of our own attacks contained. seL4 in QEMU · 3 known limits](https://raw.githubusercontent.com/Joe-Heffer-Shef/agentic-seL4/main/docs/project/badges/containment.svg)](https://github.com/Joe-Heffer-Shef/agentic-seL4/blob/main/docs/project/progress.md#at-a-glance)
[![81–82% of AI agent runs did the task. 91–98% without the policy](https://raw.githubusercontent.com/Joe-Heffer-Shef/agentic-seL4/main/docs/project/badges/usefulness.svg)](https://github.com/Joe-Heffer-Shef/agentic-seL4/blob/main/docs/project/progress.md#at-a-glance)
[![0/3 real-world tests done. Hardware, outsiders, containers](https://raw.githubusercontent.com/Joe-Heffer-Shef/agentic-seL4/main/docs/project/badges/trials.svg)](https://github.com/Joe-Heffer-Shef/agentic-seL4/blob/main/docs/project/progress.md#at-a-glance)

| Question | Now | What limits it |
| --- | --- | --- |
| How close is it to finished? | 0/10 success criteria met, 5 in progress | The criteria are proposals. The project team has not agreed what “finished” means ([#124](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/124)) |
| Is it proved from the policy down to seL4? | 6/6 conditions on the kernel are proved of seL4’s specification, under assumptions of their own. 0 are still assumed. 18/18 planned theorems are proved, with 0 gaps (`sorry`) and 0 added axioms | The theorem count covers only what was planned, and grows with the plan. Confidentiality for the C code and the kernel together needs every condition. Timing is not covered, and the compiler and hardware are trusted |
| Have experts checked it? | 0/8 reviews done | Isabelle checks the proofs. Only a person can check that the definitions and assumptions say what we mean |
| Does it contain a hostile agent? | 21/24 (88%) of our own test attacks contained on seL4. 3 got through: 3 by documented limits, 0 unexpected | The project wrote the attacks, so they show that known cases work and not that unknown ones would. They ran in QEMU |
| Can an AI agent still do its work? | Tasks done by real models on seL4. claude-haiku-5.5: 132/160 (82%) of runs, against 145/160 (91%) without the policy; qwen4-35b-a3b: 130/160 (81%) of runs, against 156/160 (98%) without the policy | The tasks are few and short, the project wrote them, and the models are small |
| Does it hold up in real conditions? | 0/3 tests done: run on a real board, with latency and overhead measured (open); attack by people outside the project (open); an attack that beats a container and fails on seL4 (open) | Until these are done, there are no performance figures, and no evidence that it stops attacks that containers do not |

**Full marks would not mean that the research problem is solved.** They would mean that this design has a reviewed proof, under stated assumptions, and has survived the tests listed here. They would not rule out timing leaks, faults in the hardware, or attacks that nobody has tried.
<!-- /headline -->

## Documentation and learning path

> [!NOTE]
> Please get in touch or use the [interactive documentation](https://deepwiki.com/Joe-Heffer-Shef/agentic-seL4) to ask questions.

New to the project? Read the [documentation site](https://joe-heffer-shef.github.io/agentic-seL4/) on GitHub Pages, or follow the progressive path from simple to complex in the [documentation hub](docs/README.md):

```mermaid
flowchart LR
    A["Getting started<br/>(Python-only to seL4)"] --> B["Core concepts<br/>(Threat model &amp; CDT)"]
    B --> C["Specifications<br/>(Sandbox &amp; proofs)"]
    C --> D["Subsystems &amp; scale<br/>(Evaluation, prover &amp; HPC)"]
```

* **Start here:** [Getting started](docs/getting-started.md) — tiered quick start (Python-only checks first, then Docker/QEMU, Isabelle and HPC).
* **Understand the design:** [Core concepts](docs/concepts.md) and [Capabilities and the CDT](docs/capabilities-and-cdt.md).
* **Go deep:** [Sandbox specification](docs/spec/sandbox.md) and [Formal proving specification](docs/spec/proofs.md).
* **External reading:** [Curated external resources](docs/resources.md) (seL4, Isabelle/HOL, AFP, AgentDojo, InjecAgent and ARIA Safeguarded AI).

## Project framework

```sh
make test          # scripts, reference model, scenarios, proof auditor and progress report
make audit-proofs  # check Isabelle theories for axioms, sorries, witnesses, changed statements and AI provenance
make scenarios     # run the agent-escape scenarios against the reference model
make progress      # regenerate the progress report and the figures above after changing the register or scenarios
```

The [GitHub issues](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues) have the plan and what is left to do.

These need Python 3.11 or later and nothing else: no Docker, Isabelle or seL4 sources. See [docs/project/README.md](docs/project/README.md) for how objectives, criteria, metrics and the report fit together.

Optional [pre-commit](https://pre-commit.com) hooks run quick file checks, ShellCheck, actionlint and markdownlint on staged files. Set them up with `scripts/setup-env.sh`, which Claude Code cloud sessions and the devcontainer run automatically.

## seL4 tutorials

### How it runs

Everything runs inside the official seL4 build image, `trustworthysystems/camkes` (cross-compilers, CMake, Ninja, QEMU, `repo`, capDL tool). Sources are fetched from a pinned manifest into `workspace/`, which is not committed. The manifest is vendored from upstream under its own BSD-2-Clause header; the rest of the repository is under the licence in `LICENSE`. See [docs/running-sel4.md](docs/running-sel4.md) for the reasoning.

* **GitHub Actions** (`sel4-smoke.yml`) runs a smoke test every night, and on pull requests that touch `scripts/sel4.sh`, `scripts/check_run.py`, the manifest, the sandbox image’s sources or the workflow itself. It can also be started by hand. It fetches the pinned sources, then builds the official `capabilities` solution and boots it in QEMU. Compiler output is cached with ccache between runs. It does not check your solutions in `tutorials/`; run `make check TUT=<name>` locally for that.
* **Docker locally**: `make` targets wrap `docker run`.
* **Dev container or Codespaces**: `.devcontainer/` uses the same image.

### Quick start

```sh
make fetch                      # download the pinned seL4 sources (once)
make init TUT=capabilities      # generate the tutorial; copies src/main.c into tutorials/capabilities/
# edit tutorials/capabilities/src/main.c
make simulate TUT=capabilities  # build and boot in QEMU (quit with Ctrl-a then x)
make check TUT=capabilities     # build, boot and compare against the expected output
```

Other targets:

* `make check-start TUT=ipc` checks the unmodified starting code, which is meant to fail, so only its expected output is compared.
* `make check-solution TUT=ipc` runs the strict check against the official solution.
* `make solution TUT=ipc` puts the official solution in `workspace/ipc/`. Your copy is not touched.
* `make test-solution TUT=ipc` runs the upstream test of the official solution.
* `make shell` opens a shell in the build container.
* `make test` runs the quick checks listed under [Project framework](#project-framework), including that the Makefile and `sel4.sh` offer the same commands.

`scripts/sel4.sh help` lists every command. Set `SEL4_PLAT=zynq7000` for the tutorials on 32-bit Arm instead of x86-64 (`pc99`), or `SEL4_PLAT=bcm2711` for the sandbox on a Raspberry Pi 4 (AArch64), with `SEL4_KERNEL=verified` for seL4’s verified configuration.

## Layout

| Path | Purpose |
| --- | --- |
| `sel4/tutorials-manifest.xml` | Pinned `repo` manifest for the tutorial sources |
| `scripts/sel4.sh` | Fetch, generate, build, simulate and check |
| `scripts/check_run.py` | Boots a built tutorial and decides pass or fail (stricter than upstream’s `check`) |
| `.pre-commit-config.yaml` | Git pre-commit hooks, installed by `scripts/setup-env.sh` |
| `scripts/test.sh` | Fast checks of the scripts, reference model, scenarios and progress report |
| `scripts/progress.py` | Validates the register and writes the progress report, and the badges and figures at the top of this page |
| `project/plan.toml` | Register of objectives, success criteria, metrics and the status of planned work |
| `sandbox/` | Reference model of the capability monitor, and a skeleton of the seL4 system: monitor, supervisor, agent, tools and boot image |
| `evaluation/` | Agent-escape scenarios and their runner |
| `benchmarks/` | Frozen proving and retrieval benchmark suites (`proving/`, `retrieval/`) and the plan and checker for P1/P2 performance results (`sandbox/`) |
| `proofs/` | Formal proving strand: Isabelle/HOL starter theories, provenance records and static auditor |
| `agentlog/` | Activity log showing what the project’s AI agents are doing (`make agents`) |
| `hpc/` | Snakemake HPC orchestration workflow, profiles and Stanage Slurm + Apptainer scripts |
| `tutorials/<name>/` | Your solutions, copied over the generated tutorial before each build |
| `docs/project/` | Objectives, metrics and the generated progress report |
| `docs/spec/` | Specifications of the sandbox design, changed alongside the code |
| `docs/related-work.md` | Research the design builds on, with references |
| `docs/references.bib` | Those references in BibTeX |
| `CHANGELOG.md` | What each release contains, and what its proofs do and do not show |
| `CITATION.cff` | How to cite this repository, and the work it builds on directly |
| `docs/literature/` | Literature search prompts, and templates for search reports and paper summaries |
| `docs/` | [Documentation hub](docs/README.md): getting started, concepts, running seL4, capabilities and external resources |
| `docs-site/`, `mkdocs.yml` | GitHub Pages documentation site configuration, landing page, assets and MkDocs hook |
| `scripts/build_docs.py` | Stages Markdown, rewrites relative links, validates anchors/nav and runs MkDocs |
| `.github/workflows/` | CI (`ci.yml`, which calls the linting, Isabelle, C refinement, seL4, documentation and citation workflows), documentation site deployment, Dependabot auto-merge |
| `scripts/ci_plan.py` | Decides which parts of CI a change needs |
| `videos/` | Six short primer videos: narration, drawings and renderer |
| `workspace/` | Downloaded sources and build output (git-ignored) |

## AI usage

This repository uses AI coding assistants: Anthropic's Claude models (Opus 5.5/5.6 and Sonnet 5.5/5.6 via Claude Code) and Gemini Neon for code, documentation, and formal proving work. See [`proofs/provenance/`](proofs/provenance/) for proof provenance records and [`agentlog/`](agentlog/) for the activity log. AI tools are not listed as authors in [`CITATION.cff`](CITATION.cff).

## Acknowledgements

The Agentic-seL4 research project, and the ideas behind this preparation for it, belong to the project team: Professor Brijesh Dongol (University of Surrey), who leads it, Andrei Popescu (University of Sheffield), Toby Murray (University of Melbourne) and [their colleagues](https://agentic-sel4.github.io). It is funded by the [Advanced Research + Invention Agency (ARIA)](https://www.aria.org.uk/programme-safeguarded-ai/) through its Safeguarded AI programme. This credits their work and does not mean that they have reviewed or endorsed this repository.

[`CITATION.cff`](CITATION.cff) says how to cite this repository, and lists the software, proofs and papers that it builds on directly. [Related work](docs/related-work.md) covers the wider research.

## Notes

* The container runs as root, but `scripts/sel4.sh` returns ownership of `workspace/` and `tutorials/` to your user when each command ends. If a run is killed, some files may stay root-owned; `make clean` removes the generated ones.
* The image is amd64 only. On Apple Silicon it runs under emulation and is slow; Actions or Codespaces may be quicker.
