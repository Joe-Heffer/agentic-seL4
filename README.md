# agentic-seL4

> **This is not the official Agentic-seL4 research project repository or website.** I am a collaborator who has not yet started work on the project. This is my own preparation for it. The designs, objectives, plans and progress reports here are mine to learn and experiment with, and do not represent the project or its partners.

A sandbox for exploring safeguarded AI agents in environments based on the [seL4 microkernel](https://sel4.systems/).

The Agentic-seL4 research project aims to extend seL4 so that AI agents can be given capabilities and permissions that are both secure and formally verified. It is a collaboration between the Universities of Surrey, Sheffield and Melbourne funded through [ARIA’s Safeguarded AI programme](https://www.aria.org.uk/programme-safeguarded-ai/) ([University of Surrey announcement](https://www.surrey.ac.uk/news/surrey-leads-ps32m-project-collaboration-sheffield-and-melbourne-develop-provably-secure-sandbox-ai), [ARIA introduction video](https://www.youtube.com/watch?v=D-W5iO245EQ)). The work here follows two strands: the **secure sandbox** that contains agents and enforces their permissions at run time, and the **formal proving work** in [Isabelle/HOL](https://isabelle.in.tum.de/). This repository holds:

* the project framework: [objectives and success criteria](docs/project/objectives.md), [progress metrics](docs/project/metrics.md) and a generated [progress report](docs/project/progress.md), all driven by the register in [`project/plan.toml`](project/plan.toml);
* the [sandbox specification](docs/spec/sandbox.md) and an executable [reference model](sandbox/) of the capability monitor;
* the [formal proving specification](docs/spec/proofs.md), Isabelle/HOL starter theories and a static proof auditor in [`proofs/`](proofs/);
* an [agent-escape scenario suite](evaluation/) covering prompt injection, data exfiltration, tool misuse, privilege escalation and revocation clean-up;
* tooling for the official [seL4 tutorials](https://github.com/seL4/sel4-tutorials), starting with **capabilities** and **IPC**, built and booted in [QEMU](https://www.qemu.org/).

## Documentation and learning path

New to the project? Read the [documentation site](https://joe-heffer.github.io/agentic-seL4/) on GitHub Pages, or follow the progressive path from simple to complex in the [documentation hub](docs/README.md):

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
make progress      # regenerate docs/project/progress.md after changing the register or scenarios
```

The [GitHub project](https://github.com/users/Joe-Heffer/projects/1) has the plan and what is left to do.

These need Python 3.11 or later and nothing else: no Docker, Isabelle or seL4 sources. See [docs/project/README.md](docs/project/README.md) for how objectives, criteria, metrics and the report fit together.

Optional [pre-commit](https://pre-commit.com) hooks run quick file checks, ShellCheck, actionlint and markdownlint on staged files. Set them up with `scripts/setup-env.sh`, which Claude Code cloud sessions and the devcontainer run automatically.

## seL4 tutorials

### How it runs

Everything runs inside the official seL4 build image, `trustworthysystems/camkes` (cross-compilers, CMake, Ninja, QEMU, `repo`, capDL tool). Sources are fetched from a pinned manifest into `workspace/`, which is not committed. The manifest is vendored from upstream under its own BSD-2-Clause header; the rest of the repository is under the licence in `LICENSE`. See [docs/running-sel4.md](docs/running-sel4.md) for the reasoning.

* **GitHub Actions** (`sel4-smoke.yml`) runs a smoke test on pull requests, and on pushes to `main`, that touch `scripts/sel4.sh`, `scripts/check_run.py`, the manifest, the sandbox image’s sources or the workflow itself. It can also be started by hand. It fetches the pinned sources, then builds the official `capabilities` solution and boots it in QEMU. Compiler output is cached with ccache between runs. It does not check your solutions in `tutorials/`; run `make check TUT=<name>` locally for that.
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

`scripts/sel4.sh help` lists every command. Set `SEL4_PLAT=zynq7000` for 32-bit Arm instead of x86-64 (`pc99`).

## Layout

| Path | Purpose |
| --- | --- |
| `sel4/tutorials-manifest.xml` | Pinned `repo` manifest for the tutorial sources |
| `scripts/sel4.sh` | Fetch, generate, build, simulate and check |
| `scripts/check_run.py` | Boots a built tutorial and decides pass or fail (stricter than upstream’s `check`) |
| `.pre-commit-config.yaml` | Git pre-commit hooks, installed by `scripts/setup-env.sh` |
| `scripts/test.sh` | Fast checks of the scripts, reference model, scenarios and progress report |
| `scripts/progress.py` | Validates the register and writes the progress report |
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
| `docs/` | [Documentation hub](docs/README.md): getting started, concepts, running seL4, capabilities and external resources |
| `docs-site/`, `mkdocs.yml` | GitHub Pages documentation site configuration, landing page, assets and MkDocs hook |
| `scripts/build_docs.py` | Stages Markdown, rewrites relative links, validates anchors/nav and runs MkDocs |
| `.github/workflows/` | seL4 smoke test, linting and framework tests, documentation site deployment, Dependabot auto-merge |
| `workspace/` | Downloaded sources and build output (git-ignored) |

## AI usage

This repository was developed with substantial assistance from Anthropic's Claude models via Claude Code, as recorded in the Git commit `Co-Authored-By` trailers and [`proofs/provenance/`](proofs/provenance/):

* **Claude Opus 5.6** (20 commits): formal proving and Isabelle/HOL infrastructure (proof skeletons, theorem checks, semantics cross-checking, premise search, and simplifying the information-flow proofs), kernel design proposals, evaluation hardening, and agent skills.
* **Claude Opus 5.5** (6 commits): initial project framework (objectives, metrics, reference model, and escape scenarios) and tutorial CI error handling.
* **Claude Sonnet 5.6** (4 commits): pre-commit configuration, supervisor precedent and citation checks, and README/site clarifications.
* **Claude Sonnet 5.5** (2 commits): manifest linting with `xmllint` and RelaxNG schema pinning.
* **Claude** (33 commits): earlier commits and pull requests carry a generic `Co-authored-by: Claude` trailer without a specific model version.

For AI-assisted Isabelle/HOL proofs, [`proofs/provenance/`](proofs/provenance/) records the model, prompt summary, tool version, and date. All proved theorems are checked by Isabelle and audited by `make audit-proofs`. See [`agentlog/`](agentlog/) for the activity log tool used during agent sessions.

## Notes

* The container runs as root, but `scripts/sel4.sh` returns ownership of `workspace/` and `tutorials/` to your user when each command ends. If a run is killed, some files may stay root-owned; `make clean` removes the generated ones.
* The image is amd64 only. On Apple Silicon it runs under emulation and is slow; Actions or Codespaces may be quicker.
