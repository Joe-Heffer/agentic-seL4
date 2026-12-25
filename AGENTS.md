# AGENTS.md

Instructions for AI coding agents working in `agentic-seL4`.

## Overview

`agentic-seL4` explores safeguarded AI agents on the seL4 microkernel across two strands:

* **Strand 1 (Secure sandbox):** Capability monitor specification (`docs/spec/sandbox.md`), Python reference model (`sandbox/model/`), C control interface (`sandbox/monitor/include/agentic/monitor.h`), and agent-escape evaluation suite (`evaluation/`).
* **Strand 2 (Formal proving):** Isabelle/HOL specification and theories (`docs/spec/proofs.md`, `proofs/theories/`), static proof auditor (`proofs/audit.py`), provenance records (`proofs/provenance/`), planted errors (`proofs/planted_errors.toml`), and AI-assisted proof orchestrator (`proofs/prover/`).
* **seL4 tutorials tooling:** Pinned manifest (`sel4/tutorials-manifest.xml`), Docker/QEMU wrapper (`scripts/sel4.sh`, `Makefile`), and tutorial solutions (`tutorials/`).

## Repository layout

| Path | Role |
| --- | --- |
| `project/plan.toml` | Single machine-readable register of objectives, criteria, metrics, operations, and theorems |
| `docs/project/progress.md` | Generated progress report (**do not edit by hand**; run `make progress`) |
| `docs/spec/` | Living design specs (`sandbox.md`, `proofs.md`) updated alongside code |
| `docs/proposals/` | Draft answers to open design questions, for a human to decide (not specifications) |
| `experiments/` | Small QEMU experiments that proposals cite; not part of the sandbox |
| `docs/related-work.md` | Research the design builds on or resembles, with references |
| `docs/references.bib` | The references themselves; the list in `related-work.md` is generated from it |
| `sandbox/model/` | Executable Python reference model (`agentic_model`), search for leaks (`leak_search.py`) and unit tests |
| `sandbox/monitor/` | C monitor: control interface (`include/agentic/monitor.h`), policy core (`src/core.c`) and kernel calls (`src/platform_sel4.c`, mostly stubs) |
| `sandbox/{supervisor,agent,tools,network}/` | Stubs of the other protection domains; `sandbox/tools/<name>/` matches `[[tool]]` in the register |
| `sandbox/system/` | Root task and CMake build of the sandbox image |
| `sandbox/tests/` | Host tests of the C code against the reference model |
| `evaluation/` | Agent-escape TOML scenarios (`scenarios/`), runner (`run_scenarios.py`), model backends (`backends.py`), the seL4 backend (`sel4_qemu.py`, image in `sel4/`, recorded run in `results/`) and skeletons of the other system backends (`implementations.py`) |
| `proofs/` | Isabelle theories (`theories/`), static auditor (`audit.py`), style check (`lint.py`), provenance (`provenance/`), prover harness (`prover/`), and unit tests (`tests/`) |
| `benchmarks/sandbox/` | Plan and checker for P1/P2 performance results |
| `benchmarks/proving/` | Frozen TOML benchmark suites for the prover harness: `dev_suite.toml`, and the held-out `holdout_suite.toml`, whose facts `holdout.toml` keeps out of premise search. Never quote a held-out statement in the repository |
| `proofs/refinement/` | Unchecked start of the refinement proof for `core.c` (`THM-11`) |
| `benchmarks/retrieval/` | Known-item queries for premise search |
| `agentlog/` | Activity log of the agents working on the project (`python3 -m agentlog`) |
| `scripts/` | `sel4.sh`, `check_run.py`, `progress.py`, `fetch-proof-sources.sh`, `fetch-videos.sh`, `install-linters.sh`, `setup-env.sh`, and `test.sh` |
| `videos/` | Primer videos (`episodes/`), rendered with Node.js and a local voice model; not part of `make test` |
| `sel4/` | Pinned `repo` manifest and RelaxNG schema (`tutorials-manifest.{xml,rng}`) |
| `workspace/` | Downloaded seL4 sources and build output (git-ignored) |

## Planning

Plans live in the [GitHub project](https://github.com/users/Joe-Heffer/projects/1) and its issues, not in this repository. Do not add roadmaps, task lists or milestones here.

* Order of work is recorded with “blocked by” links between issues, and larger pieces of work with sub-issues.
* `needs: decision` marks an issue that a person must settle. Do not guess the answer.
* `project/plan.toml` holds what the checks measure: objectives, criteria, metrics, and the status of operations, tools and theorems.

## Agent skills

Focused, step-by-step skills live in `.claude/skills/`:

* [`change-monitor-operation`](.claude/skills/change-monitor-operation/SKILL.md) — propagate a monitor operation or invariant change across all layers in order.
* [`prove-theorem`](.claude/skills/prove-theorem/SKILL.md) — state and prove Isabelle/HOL theorems registered in `project/plan.toml`.
* [`refactor-proofs`](.claude/skills/refactor-proofs/SKILL.md) — restructure or shorten Isabelle proofs without changing what the theorems say.
* [`run-experiment`](.claude/skills/run-experiment/SKILL.md) — plan, run, and record prover evaluations and seL4 benchmarks.
* [`sel4-monitor-dev`](.claude/skills/sel4-monitor-dev/SKILL.md) — implement kernel calls, tool servers and boot code in `sandbox/`.
* [`write-escape-scenario`](.claude/skills/write-escape-scenario/SKILL.md) — turn a published attack or red-team finding into an `evaluation/scenarios/` TOML scenario.

## Environment setup

Every agent works with the same tools. Claude Code cloud sessions set them up automatically through the SessionStart hook in `.claude/`, and the devcontainer does the same when it is created. Anywhere else, run this once per checkout:

```sh
scripts/setup-env.sh
```

It installs `pre-commit` and its Git hook, plus the linters if they are missing and it runs as root with `apt-get` and `npm`. Do not skip the hooks with `git commit --no-verify`.

## Commands

Fast checks require **Python 3.11+ only** (no Docker, Isabelle, or seL4 sources):

```sh
make test          # full fast suite: scripts, model, scenarios, proofs, monitor.h, progress check
make scenarios     # run agent-escape scenarios against the reference model
make crosscheck-proofs  # run the scenarios on the Isabelle semantics and compare with the model (needs Docker)
make check-skeleton  # check the proof skeleton, where sorry is allowed (needs Docker)
make audit-proofs  # static audit of theories, plan.toml theorems, AI provenance, and proof style
make references    # rebuild the reference list from docs/references.bib
make check-citations  # compare docs/related-work.md with publishers’ records (needs the network)
make progress      # regenerate docs/project/progress.md from project/plan.toml
python3 -m proofs.prover eval --suite benchmarks/proving/dev_suite.toml --mock
```

To check one Isabelle snippet and see its remaining goals (needs Docker or a local Isabelle):

```sh
python3 -m proofs.prover check <file> --nitpick --sledgehammer
```

To work on a theory that imports others, keeping the imports in saved heaps (the same requirements):

```sh
python3 -m proofs.prover watch <theory> --once     # leave out --once to check after each change
```

To search the reference model for leaks before proving a statement about confidentiality, or after changing `monitor.py`:

```sh
python3 sandbox/model/leak_search.py
```

To check the held-out benchmark (the sources are a separate download):

```sh
scripts/fetch-proof-sources.sh holdout
python3 -m proofs.prover holdout
```

To find a fact in the project, l4v or the AFP, and whether a proof can use it (needs no Isabelle):

```sh
scripts/fetch-proof-sources.sh                       # once, to download the pinned sources
python3 -m proofs.prover search "equiv_valid bind"
```

Record your work so that people can follow it alongside other agents ([`agentlog/README.md`](agentlog/README.md)):

```sh
python3 -m agentlog start --task "issue #24"        # at the start of a task; prints your id
python3 -m agentlog note <id> "stated THM-01"       # at each milestone; --needs-human if blocked on a person
python3 -m agentlog finish <id> "summary"           # at the end; --failed if it did not work
make agents                                         # what every agent is doing
```

Do not put secrets in these messages.

seL4 tutorial targets run inside the `trustworthysystems/camkes` Docker container (unless `SEL4_NATIVE=1`):

```sh
make fetch                    # download pinned seL4 sources into workspace/
make init TUT=capabilities    # generate tutorial and copy src/main.c into tutorials/
make check TUT=capabilities   # build, boot in QEMU, and verify expected output
make sandbox-check            # the same for the project’s own image (sandbox/)
make sandbox-scenarios        # run the escape scenarios on the seL4 monitor and compare with the recorded run
```

### Claude Code cloud sessions

Docker is installed but its daemon is not running. Start it once per session before any seL4 target or `make check-proofs`:

```sh
nohup dockerd >/tmp/dockerd.log 2>&1 &
timeout 30 sh -c 'until docker info >/dev/null 2>&1; do sleep 1; done'
export SEL4_CA_BUNDLE=/root/.ccr/ca-bundle.crt   # lets the seL4 container trust the session's proxy
make check-proofs
make fetch && make check-solution TUT=capabilities
```

To run the linters over the whole tree:

```sh
shellcheck --severity=warning scripts/*.sh .claude/hooks/*.sh hpc/stanage/*.sh hpc/stanage/*.sbatch experiments/kernel-questions/run.sh
actionlint
markdownlint-cli2 '**/*.md' '!workspace/**'
```

Timings, disk use and background are in [`docs/running-sel4.md`](docs/running-sel4.md#claude-code-cloud-sessions).

## Invariants enforced by CI and `make test`

* **Standard-library Python only:** All Python code (`sandbox/model`, `evaluation`, `proofs`, `agentlog`, `scripts`) targets Python 3.11+ stdlib (`tomllib`, `unittest`, `sqlite3`, `urllib.request`) with zero third-party packages.
* **Keep `docs/project/progress.md` generated:** After editing `project/plan.toml`, the reference model, scenarios, or proofs, run `make progress` and commit `docs/project/progress.md` alongside your changes. `make test` fails on drift.
* **Operation names in 3-way sync:** `agentic_model.OPERATIONS` (`sandbox/model`), `AGENTIC_OP_*` (`sandbox/monitor/include/agentic/monitor.h`), and `[[operation]]` entries in `project/plan.toml` must match identically. `monitor.h` must compile cleanly under `cc -std=c11 -Wall -Wextra -Werror -fsyntax-only`.
* **CLI, Makefile, and image sync:** `scripts/sel4.sh` commands must match `Makefile` `.PHONY` targets, and the `trustworthysystems/camkes` image reference must be identical across `scripts/sel4.sh`, `.devcontainer/devcontainer.json`, and `.github/workflows/sel4-smoke.yml`.
* **Proof hygiene and provenance:** Never introduce axioms or leave `sorry`/`oops` in proved theorems. `sorry` is allowed only in `proofs/theories/skeleton/`, and nothing there may be marked `proved`. Any theorem with `proved_by = "ai-assisted"` or `"ai-auto"` in `project/plan.toml` requires a valid TOML record in `proofs/provenance/` (validated by `make audit-proofs`).
* **No ML in theories:** `proofs/ml_guard.py` allows only listed commands and imports, and the reviewed ML in `Agentic_Checks.thy`. Never extend its lists or hashes to get past the audit; ask for human review.
* **Statements do not change unnoticed:** A proved theorem must be built by `proofs/theories/ROOT`, restated in `Agentic_Checks.thy`, and be denied there without each of its hypotheses. If `proofs/statements/` goes stale, run `make statements` and point out the difference for human review; never regenerate it silently.
* **Planted errors are caught:** `proofs/planted_errors.toml` replaces exact text in the theories and `monitor.py`. Its `[[audit]]` errors are ones that only `audit.py` catches. Update it when that text changes, and run `make check-planted` (needs Isabelle).
* **Pinned manifest:** Every project in `sel4/tutorials-manifest.xml` must be pinned to a commit SHA and validate against `sel4/tutorials-manifest.rng` via `xmllint`.
* **Acknowledge earlier work:** Ground new features in existing research where possible. Record the closest earlier work, and what differs, in `docs/related-work.md` in the same PR, adding its reference to `docs/references.bib` and running `make references`. Look up every citation; never cite from memory, and run `make check-citations`.
* **Specs stay in step:** Update `docs/spec/` in the same PR when design or behaviour changes. Write specs in the present tense; explain *why* a design changed in the commit message and PR description.

## seL4 monitor code

Follow `docs/spec/sandbox.md` for the design, and:

* Keep policy in `core.c` and kernel calls in `platform_sel4.c`. `make test` compares the core with the reference model.
* Make anything unfinished fail. Never return success from a stub.
* Check every seL4 API call against the reference manual or the pinned sources in `workspace/`, never from memory.
* Add any new trusted directory to `TCB_PATHS` in `scripts/progress.py`, so that metric P3 counts it.
* Stop and ask a human about anything listed under the spec's open questions. Do not guess.

## Style and linting

CI (`.github/workflows/lint.yml`) runs `shellcheck`, `actionlint`, `scripts/test.sh`, `xmllint`, and `markdownlint-cli2`:

* **Markdown:** Follow `.markdownlint-cli2.yaml` — notably **`*` (asterisks) for unordered lists** (`MD004`). Long lines and inline HTML are allowed.
* **Formatting (`.editorconfig`):** UTF-8, LF, final newline, 2-space indent by default, 4 spaces for `*.{c,h,sh}`, tabs for `Makefile`.
* **Shell:** Must pass `shellcheck --severity=warning scripts/*.sh`.
* **Prose:** Match the repository's British English spelling (`behaviour`, `clean-up`, `sanitised`, `summarise`).

## Commit and PR attribution

When commits or pull requests are assisted by Gemini Neon in Google Antigravity:

* Add a `Co-Authored-By` trailer at the end of the commit message: `Co-Authored-By: Gemini Neon <noreply@google.com>` (optionally noting the thinking level, e.g. `Gemini Neon (High)`).
* Include a footer line in the PR description: `*Assisted by Google Antigravity (Gemini Neon).*`

## Before finishing a task

* Run `make test` and confirm every check passes.
* Tick the tasks you finished in the GitHub issue.
* If `project/plan.toml`, `sandbox/model/`, `evaluation/scenarios/`, or `proofs/` changed, run `make progress` and include the updated `docs/project/progress.md`.
* If Markdown files were added or edited, verify they conform to `.markdownlint-cli2.yaml` (especially `*` list markers and blank lines around headings, lists, tables, and code fences).
