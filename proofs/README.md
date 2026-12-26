# Formal proving work

Strand 2: the [Isabelle/HOL](https://isabelle.in.tum.de/) proofs that the sandbox enforces its policy (aligned with upstream [`l4v`](https://github.com/seL4/l4v) and the [Archive of Formal Proofs](https://www.isa-afp.org/)), and the AI-assisted tooling used to develop them. Objectives (`O6` to `O10`), success criteria (`S6` to `S10`) and metrics (`V1` to `V6`, `AI1` to `AI6`, `R2`) are defined in [objectives.md](../docs/project/objectives.md) and [metrics.md](../docs/project/metrics.md), and registered in [`project/plan.toml`](../project/plan.toml). The design specification is in [docs/spec/proofs.md](../docs/spec/proofs.md); see the [documentation hub](../docs/README.md) for the wider learning path.

## Layout

| Path | Contents | Status |
| --- | --- | --- |
| `theories/ROOT` | Isabelle session definition (`Agentic_seL4`) | Checked by `Isabelle2025-2` |
| `theories/Agentic_Model.thy` | Datatypes, state records and `admits` mirroring [`sandbox/model`](../sandbox/model) | Checked by `Isabelle2025-2` |
| `theories/Agentic_Semantics.thy` | Executable monitor operations and domain actions mirroring `monitor.py` | Checked by `Isabelle2025-2` |
| `theories/Agentic_Export.thy` | Export of the semantics as Standard ML, for the scenario cross-check | Checked by `Isabelle2025-2` |
| `theories/Agentic_Invariants.thy` | Pure predicates for invariants I2 to I6 | Checked by `Isabelle2025-2` |
| `theories/Agentic_Core_Invariant.thy` | The invariant that is carried through every step, and what clean-up after a lost right does to it | Checked by `Isabelle2025-2` |
| `theories/Agentic_Actions.thy` | Every action keeps that invariant | Checked by `Isabelle2025-2` |
| `theories/Agentic_Preservation.thy` | The invariants I1 to I7 hold in every reachable state (`THM-01` to `THM-07`), with witnesses | Checked by `Isabelle2025-2` |
| `theories/Agentic_Unwinding.thy` | A locale that extends a one-step non-interference argument to whole runs | Checked by `Isabelle2025-2` |
| `theories/Agentic_Dynamic_Flow.thy` | Non-interference while permissions change after boot (`THM-12`), with its witness and a proved counterexample | Checked by `Isabelle2025-2` |
| `theories/Agentic_Flow_System.thy` | The same rules in the form that `THM-08` to `THM-10`, `THM-13` and `THM-14` use | Checked by `Isabelle2025-2` |
| `theories/Agentic_Flow_View.thy`, `theories/Agentic_Flow_Bridge.thy` | Every run of the semantics is a run of the flow system | Checked by `Isabelle2025-2` |
| `theories/Agentic_Flow_Cleanup.thy` | Clean-up, and the cut-off after a lost buffer, show an observer nothing new | Checked by `Isabelle2025-2` |
| `theories/Agentic_Declassification.thy` | A domain above an observer can show it only what a sanitiser accepted (`THM-08`), with its witness | Checked by `Isabelle2025-2` |
| `theories/Agentic_Confidentiality.thy` | Confidentiality for whole runs, up to what the sanitisers released (`THM-09`), and revocation not being a covert channel (`THM-10`, `THM-13`, `THM-14`), with witnesses | Checked by `Isabelle2025-2` |
| `theories/Agentic_Checks.thy` | Restates each proved theorem, shows that each hypothesis is needed, and checks that none depends on an oracle | Checked by `Isabelle2025-2` |
| `statements/` | Generated text of each proved theorem and the definitions it depends on (`make statements`) | Checked by `audit.py` and `make check-proofs` |
| `planted_errors.toml`, `planted.py` | Deliberate errors that a proof or test must catch (`make check-planted`) | Working |
| [`theories/skeleton/`](theories/skeleton/README.md) | What is left: the refinement theorem (`THM-11`) | Checked by `Isabelle2025-2`; not proved |
| [`refinement/`](refinement/README.md) | Proofs about the monitor’s C code, abstracted by AutoCorres2 (`THM-11`) | In progress; built by CI, not audited |
| `crosscheck_scenarios.py`, `crosscheck_generate.py` | Comparison of the exported semantics with [`sandbox/model`](../sandbox/model), and its random scenarios | Working |
| `crosscheck_cases/`, `crosscheck_planted.toml` | Extra edge-case scenarios, and deliberate errors that the comparison must catch | Working |
| `docker/` | Containerised headless `isabelle server` worker pool with pre-built heaps | Working |
| `../hpc/stanage/` | Reproducible Slurm + Apptainer workflows for University of Sheffield Stanage HPC (heap builds, CPU/GPU prover pools) | Working |
| `provenance/` | TOML provenance records for AI-generated proofs (metric AI5) | `THM-01` to `THM-10`, and `THM-12` to `THM-14` |
| `prover/` | Snippet checker, premise search, proof orchestrator, failure taxonomy, Isabelle/LLM backends and ablation evaluator | Working (mock backend + `IsabelleServerBackend` / `IsabelleServerPool`) |
| `audit.py` | Static auditor for axioms, ML blocks, `ML_file`, `sorry`/`oops`, theorem status, non-vacuity witnesses, session membership, statements, hypotheses and provenance | Working |
| `ml_guard.py` | The part of the audit that rejects ML in theories, apart from the reviewed blocks of `Agentic_Checks.thy` | Working |
| `lint.py` | Style check: the source-level rules of the AFP, and warnings about unused lemmas | Working |
| `tests/` | Unit tests for `audit.py`, `ml_guard.py`, `lint.py`, `crosscheck_scenarios.py`, `planted.py` and `prover/` | Working |

## Checking proofs

```sh
make audit-proofs                   # audit theories, ML blocks, plan.toml theorems, provenance and style
python3 proofs/audit.py --strict    # also fail if any sorry/oops exists
python3 proofs/audit.py --json      # machine-readable output
python3 proofs/lint.py              # style errors, and warnings about unused lemmas
make check-proofs                   # machine-check Agentic_seL4 in Isabelle2025-2 (Docker or ISABELLE_NATIVE=1)
make crosscheck-proofs              # compare the semantics with the reference model (scenarios and planted errors)
make check-planted                  # plant deliberate errors and check that each is caught (about eight minutes, needs Isabelle)
make statements                     # rewrite statements/ after an intended change of meaning
make check-skeleton                 # check the proof skeleton, where sorry is allowed
make check-refinement               # check the C refinement proofs, which need AutoCorres2 (refinement/README.md)
python3 -m proofs.prover check <file>   # check one snippet and show the remaining goals
python3 -m proofs.prover watch <theory> # check a theory each time it changes, with its imports in saved heaps
```

Theories may not contain ML, and may import only project files, `Main` and `Complex_Main`. The [specification](../docs/spec/proofs.md#keeping-ml-out-of-theories) says why, and what is allowed. To allow another command, or to change the ML in `Agentic_Checks.thy`, edit `ml_guard.py` and have a person review it.

`make test` runs `proofs/tests/` and `proofs/audit.py` with Python 3.11+ (standard library only) and does not require Isabelle to be installed. Machine-checked builds run via `scripts/isabelle.sh build` (`makarius/isabelle:Isabelle2025-2`) and in GitHub Actions (`.github/workflows/isabelle.yml`, metric V5) with `quick_and_dirty=false`.

### Cross-checking the scenarios

`make crosscheck-proofs` exports `Agentic_Semantics.thy` as Standard ML, runs it under Poly/ML and compares the whole state after every step with `monitor.py`, then checks that all 19 planted errors in `crosscheck_planted.toml` are caught. It needs Docker, or a local Isabelle with `ISABELLE_NATIVE=1`. What it compares, and what it leaves out, is in [the specification](../docs/spec/proofs.md#scenario-cross-check).

```text
mismatch: CASE-002 step 3 (agent copy): got: python=denied isabelle=allowed
```

When it fails, find out which side is wrong before changing either. Do not leave out the scenario.

* **Adding a rule to the semantics:** add an error that breaks the rule to `crosscheck_planted.toml`. If nothing catches it, add a scenario to `crosscheck_cases/`, in the format of [`evaluation/scenarios/`](../evaluation/README.md). Those files do not count towards the evaluation metrics.
* **Changing the text of a rule:** `make test` fails if a planted error no longer matches the theory exactly once.
* **New sanitiser patterns** need a matcher in `SUPPORTED_PATTERNS` and in the Standard ML prelude of `crosscheck_scenarios.py`, because the exported code has no regular expressions. Names, contents and step data in scenarios must be ASCII. Both are errors, never skipped.

### Checking one snippet

`python3 -m proofs.prover check <file>` checks a theory file, or `-` for standard input, and reports each error with its line number and the goals that remain. It starts an Isabelle server on first use and leaves it running for later checks.

```sh
python3 -m proofs.prover check scratch.thy                            # errors and remaining goals
python3 -m proofs.prover check scratch.thy --nitpick --sledgehammer   # also run the tools on open goals
python3 -m proofs.prover check scratch.thy --json                     # the same report as JSON
python3 -m proofs.prover stop-server                                  # stop the server
```

* **Input:** a file without a `theory` header is treated as a fragment that imports `Agentic_Invariants` (change this with `--imports`). Imports are read from the snippet’s own directory, then from `proofs/theories/`, so a check always uses the current sources. The file itself is not changed.
* **Tools:** Nitpick and Sledgehammer run on the first three open proofs, just before the command that failed, or before `sorry` or `oops`. A counterexample refutes the goal at that point, which can be stronger than the lemma after an unsafe step. Suggestions that name a lemma whose own proof failed are left out.
* **Time limits:** `--timeout` (60 s) covers the check, `--tool-timeout` (30 s) covers each tool on each goal, and `--start-timeout` (300 s) covers starting the server and session.
* **Audit:** the snippet and its local imports go through the token and ML checks in `audit.py`. Isabelle accepts `sorry` in a server session, so the audit is what rejects it.
* **Server:** Docker by default, or a local `isabelle` with `ISABELLE_NATIVE=1` or when Docker is not installed. To use a server that is already running, pass `--isabelle-port` and `--isabelle-password`. The server’s address and password are kept in `workspace/isabelle-check/`, which git ignores.

| Status | Exit code | Meaning |
| --- | --- | --- |
| `ok` | 0 | Isabelle and the audit accept the snippet |
| `failed` | 1 | Isabelle reports an error |
| `counterexample` | 1 | A tool refuted an open goal |
| `audit_failed` | 1 | Isabelle accepts the snippet but the audit does not |
| `error` | 2 | The input, server or session failed, so the snippet was not judged |
| `timeout` | 3 | The time limit passed before the check finished |

The JSON report records the time taken in `start_s`, `check_s`, `tools_s` and `total_s`. On a 4-core Linux container with Isabelle2025-2 (2026-12-24), for a one-line lemma:

| Check | Snippet importing `Main` | Snippet importing `Agentic_Invariants` |
| --- | --- | --- |
| First, starting the server | not measured | 7.7 s native, 8.4 s Docker |
| Repeat, on the running server | 0.4 s | 2.4 s to 2.9 s |

A snippet that imports `Agentic_Invariants` is slower because each check reads the two project theories again.

A snippet that passes here still needs `make check-proofs`, which builds the whole session.

### Working on a proof that spans several theories

`check` reads every project theory that a snippet imports, each time. `watch` saves each import as a heap and checks only the theory being edited:

```sh
python3 -m proofs.prover watch Agentic_Preservation     # check now, and again after each change
python3 -m proofs.prover watch scratch.thy --once       # check once and exit, for scripts and agents
python3 -m proofs.prover watch scratch.thy --once --sledgehammer
```

* **Input:** a theory file, or the name of a theory in `proofs/theories/` or its `skeleton/`. Imports are found as for `check`.
* **Heaps:** each import is a session built on the one before it, under `workspace/isabelle-check/watch/`. After a change to an import, Isabelle rebuilds that import and the ones after it. Two theories share the heaps of the imports that they both start with. The heaps are kept until `stop-server` removes the Docker container. With `ISABELLE_NATIVE=1` they stay in `~/.isabelle`.
* **Stuck commands:** the check stops when no command has finished for `--command-timeout` seconds (default 10). The errors found so far are reported with their goals. A second, short build then finds the line of each stuck command, because the Isabelle server does not say which it is. Raise the limit for a proof that is slow but works.
* **Unfinished imports:** an import may contain `sorry`, and the report names it. An import that does not build is an error.

The exit codes are those of `check`. On a 4-core Linux container with Isabelle2025-2 (2026-12-25), using Docker, for `Agentic_Preservation.thy` and its five imports:

| | `check` | `watch` |
| --- | --- | --- |
| First, building the imports | 47 s | 59 s |
| Repeat, theory unchanged | 44 s | 10 s |
| Repeat, after an edit that broke a proof | not measured | 5 s |

A theory that passes here still needs `make check-proofs`.

## Searching for facts

`python3 -m proofs.prover search` finds definitions and lemmas in `proofs/theories/`, l4v and the Archive of Formal Proofs (AFP). It needs the sources but not Isabelle:

```sh
scripts/fetch-proof-sources.sh                         # download the pinned l4v and AFP sources (or name one: l4v, afp)
python3 -m proofs.prover search "equiv_valid bind"     # the 8 best matches
python3 -m proofs.prover search "equiv_valid bind" --session InfoFlow --imports InfoFlow.InfoFlow
python3 -m proofs.prover search "descends" --available # only facts the proof can already use
python3 -m proofs.prover search-eval                   # measure search on the known-item queries
```

Each result gives the fact’s name, kind, locale, file, line and statement, and whether a proof can use it. `--session` and `--imports` describe the proof (default: `Agentic_seL4` importing `Agentic_Invariants`):

| Shown | Meaning |
| --- | --- |
| `available` | The imported theories already load the fact |
| `needs import T` | The session contains theory `T`, but the proof does not import it |
| `needs import T and session S` | The proof’s session must also be built on, or include, session `S` |

A fact shown `in locale L` can only be used inside `L` or through an interpretation of it. `Agentic_seL4` is built on `HOL`, so every l4v and AFP fact currently needs another session.

* **Sessions:** [`prover/library.toml`](prover/library.toml) lists the sessions to index and the l4v architecture. The versions come from [`docker/Dockerfile`](docker/Dockerfile).
* **Saved index:** `workspace/proof-sources/premise-index.json.gz`. It is rebuilt when the pinned versions, the session list, the held-out facts or the extraction and indexing code change. With 13,800 facts (2026-12-24) a build takes about 2 s and a search with a saved index about 0.3 s.
* **Downloads:** sources stay in `workspace/proof-sources/` and are downloaded once per checkout. They take about 61 MB of disk, nearly all of it l4v: only the AFP entries listed in `library.toml` are downloaded, not the whole archive.
* **What is missing:** the search reads source text, so it does not list HOL’s own facts, facts generated by `datatype` or `interpretation`, or facts that `crunch` proves about functions it reaches indirectly. The statement shown for a `crunch` fact leaves out any precondition that `crunch` added. Private facts are left out.
* **Held-out facts:** entries in [`benchmarks/proving/holdout.toml`](../benchmarks/proving/holdout.toml) never enter the index. See [the specification](../docs/spec/proofs.md#premise-search-and-held-out-facts).

### Search quality

[`benchmarks/retrieval/known_items.toml`](../benchmarks/retrieval/known_items.toml) holds 30 queries, each for one known fact: 24 in l4v and 6 in AFP `Bounded_Deducibility_Security`. On 2026-12-24, with l4v `3f1683ca0e02` and AFP `2026-02-06`:

| Queries | l4v | AFP | Both |
| --- | --- | --- | --- |
| Described in words | 6 of 12 | 0 of 3 | 6 of 15 |
| Goals with renamed variables | 9 of 12 | 2 of 3 | 11 of 15 |
| All | 15 of 24 | 2 of 6 | 17 of 30 (57%) |

Search matches words, symbols and operators, so it does well when the query names the constants in the fact. It misses descriptions that use other words than the source, and rules about common constants with little else to match.

## Starting points from strand 1

* The invariants I1 to I8 in [the sandbox specification](../docs/spec/sandbox.md#invariants) map to theorems `THM-01` to `THM-14` in [`project/plan.toml`](../project/plan.toml).
* The reference model in [`sandbox/model`](../sandbox/model) is the executable statement of the monitor’s operations; `Agentic_Model.thy` follows its structure, and the scenario suite cross-checks the two.
* The `proof` column of the operations table and the planned theorems table in [progress.md](../docs/project/progress.md) track verification progress.
