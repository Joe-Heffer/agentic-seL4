# Prover orchestrator and evaluation harness

A lightweight, stdlib-only Python orchestrator that drives a pool of parallel, verifier-gated Isabelle/HOL proof workers and measures their performance objectively against frozen benchmarks (Strand 2, objective `O10`, metrics `AI1` to `AI6`).

## Architecture

Rather than an unconstrained chat swarm, the harness uses a deterministic orchestrator with fixed roles:

```mermaid
flowchart TD
    Bench["Benchmark obligation<br/>(benchmarks/proving/*.toml)"] --> Ret["BM25 premise retrieval<br/>(retrieval.py)"]
    Ret --> Sketch["Optional Sketcher<br/>+ Nitpick guard"]
    Sketch --> Workers["Parallel Best-of-N workers<br/>(orchestrator.py)"]
    Workers --> Isa["Isabelle server + Sledgehammer<br/>(isabelle_backend.py)"]
    Isa -->|"rejected"| Tax["Failure taxonomy<br/>(failure_taxonomy.py)"]
    Tax -. "retry within budget" .-> Workers
    Isa -->|"accepted"| Audit["Static auditor<br/>(proofs/audit.py)"]
    Audit --> Store["SQLite RunStore +<br/>Provenance TOML + AgentLog"]
```

* **`failure_taxonomy.py`**: classifies rejected proof attempts into `syntax_error`, `unknown_fact`, `type_error`, `nitpick_counterexample`, `timeout_or_unclosed`, `audit_failure` or `other` (metric `AI4`).
* **`retrieval.py`**: BM25 premise index so workers receive relevant definitions and lemmas instead of hallucinating fact names. `eval` indexes `proofs/theories/*.thy` only.
* **`extraction.py`**: finds the declarations in a theory’s source, including l4v’s `crunch` and locale syntax.
* **`library.py` & `library.toml`**: the `search` command’s saved index over l4v and the AFP, which facts a session can use, and the exclusion of held-out facts.
* **`holdout.py`**: rebuilds the held-out benchmark (metric `AI2`) from its pinned sources, in an original and a renamed form, and checks it for contamination.
* **`isabelle_backend.py`**: `IsabelleServerBackend` (TCP JSON-line client for headless `isabelle server`, with `show_states=true` by default and an optional same-session second pass for Nitpick and Sledgehammer), `IsabelleServerPool`, and `MockIsabelleBackend` mirroring the two-pass tool loop for offline tests and dry-run evaluations.
* **`isabelle_tools.py`**: parses Isabelle messages into goals, counterexamples and Sledgehammer suggestions, finds open proof sites (including `sorry`/`oops` placeholders), filters suggestions that depend on unproved lemmas, and inserts the tool commands into a theory. Any code that runs these tools should use it.
* **`check.py` & `server.py`**: the `check` command for one snippet, and the server and session it reuses between runs.
* **`watch.py`**: the `watch` command, which keeps the imports of a theory in saved heaps and finds the line of a stuck command.
* **`llm_backend.py`**: `OpenAICompatibleBackend` (stdlib `urllib.request`, with an optional spending limit for the run) and `ScriptedLLMBackend` for deterministic ablations.
* **`orchestrator.py`**: optional Sketcher pass (with live Nitpick guard) followed by wave-based parallel Best-of-N workers (with automatic Sledgehammer hints on unclosed subgoals and deterministic structured retry diagnostics fed into subsequent waves) under explicit attempt, dollar and wall-clock budgets; gates every accepted proof through [`proofs/audit.py`](../audit.py); records all runs, attempts (including `subgoals` and `sledgehammer_hints`) and human interventions in SQLite (`RunStore`); emits valid TOML provenance files (`write_provenance`, metric `AI5`); and produces structured escalation payloads when human intervention is needed (metric `AI3`).
* **`evaluate.py` & `cli.py`**: loads frozen TOML benchmark suites (e.g. [`benchmarks/proving/dev_suite.toml`](../../benchmarks/proving/dev_suite.toml)), runs controlled ablations (with `--tool-timeout`, `--no-nitpick`, `--no-sledgehammer` and `--no-feedback`), computes `pass@1`, `pass@4`, failure-taxonomy counts, cost per accepted proof (`AI6`), timing breakdown, tactic diversity, sketch validity and subgoal closure rates, and formats a Markdown report.

## Usage

Check one snippet; [`proofs/README.md`](../README.md#checking-one-snippet) describes the options and exit codes:

```sh
python3 -m proofs.prover check scratch.thy --nitpick --sledgehammer
```

Work on a theory that imports others; [`proofs/README.md`](../README.md#working-on-a-proof-that-spans-several-theories) describes the heaps and time limits:

```sh
python3 -m proofs.prover watch Agentic_Preservation
```

Search the project, l4v and the AFP for facts; [`proofs/README.md`](../README.md#searching-for-facts) describes the set-up and the results:

```sh
python3 -m proofs.prover search "equiv_valid bind"
```

Run the default 3-way ablation offline against the frozen dev suite:

```sh
python3 -m proofs.prover eval --suite benchmarks/proving/dev_suite.toml --mock
```

### Running with a live model

Agree the spending limit with a maintainer before each paid run. `dev_suite.toml` is not held out, so its results are not evidence for `AI2`.

1. **Store the key.** In a Claude Code cloud session, save the provider’s key as a network secret for its host on the cloud environment. The proxy adds it to each request, so the variable that the client reads holds only a placeholder. Elsewhere, export the real key in the shell that starts the run. Never commit it or put it in a setup script. Use a key with its own spending limit.
2. **Start Isabelle.** Build and start the [worker pool](../docker/README.md). Cloud sessions must [start the Docker daemon](../../docs/running-sel4.md#claude-code-cloud-sessions) first.
3. **Run the suite.** This is the set-up used for the first live run, with Claude Opus 5.6 through OpenRouter. Check the current prices first.

   ```sh
   export OPENROUTER_API_KEY=proxy-injected  # placeholder: cloud sessions only
   python3 -m proofs.prover eval \
     --suite benchmarks/proving/dev_suite.toml \
     --isabelle-port 9991 --isabelle-port 9992 \
     --isabelle-password "$ISABELLE_SERVER_PASSWORD" \
     --isabelle-session Agentic_seL4 \
     --isabelle-session-dir /opt/agentic-sel4/theories \
     --scratch-dir "$AGENTIC_SCRATCH_DIR" --container-scratch-dir /scratch \
     --llm-base-url https://openrouter.ai/api/v1 \
     --llm-model anthropic/claude-opus-5.6 \
     --llm-api-key-env OPENROUTER_API_KEY \
     --llm-input-cost 4 --llm-output-cost 20 \
     --llm-max-tokens 8000 --llm-no-sampling \
     --llm-extra-body '{"provider":{"order":["anthropic"],"allow_fallbacks":false}}' \
     --max-run-cost 5 \
     --output benchmarks/results/proving/<run>
   ```

Options that matter for a paid run:

* `--max-run-cost` limits the whole run. Before each call the client reserves the most that call could cost, and it ends the run if the total could pass the limit. The results so far are kept, and `stopped` in `summary.json` gives the reason. It needs both prices and `--llm-max-tokens`. Without it, only the limits for each obligation apply.
* `--llm-no-sampling` leaves out `temperature` and `seed`. Current Claude models reject other than default temperatures, and OpenRouter accepts both settings for them without listing either as supported. Runs without them cannot be repeated exactly, and parallel attempts differ only in their strategy prompt.
* `--llm-extra-body` adds JSON to each request. Here it stops OpenRouter from sending requests to another host.

The client retries when the provider is busy. A timeout or an unusable reply counts as a failed attempt; if its cost is unknown, the full reserved amount is charged to the limit. A rejected request, such as one with a bad key, ends the run with an error.

Stopping an Isabelle session can break its server for every later check (`Timer already cancelled`). The container then restarts itself and the check is tried on the next worker. If no worker can check a proof, the run stops early, and the attempt is not counted as a failure. The [first live run](../../benchmarks/results/proving/2026-12-25-dev-opus-5.6/notes.md) was made before this was handled.

### Ablations on the held-out suite

`--ablation factors` replaces the three default configurations, which change several things at once, with ones that differ in a single factor:

| Configuration | Sketcher | Workers | Premises | Compare with | Shows the effect of |
| --- | --- | --- | --- | --- | --- |
| `cheap_1` | none | 1 cheap | no | | |
| `cheap_4` | none | 4 cheap | no | `cheap_1` | more workers |
| `cheap_4_rag` | none | 4 cheap | yes | `cheap_4` | retrieval |
| `cheap_sketch_4_rag` | cheap | 4 cheap | yes | `cheap_4_rag` | a sketch |
| `routed_sketch_4_rag` | main | 4 cheap | yes | `cheap_sketch_4_rag` | a stronger sketcher |
| `main_1` | none | 1 main | no | `cheap_1` | the model |
| `main_4_rag` | none | 4 main | yes | `cheap_4_rag` | the model |
| `main_sketch_4_rag` | main | 4 main | yes | `routed_sketch_4_rag` | stronger workers |

`--llm-model` is the main model and `--cheap-model` the cheap one, with its own `--cheap-input-cost` and `--cheap-output-cost`. Both count towards one `--max-run-cost`. `--configs cheap_1,cheap_4` runs a selection. For two models, `--model-cutoff` is the later of their cut-offs.

A sketch is one more attempt, and the workers that follow it are not independent of it. Compare configurations with and without one by the number of lemmas solved and the cost, and not by `pass@k`.

Follow the [protocol](../../docs/proposals/holdout-protocol.md#rules-for-a-run), with workers that have the [`Lib` heap](../docker/README.md#the-held-out-benchmark). Checking a held-out lemma replays its theory, so pass `--check-timeout 120`. Keep the output directory under `workspace/`, because the attempts quote the statements.

Check the held-out benchmark, and write its lemmas with their authors’ proofs so that Isabelle can confirm them ([protocol](../../docs/proposals/holdout-protocol.md)):

```sh
scripts/fetch-proof-sources.sh holdout
python3 -m proofs.prover holdout --write workspace/holdout-check
isabelle build -d workspace/proof-sources/l4v-<commit> -D workspace/holdout-check
```

The build takes the l4v `Lib` heap as its parent. l4v’s `ROOT` files ask for PDF documents, which need LaTeX: without it, build from a copy with `document = pdf` changed to `document = false`.

Write `summary.json`, per-attempt JSONL traces and the SQLite run store to a directory:

```sh
python3 -m proofs.prover eval \
  --suite benchmarks/proving/dev_suite.toml \
  --mock \
  --output benchmarks/results/proving/dev-dry-run
```

A rerun into the same directory adds to `runs.sqlite` under new run IDs, and replaces the JSONL and summary files.

Every `eval` run also reports its progress to the [agent log](../../agentlog/README.md) while it works, including attempts in progress, failures and cost. Follow it from another terminal:

```sh
make agents
```

Re-render a saved summary as Markdown:

```sh
python3 -m proofs.prover report benchmarks/results/proving/dev-dry-run/summary.json
```

`make test` runs [`test_prover.py`](../tests/test_prover.py), [`test_check.py`](../tests/test_check.py), [`test_library.py`](../tests/test_library.py) and [`test_holdout.py`](../tests/test_holdout.py) automatically alongside the proof auditor tests.
