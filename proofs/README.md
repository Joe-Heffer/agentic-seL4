# Formal proving work

Strand 2: the Isabelle/HOL proofs that the sandbox enforces its policy, and the AI-assisted tooling used to develop them. Objectives (`O6` to `O10`), success criteria (`S6` to `S10`) and metrics (`V1` to `V6`, `AI1` to `AI6`, `R2`) are defined in [objectives.md](../docs/project/objectives.md) and [metrics.md](../docs/project/metrics.md), and registered in [`project/plan.toml`](../project/plan.toml). The design specification is in [docs/spec/proofs.md](../docs/spec/proofs.md).

## Layout

| Path | Contents | Status |
| --- | --- | --- |
| `theories/ROOT` | Isabelle session definition (`Agentic_seL4`) | Checked by `Isabelle2025-2` |
| `theories/Agentic_Model.thy` | Datatypes, state records and `admits` mirroring [`sandbox/model`](../sandbox/model) | Checked by `Isabelle2025-2` |
| `theories/Agentic_Semantics.thy` | Executable operational semantics, `wf_state`, and check predicates | Checked by `Isabelle2025-2` |
| `theories/Agentic_Export.thy` | Pure-HOL SML code export (`Agentic_Monitor`) for scenario cross-checking | Checked by `Isabelle2025-2` |
| `theories/Agentic_Invariants.thy` | Invariants I1 to I7, `THM-01` to `THM-07`, and V4 witness statements | WIP (outside default `ROOT` session) |
| `crosscheck_scenarios.py` | SML driver generator and comparator against `evaluation/scenarios/` (19/19 match) | Working |
| `docker/` | Containerised headless `isabelle server` worker pool with pre-built heaps | Working |
| `../hpc/stanage/` | Reproducible Slurm + Apptainer workflows for University of Sheffield Stanage HPC (heap builds, CPU/GPU prover pools) | Working |
| `provenance/` | TOML provenance records for AI-generated proofs (metric AI5) | Format documented; no proofs yet |
| `prover/` | Proof orchestrator, BM25 retrieval, failure taxonomy, Isabelle/LLM backends and ablation evaluator | Working (mock backend + `IsabelleServerBackend` / `IsabelleServerPool`) |
| `audit.py` | Static auditor for axioms, ML blocks, `ML_file`, `sorry`/`oops`, theorem status, non-vacuity witnesses and provenance | Working |
| `tests/` | Unit tests for `audit.py`, `crosscheck_scenarios.py` and `prover/` | Working |

## Checking proofs

```sh
make audit-proofs                   # audit theories, ML blocks, plan.toml theorems and provenance
python3 proofs/audit.py --strict    # also fail if any sorry/oops exists
python3 proofs/audit.py --json      # machine-readable output
make check-proofs                   # machine-check Agentic_seL4 in Isabelle2025-2 (Docker or ISABELLE_NATIVE=1)
make crosscheck-proofs              # export SML and cross-check all 19 scenarios via Poly/ML
```

`make test` runs `proofs/tests/` and `proofs/audit.py` with Python 3.11+ (standard library only) and does not require Isabelle to be installed. Machine-checked builds and scenario cross-checks run via `scripts/isabelle.sh build` and `scripts/isabelle.sh crosscheck` (`makarius/isabelle:Isabelle2025-2`) and in GitHub Actions (`.github/workflows/isabelle.yml`, metric V5) with `quick_and_dirty=false`.

## Starting points from strand 1

* The invariants I1 to I8 in [the sandbox specification](../docs/spec/sandbox.md#invariants) map to planned theorems `THM-01` to `THM-11` in [`project/plan.toml`](../project/plan.toml).
* The reference model in [`sandbox/model`](../sandbox/model) is the executable statement of the monitor’s operations; `Agentic_Model.thy` follows its structure so the scenario suite can cross-check the formal specification.
* The `proof` column of the operations table and the planned theorems table in [progress.md](../docs/project/progress.md) track verification progress.
