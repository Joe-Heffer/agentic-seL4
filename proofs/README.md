# Formal proving work

Strand 2: the Isabelle/HOL proofs that the sandbox enforces its policy, and the AI-assisted tooling used to develop them. Objectives (`O6` to `O10`), success criteria (`S6` to `S10`) and metrics (`V1` to `V6`, `AI1` to `AI6`, `R2`) are defined in [objectives.md](../docs/project/objectives.md) and [metrics.md](../docs/project/metrics.md), and registered in [`project/plan.toml`](../project/plan.toml). The design specification is in [docs/spec/proofs.md](../docs/spec/proofs.md).

## Layout

| Path | Contents | Status |
| --- | --- | --- |
| `theories/ROOT` | Isabelle session definition (`Agentic_seL4`) | Draft skeleton |
| `theories/Agentic_Model.thy` | Datatypes, state records and `admits` mirroring [`sandbox/model`](../sandbox/model) | Draft skeleton (unverified; no Isabelle CI yet) |
| `theories/Agentic_Invariants.thy` | Pure predicates for invariants I2 to I6 | Draft skeleton (unverified; no Isabelle CI yet) |
| `provenance/` | TOML provenance records for AI-generated proofs (metric AI5) | Format documented; no proofs yet |
| `prover/` | Proof orchestrator, BM25 retrieval, failure taxonomy, Isabelle/LLM backends and ablation evaluator | Working (mock backend; live `isabelle server` client ready) |
| `audit.py` | Static auditor for axioms, `sorry`/`oops`, theorem status, non-vacuity witnesses and provenance | Working |
| `tests/` | Unit tests for `audit.py` and `prover/` | Working |

## Checking proofs

```sh
make audit-proofs                   # audit theories, plan.toml theorems and provenance
python3 proofs/audit.py --strict    # also fail if any sorry/oops exists
python3 proofs/audit.py --json      # machine-readable output
```

`make test` runs both `proofs/tests/` and `proofs/audit.py`. The auditor runs with Python 3.11+ (standard library only) and does not require Isabelle to be installed. It checks static hygiene and register consistency; machine-checked soundness still requires Isabelle to check the `Agentic_seL4` session in CI (planned, metric V5).

## Starting points from strand 1

* The invariants I1 to I8 in [the sandbox specification](../docs/spec/sandbox.md#invariants) map to planned theorems `THM-01` to `THM-11` in [`project/plan.toml`](../project/plan.toml).
* The reference model in [`sandbox/model`](../sandbox/model) is the executable statement of the monitor’s operations; `Agentic_Model.thy` follows its structure so the scenario suite can cross-check the formal specification.
* The `proof` column of the operations table and the planned theorems table in [progress.md](../docs/project/progress.md) track verification progress.
