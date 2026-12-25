# Proof instructions

[`README.md`](README.md) describes the layout, commands and options. Follow [`docs/spec/proofs.md`](../docs/spec/proofs.md) for the design.

Run these from the repository root while working. The first two need Docker or a local Isabelle.

```sh
python3 -m proofs.prover check <file> --nitpick --sledgehammer   # one snippet, with its remaining goals
python3 -m proofs.prover watch <theory> --once                   # a theory, keeping its imports in saved heaps
python3 -m proofs.prover holdout --register-only                 # check the held-out benchmark (AI2)
python3 -m proofs.prover search "equiv_valid bind"               # facts in the project, l4v and the AFP
```

Run `scripts/fetch-proof-sources.sh` once before the first search.

The repository is public. Never quote a held-out statement from `benchmarks/proving/holdout_suite.toml` in it, or commit the attempts of a held-out run ([protocol](../docs/proposals/holdout-protocol.md)).
