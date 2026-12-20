# Formal proving work

Strand 2: the Isabelle/HOL proofs that the sandbox enforces its policy, and the AI-assisted tooling used to develop them.

Objectives, success criteria and metrics for this strand have not been written yet. When they are, add them to [`project/plan.toml`](../project/plan.toml) with `strand = "proofs"` and to [objectives.md](../docs/project/objectives.md); the progress report picks them up.

Starting points from strand 1:

* The invariants I1 to I8 in [sandbox-architecture.md](../docs/sandbox-architecture.md#invariants) are the candidate properties.
* The reference model in [`sandbox/model`](../sandbox/model) is an executable statement of the monitor’s operations. An Isabelle specification should follow its structure so that the scenario suite can be used to test the specification as well as the implementation.
* The `proof` column of the operations table in [progress.md](../docs/project/progress.md) tracks which operations have been proved.
