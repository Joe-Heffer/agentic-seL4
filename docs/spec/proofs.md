# Formal proving specification

The design of Strand 2 (formal proving work) as it currently stands. It accompanies [sandbox.md](sandbox.md), which specifies the runtime monitor, and maps directly to objectives `O6` to `O10`, challenges `C5` to `C8`, criteria `S6` to `S10`, and planned theorems `THM-01` to `THM-11` in [`project/plan.toml`](../../project/plan.toml).

## Relationship to the reference model

The executable reference model in [`sandbox/model`](../../sandbox/model) specifies the monitor’s state and operations. The Isabelle/HOL draft skeleton in [`proofs/theories/`](../../proofs/theories/) mirrors that structure:

* `Agentic_Model.thy` defines the abstract datatypes (`right`, `obj_kind`), state records (`cap`, `obj_state`, `pd_state`, `monitor_state`), and `admits`.
* `Agentic_Invariants.thy` defines pure predicates matching invariants I2 to I6 from [sandbox.md](sandbox.md#invariants).
* Once transitions are formalised in Isabelle, the scenario suite in [`evaluation/scenarios/`](../../evaluation/scenarios/) can cross-check the abstract specification against both the Python reference model and the seL4 implementation.

The `Agentic_seL4` session is checked by `Isabelle2025-2` in continuous integration (`.github/workflows/isabelle.yml`, via `make check-proofs`) with `quick_and_dirty=false`, and statically audited by `proofs/audit.py`.

While a proof is being developed, `python3 -m proofs.prover check` gives a quick answer about one snippet from a long-running Isabelle server, including the goals that remain, and applies the same token audit. The session build is still what decides whether a theorem is proved, because a server session accepts `sorry` and checks only the snippet and its imports.

## Dynamic policy model (C5)

The 2013 seL4 information-flow proof and its RISC-V and AArch64 successors assume a static communication topology and a static partition schedule. Granting, narrowing or revoking cross-domain capabilities—and moving an agent monotonically from an untainted to a tainted state—breaks the static policy relation preserved by authority confinement.

To model dynamic policies without abandoning information-flow guarantees:

* Policy state (each domain’s taint label and each object’s current label and clearance) is part of the system state, not a fixed parameter.
* Flow admissibility (invariant I5, `THM-05`) ties current capabilities to the current dynamic policy: raising a domain’s taint triggers cut-off revocation before the transition completes.
* Taint monotonicity (invariant I6, `THM-06`) ensures domains cannot regain lowered labels after observing confidential data.
* Revocation non-interference (`THM-10`) must show that revocation and its clean-up protocol do not themselves introduce a covert channel across domains (for example, by exposing whether a victim held a capability or queued message).

## Declassification (O8)

Strict non-interference forbids any flow from labelled data to external services, which prevents useful tasks such as reporting redacted summaries (scenario BEN-002). Declassification is therefore modelled explicitly as release through a trusted sanitiser (`THM-08`), drawing on declassification theory and bounded-deducibility security:

* The sanitiser is the only outbound route permitted to a tainted domain (invariant I8).
* The formal bound specifies what an external observer may deduce across allowed sanitiser outputs, keeping the sanitiser’s application-layer filtering assumptions explicit (challenge C4 in [objectives.md](../project/objectives.md)).

## Refinement, Microkit and upstream l4v (C6, C7)

* **Refinement (`THM-11`)**: the abstract monitor policy theorems (`THM-01` to `THM-10`) are intended to connect to the running implementation via refinement, following the existing seL4 verification methodology.
* **Microkit abstraction proofs (C6)**: if the sandbox moves from a dedicated capability monitor to an extended Microkit ([sandbox.md](sandbox.md#platform-c1)), Microkit’s SMT and Isabelle abstraction proofs must be updated to match the new dynamic capability operations.
* **Upstream l4v alignment (C7)**: Proofcraft restructured upstream `l4v` in September 2026 (the “architecture split”). Proof development tracks upstream `l4v` lag explicitly under metric **V6**, anchored to the pinned `seL4/verification-manifest` (`default.xml`, recorded 2026-12-20):
  * `isabelle`: `refs/tags/Isabelle2025-2` (`ts-2025-2`)
  * `l4v`: `3f1683ca0e020a137c9c9ab3873eaecb0f8fa75f` (2026-12-18, post–September 2026 architecture split)
  * `seL4`: `6afa59fbcddffdb7029ab5559c10a0cad5caaa74`

## Axiom discipline and non-vacuity (C8, S7)

Isabelle’s kernel rejects unsound proof steps, but it cannot detect a misleading specification, an unintended assumption, or a vacuous theorem (for example, an invariant implication whose premise is unsatisfiable). This risk grows sharply when proofs are generated or assisted by AI.

The repository enforces two safeguards:

* **Zero new axioms (V3)**: `proofs/audit.py` scans every `.thy` file (outside nested `(* ... *)` comments, strings and documentation cartouches) for `axiomatization`, `oracle`, `quick_and_dirty` and `Skip_Proof`. It also scans embedded ML blocks (`ML`, `ML_prf`, `ML_val`, `ML_command`, `setup`, `local_setup`, `declaration`, `tactic`, `raw_tactic`, `method_setup`, `attribute_setup`, `simproc_setup`, translations, `oracle`) and referenced `ML_file` / `SML_file` targets (stripping nested SML comments while keeping string literals visible) for `Skip_Proof`, `quick_and_dirty`, `add_oracle`, `add_axiom`, `cheat_tac` and `oracle`, and fails on missing or escaping `ML_file` paths.
* **Non-vacuity witnesses (V4)**: every `[[theorem]]` marked `dynamic_policy = true` in `project/plan.toml` must declare a `witness` lemma. When the theorem is marked `proved`, `audit.py` requires the witness lemma to exist in the same theory and contain no `sorry` or `oops`.

## AI-assisted proving and provenance (O10, S9)

AI-assisted and neurosymbolic proving tools are tracked through metrics **AI1** to **AI6**:

* Every theorem marked `proved_by = "ai-assisted"` or `proved_by = "ai-auto"` must link to a validated TOML record under [`proofs/provenance/`](../../proofs/provenance/) containing `theorem`, `model`, `prompt`, `tool_version` and `date` (metric **AI5**).
* Evaluation on a held-out benchmark drawn from seL4 and the Archive of Formal Proofs (**AI2**) must document checks for training-data contamination.
* Human effort (**AI3**), rejection/misleading-attempt rate (**AI4**) and compute cost (**AI6**) are recorded as manual `[[measurement]]` entries so AI speed-ups are backed by evidence rather than anecdote.

### Monitoring prover runs

An `eval` run reports to the [agent log](../../agentlog/README.md) as it works: the start and end of each attempt, obligations completed, and obligations left for a human. A run that crashes, hangs or is killed can therefore be seen from outside. The log is for watching runs. The SQLite run store and `summary.json` remain the evidence for metrics.

### Premise search and held-out facts

`python3 -m proofs.prover search` indexes the project’s theories with selected l4v and AFP sessions, at the versions pinned in `proofs/docker/Dockerfile`. It reads source text and does not run Isabelle, so it works without building l4v’s heaps. The [proofs README](../../proofs/README.md#searching-for-facts) describes its use and limits.

A proof worker that can look up a held-out lemma makes pass@k (**AI2**) meaningless, so held-out facts are removed before the index is built and never reach the saved copy:

* `benchmarks/proving/holdout.toml` lists the held-out facts, theories and sessions. It is empty until the benchmark (issue #32) is chosen.
* Removing a fact also removes any declaration whose text contains the same proposition, such as a copy for another architecture or a locale assumption, and any `lemmas` alias that names it.
* An entry that matches nothing in an indexed session is an error, so a misspelt name cannot leave its lemma in the index.
* A lemma that was restated in different words, or that follows from a held-out one, is not detected. The benchmark has to list those itself.

The `eval` command retrieves from the project’s own theories only, because `Agentic_seL4` cannot load l4v or AFP facts.

## Open questions

* How should bounded-deducibility security be specialised to the concrete sanitiser interface in `monitor.h`?
* What contamination-check protocol should govern the held-out seL4 and AFP benchmark for AI2?
