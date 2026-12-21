# Formal proving specification

The design of Strand 2 (formal proving work) as it currently stands. It accompanies [sandbox.md](sandbox.md), which specifies the runtime monitor, and maps directly to objectives `O6` to `O10`, challenges `C5` to `C8`, criteria `S6` to `S10`, and planned theorems `THM-01` to `THM-11` in [`project/plan.toml`](../../project/plan.toml).

## Relationship to the reference model

The executable reference model in [`sandbox/model`](../../sandbox/model) specifies the monitor’s state and operations. The Isabelle/HOL theories in [`proofs/theories/`](../../proofs/theories/) mirror that structure:

* `Agentic_Model.thy` defines the abstract datatypes (`right`, `obj_kind`), state records (`cap`, `obj_state`, `pd_state`, `monitor_state`), and `admits`.
* `Agentic_Semantics.thy` defines the executable operational semantics (`init_state`, `add_object`, `ensure_pd`, `exec_action`, `step`, `steps`, `wf_state`, and scenario check predicates) covering all 6 monitor operations, 6 domain actions, and 2 server actions.
* `Agentic_Export.thy` exports the executable semantics to SML (`Agentic_Monitor`) using pure `HOL/Main` helpers without extra session dependencies.
* `Agentic_Invariants.thy` states invariants I1 to I7, theorems `THM-01` to `THM-07`, and the corresponding V4 non-vacuity witnesses; its proofs remain work in progress outside the default `ROOT` session.
* [`proofs/crosscheck_scenarios.py`](../../proofs/crosscheck_scenarios.py) runs the exported SML semantics under Poly/ML and cross-checks every step outcome and external leak pair against the Python reference model across all 19 scenarios in [`evaluation/scenarios/`](../../evaluation/scenarios/).

The `Agentic_seL4` session is checked by `Isabelle2025-2` in continuous integration (`.github/workflows/isabelle.yml`, via `make check-proofs`) with `quick_and_dirty=false`, cross-checked against the scenario suite via `make crosscheck-proofs`, and statically audited by `proofs/audit.py`.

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

## Open questions

* How should bounded-deducibility security be specialised to the concrete sanitiser interface in `monitor.h`?
* What contamination-check protocol should govern the held-out seL4 and AFP benchmark for AI2?
