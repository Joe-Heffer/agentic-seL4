---
name: prove-theorem
description: State and prove Isabelle/HOL theorems registered in project/plan.toml with Nitpick checks, non-vacuity witnesses, and provenance records. Use when formalising or proving a registered theorem in proofs/theories/.
---

# Prove a registered theorem

Workflow for stating and proving a `[[theorem]]` entry in `project/plan.toml`. `proofs/audit.py` matches theorems by name and checks axiom/sorry hygiene, **not** whether a statement matches the specification — semantic fidelity is your responsibility.

## Workflow

### 1. Ground the statement before writing Isabelle

* Read the `[[theorem]]` entry in `project/plan.toml` (`theory`, `name`, `invariant`, `dynamic_policy`, `witness`).
* Read the corresponding invariant in `docs/spec/sandbox.md` and the matching transition in `sandbox/model/agentic_model/monitor.py`.
* Check `docs/spec/proofs.md` for session structure and l4v/AFP conventions.

### 2. Check for counterexamples first

* State the theorem in `proofs/theories/<theory>.thy` without weakening the specification.
* Run `nitpick` on the goal before investing in a proof; investigate any counterexample against the Python reference model rather than patching around it.

### 3. Prove cleanly

* Add **no axioms** (`axiomatization`, `oracle`, `quick_and_dirty`, `Skip_Proof`, or ML equivalents) and leave **no `sorry` or `oops`**.
* **Never weaken a statement or add an assumption** to make a proof succeed. If the statement as specified is unprovable or needs an extra precondition, stop and report the gap for human review.

### 4. Supply a non-vacuity witness for dynamic-policy theorems (V4)

* If `dynamic_policy = true` in `project/plan.toml`, prove the declared `witness` lemma in the same theory showing a reachable, non-trivial state satisfying the theorem's premises, with no `sorry` or `oops`.

### 5. Verify in Isabelle and with the auditor

```sh
make check-proofs   # Isabelle2025-2 session check (quick_and_dirty=false)
make audit-proofs   # axiom, sorry, non-vacuity and provenance audit
```

### 6. Record provenance and update the register

* If `proved_by` is `"ai-assisted"` or `"ai-auto"`, add `proofs/provenance/<theorem-id>.toml` following `proofs/provenance/README.md` (`theorem`, `model`, `prompt`, `tool_version`, unquoted `date`, plus optional `cost_usd` and `human_minutes`).
* Update the `[[theorem]]` entry's `status` (`stated` or `proved`) and `proved_by` in `project/plan.toml`.
* Regenerate the progress report and run the fast test suite:

```sh
make progress
make test
```

## Stop and ask a human when

* A theorem statement appears false, vacuous, or requires extra hypotheses not in `docs/spec/sandbox.md`.
* The Python reference model (`monitor.py`) disagrees with `docs/spec/sandbox.md` or the formalised Isabelle transition.
