---
name: change-monitor-operation
description: Propagate a behaviour change to a monitor operation or invariant across spec, Python model, C header/monitor, Isabelle theories, scenarios, and plan.toml in order. Use whenever adding, modifying, or removing a monitor operation or invariant.
---

# Change a monitor operation or invariant

`make test` checks 3-way operation **name** sync across `agentic_model.OPERATIONS`, `monitor.h`, and `project/plan.toml`, not semantic equivalence. Work through each layer in order so semantics do not silently diverge.

## Layers

1. **Specification (`docs/spec/sandbox.md`):** Update the operation table, clean-up protocol, or invariants in the present tense. Move resolved points out of **Open questions** and add any new ones there.
2. **Reference model (`sandbox/model/`):** Update `sandbox/model/agentic_model/monitor.py` (and `OPERATIONS` if adding or renaming an operation) and add or update unit tests in `sandbox/model/tests/`.
3. **C interface and monitor (`sandbox/monitor/`):** Update `sandbox/monitor/include/agentic/monitor.h` and `src/core.c`, then check that the core still matches the model:

   ```sh
   python3 -m unittest discover -s sandbox/tests
   ```

4. **Isabelle/HOL theories (`proofs/theories/`):** Update datatypes, transitions, invariants, and any affected theorem. Run `make check-proofs`, then `python3 -m proofs.statements --update`, and check that the diff of `proofs/statements.txt` shows only the intended change of meaning. Then run `make audit-proofs`.
5. **Evaluation scenarios (`evaluation/scenarios/`):** Add or update a TOML scenario that **fails without this change**, then run `make scenarios`.
6. **Project register (`project/plan.toml`):** Update `[[operation]]` (and any affected `[[theorem]]`) entries, then run:

   ```sh
   make progress
   make test
   ```

## In the commit and PR

* Explain *why* the design changed (the spec records current state only).
* Explicitly report any layer left out of step (for example, a stub in `platform_sel4.c` or a deferred Isabelle proof).
