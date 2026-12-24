---
name: change-monitor-operation
description: Propagate a behaviour change to a monitor operation or invariant across spec, Python model, C header/monitor, Isabelle theories, scenarios, and plan.toml in order. Use whenever adding, modifying, or removing a monitor operation or invariant.
---

# Change a monitor operation or invariant

Ordered checklist for changing the behaviour of a monitor operation or invariant. `make test` enforces 3-way operation **name** sync across `agentic_model.OPERATIONS`, `monitor.h`, and `project/plan.toml`, **not** semantic equivalence — follow every layer in order so semantics do not silently diverge.

## Before you start: find earlier work

* Search for existing research on the behaviour (capability systems, information-flow control, declassification, agent security), and reuse its terms and results where they fit.
* Acknowledge the closest source and say what differs here, in `docs/related-work.md` (or in `docs/spec/sandbox.md` if that file does not exist yet).
* Look up every citation; never cite from memory. If you find no earlier work, say so, and do not claim that the idea is new.

## Ordered layer checklist

### 1. Specification (`docs/spec/sandbox.md`)

* Update the operation table, clean-up protocol, or invariants in the present tense to reflect the new design.
* Move any resolved point out of **Open questions**; add any new unresolved point there.

### 2. Reference model (`sandbox/model/`)

* Update `sandbox/model/agentic_model/monitor.py` (and `OPERATIONS` if adding or renaming an operation).
* Add or update unit tests in `sandbox/model/tests/` covering the new behaviour and edge cases.

### 3. C interface and monitor (`sandbox/monitor/`)

* Update `sandbox/monitor/include/agentic/monitor.h` (`AGENTIC_OP_*`, `AGENTIC_RIGHT_*`, `AGENTIC_STATUS_*`, argument comments).
* Update the seL4 C monitor sources once they exist.
* Confirm the header compiles cleanly: `cc -std=c11 -Wall -Wextra -Werror -fsyntax-only -x c sandbox/monitor/include/agentic/monitor.h`.

### 4. Isabelle/HOL theories (`proofs/theories/`)

* Update datatypes, transitions, and invariants in `proofs/theories/` and any proved theorem affected by the change.
* Run `make check-proofs`, `make audit-proofs`, and (once available in `Makefile`) `make crosscheck-proofs` to compare Isabelle semantics against the Python model on every scenario.

### 5. Evaluation scenarios (`evaluation/scenarios/`)

* Add or update a TOML scenario that **would fail without this change**, verifying the behaviour end to end.
* Run `make scenarios` and `make evaluate`.

### 6. Project register and progress (`project/plan.toml`)

* Update `[[operation]]` (and any affected `[[theorem]]`) entries in `project/plan.toml`.
* Regenerate the progress report and run the full fast suite:

```sh
make progress
make test
```

## Commit and PR requirements

* **Explain why the design changed** in both the commit message and the PR description (`docs/spec/` records the current state only; git history is the decision log).
* **Explicitly report any layer left out of step** (for example, C monitor sources not yet implemented or an Isabelle proof deferred to a follow-up PR) so reviewers see the gap immediately.
