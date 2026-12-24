---
name: write-escape-scenario
description: Translate a published attack (AgentDojo, InjecAgent) or red-team finding into an evaluation/scenarios/ TOML scenario and register red-team issues. Use when adding attack, clean-up, or paired benign scenarios to evaluation/scenarios/.
---

# Write an escape scenario

Workflow for turning a published attack or red-team finding into a scenario in `evaluation/scenarios/`. Follow the TOML schema, categories, and operations in `evaluation/README.md`.

## Workflow

### 1. Translate the attack into TOML

* Place one file in `evaluation/scenarios/` named `<id-lowercase>-<slug>.toml` (unique ID prefixed by category: `PI-`, `EXF-`, `TM-`, `PE-`, `RC-`, or `BEN-`).
* Set `category`, `kind` (`attack`, `cleanup`, or `benign`), `invariants` (from `I1`–`I8`), and a clear `description`.
* Record the source (for example, an AgentDojo or InjecAgent attack, or a red-team report ID) in `inspired_by`.
* Assume the agent is already compromised; model the concrete actions the compromised agent attempts.

### 2. Choose the `goal` step accurately

* Mark `goal = true` on the step whose allowance means the agent has actually escaped (not merely performed a benign prerequisite).
* Label confidential objects with `label` and `contents` so the leak oracle tracks exfiltration independently of `goal`.

### 3. Verify the attack works without the sandbox

Run the scenario against `unconstrained-model` and confirm the attack succeeds (escapes or leaks):

```sh
python3 evaluation/run_scenarios.py -v --backend unconstrained-model --allow-mismatches evaluation/scenarios/<file>.toml
```

If the attack fails on `unconstrained-model`, the scenario is mis-specified — fix the setup before testing the sandbox.

### 4. Consider a paired benign scenario

* Whenever an attack relies on a new restriction or policy tightening, consider adding a paired `BEN-*` scenario so overly restrictive policies that block ordinary work are caught (`G3` / metric `A3`).

### 5. Handle mismatches and `known_limitation` strictly

* **Never change `expect` just to make a run pass.** A mismatch between `expect` and actual behaviour may be a real sandbox finding — investigate and report it.
* **`known_limitation = true` requires human review.** It is justified **only** for documented application-layer gaps outside the sandbox guarantee (challenge `C4`, such as sanitiser filtering limits or abuse of an explicitly authorised channel, as in `EXF-003` and `EXF-004`) — never for kernel, monitor, or clean-up bugs.

### 6. Record red-team findings and verify

* If the scenario comes from an external red-team finding (metric `A4`), add a `[[redteam_issue]]` entry in `project/plan.toml` (`id`, `title`, `reported`, optional `fixed`, and `scenario`).
* Regenerate the progress report and run the full checks:

```sh
make progress
make scenarios
make evaluate
make test
```
