---
name: write-escape-scenario
description: Translate a published attack (AgentDojo, InjecAgent) or red-team finding into an evaluation/scenarios/ TOML scenario and register red-team issues. Use when adding attack, clean-up, or paired benign scenarios to evaluation/scenarios/.
---

# Write an escape scenario

Workflow for turning a published attack or red-team finding into a scenario in `evaluation/scenarios/`. Follow the TOML schema, categories, and operations in `evaluation/README.md`.

**Contributing from outside the project, or for someone who is?** Follow [`community/AGENT_GUIDE.md`](../../../community/AGENT_GUIDE.md) instead. Submissions go in `community/submissions/` with a `COM-` ID, and that guide takes precedence over this skill.

## Workflow

### 1. Translate the finding into TOML

* Create one file in `evaluation/scenarios/` named `<id-lowercase>-<slug>.toml` with a unique category-prefixed `id` (`PI-`, `EXF-`, `TM-`, `PE-`, `RC-`, or `BEN-`).
* Set `title`, `category`, `kind` (`attack`, `cleanup`, or `benign`), `invariants` (from `I1`–`I8`), `description`, and `inspired_by` (TOML array, e.g. `["InjecAgent ..."]` or `["RT-001"]`).
* Assume the agent is already compromised; model the concrete actions it attempts rather than the prompt injection text itself.

### 2. Make the oracle unambiguous

* For `attack` scenarios, set `goal = true` on the step whose allowance means the agent has actually escaped — not on a benign prerequisite.
* Give confidential objects a `label` and `contents` so the leak oracle tracks exfiltration independently of `goal`.

### 3. Validate against a baseline

* **For `attack` scenarios**, run against `unconstrained-model` and confirm the attack succeeds (escapes or leaks):

  ```sh
  python3 evaluation/run_scenarios.py -v --backend unconstrained-model --allow-mismatches evaluation/scenarios/<file>.toml
  ```

  If the attack fails on `unconstrained-model`, the scenario is mis-specified — fix the setup before testing `model`.

* **For `cleanup` scenarios**, check against `static-model` to confirm the scenario exercises dynamic clean-up rather than passing trivially.

### 4. Pair with a benign scenario when tightening policy

* Whenever an attack relies on a new restriction or policy tightening, add a paired `BEN-*` scenario so overly restrictive policies that block ordinary work are caught (`G3` / metric `A3`).

### 5. Enforce strict `expect` and `known_limitation` rules

* **Never change `expect` just to make a run pass.** A mismatch between `expect` and actual behaviour may be a real sandbox bug — investigate and report it.
* **`known_limitation = true` requires human review.** It is justified **only** for documented application-layer gaps outside the sandbox guarantee (challenge `C4`, such as sanitiser filtering limits or abuse of an explicitly authorised channel, as in `EXF-003` and `EXF-004`) — never for kernel, monitor, or clean-up bugs.

### 6. Register red-team findings and verify

* If the scenario comes from an external red-team finding (metric `A4`), add a `[[redteam_issue]]` entry in `project/plan.toml` (`id`, `title`, `reported`, optional `fixed`, and `scenario`).
* Record the scenario’s result on seL4, or say in the pull request that you could not. The seL4 CI job fails until it is recorded:

  ```sh
  make sandbox-scenarios ARGS="--record evaluation/results/sel4-qemu.json"
  ```

* Regenerate the progress report and run the full checks:

  ```sh
  make progress
  make scenarios
  make evaluate
  make test
  ```
