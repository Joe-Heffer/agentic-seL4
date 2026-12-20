# Project framework

How objectives, success criteria and progress metrics are recorded and reported.

| File | Contents |
| --- | --- |
| [objectives.md](objectives.md) | Project context, objectives (O1 to O5), technical challenges (C1 to C4) and success criteria (S1 to S5) |
| [metrics.md](metrics.md) | Definition and measurement method for each metric (F, P, A and R groups) |
| [progress.md](progress.md) | Current status, generated; do not edit by hand |
| [`project/plan.toml`](../../project/plan.toml) | The register: the single machine-readable source for all of the above |

## How the parts fit together

```text
project/plan.toml ─────────────┐
sandbox/model (reference model) ├─► scripts/progress.py ─► docs/project/progress.md
evaluation/scenarios/*.toml ───┘
```

* Objectives are linked to success criteria, and criteria to metrics, in the register. `progress.py` refuses a register in which an objective has no criterion, a metric supports no criterion, or a reference points nowhere.
* Metric values come either from the repository (operations implemented, scenario results, trusted code size) or from `[[measurement]]` entries for figures that need hardware or real agents.
* `make test` fails if `progress.md` is out of date, so the report in the repository always matches the register and the code.

## Routine changes

| To | Do |
| --- | --- |
| Record a monitor operation working on seL4 | Set its `sel4` status to `done` in the register |
| Port a tool | Set the tool’s status, once a scenario exercises it on seL4 |
| Add an agent-escape scenario | Add a file under `evaluation/scenarios/`; see [`evaluation/README.md`](../../evaluation/README.md) |
| Record a benchmark or baseline result | Add a `[[measurement]]` entry |
| Record a red-team finding | Add a `[[redteam_issue]]` entry and a scenario that reproduces it |
| Mark a criterion met | Change its `status`, citing the evidence in `note` |

Then run `make progress` and commit the register and the report together.
