# Project framework

How objectives, success criteria and progress metrics are recorded and reported. See the [documentation hub](../README.md) for the full learning path across the repository.

| File | Contents |
| --- | --- |
| [objectives.md](objectives.md) | Project context, objectives (`O1` to `O10`), technical challenges (`C1` to `C8`), success criteria (`S1` to `S10`) and shared outcomes |
| [metrics.md](metrics.md) | Definition and measurement method for each metric (F, P, A, R, V and AI groups) |
| [GitHub project](https://github.com/users/Joe-Heffer/projects/1) | The plan: tasks, their order and the decisions that are open |
| [progress.md](progress.md) | Current status, generated; do not edit by hand |
| [`project/plan.toml`](../../project/plan.toml) | The register: the single machine-readable source for all of the above |

## How the parts fit together

```mermaid
flowchart LR
    Plan["project/plan.toml"] --> Prog["scripts/progress.py"]
    Model["sandbox/model"] --> Prog
    Scen["evaluation/scenarios/*.toml"] --> Prog
    Proofs["proofs/theories &amp; provenance"] --> Audit["proofs/audit.py"]
    Audit --> Prog
    Prog --> Report["docs/project/progress.md"]
```

* Objectives are linked to success criteria, and criteria to metrics, in the register. `progress.py` refuses a register in which an objective has no criterion, a metric supports no criterion, or a reference points nowhere.
* Metric values come either from the repository (operations implemented, scenario results, trusted code size, proof audit results) or from `[[measurement]]` entries for figures that need hardware, Isabelle CI or real agents.
* `make test` fails if `progress.md` is out of date or if `proofs/audit.py` finds an error, so the report in the repository always matches the register, the code and the theories.

## Routine changes

| To | Do |
| --- | --- |
| Record a monitor operation working on seL4 | Set its `sel4` status to `done` in the register |
| Port a tool | Set the tool’s status, once a scenario exercises it on seL4 |
| Add an agent-escape scenario | Add a file under `evaluation/scenarios/`; see [`evaluation/README.md`](../../evaluation/README.md) |
| Accept a community scenario | Move it from `community/submissions/`; see [`community/README.md`](../../community/README.md#for-maintainers) |
| Update a theorem’s proof status | Update `[[theorem]]` in the register (and add a provenance TOML for AI-generated proofs); run `make audit-proofs` |
| Record a benchmark or baseline result | Add a `[[measurement]]` entry |
| Record a red-team finding | Add a `[[redteam_issue]]` entry and name the scenario that reproduces it. `make progress` fails if that scenario does not exist |
| Mark a criterion met | Change its `status`, citing the evidence in `note` |

Then run `make progress` and commit the register and the report together.
