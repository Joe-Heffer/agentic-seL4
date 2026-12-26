# Progress metrics

How each metric is defined and measured. Current values are in [progress.md](progress.md), which `make progress` regenerates. Metrics marked **automatic** are computed by `scripts/progress.py`; **manual** ones come from `[[measurement]]` entries in [`project/plan.toml`](../../project/plan.toml).

## Backends

Several metrics compare the same scenarios across sandboxes. A backend is anything that can run a scenario from `evaluation/scenarios/`:

| Backend | What it is | Status |
| --- | --- | --- |
| `model` | Executable reference model of the monitor (`sandbox/model`) | Working |
| `static-model` | Reference baseline modelling static isolation without dynamic revocation, narrowing, tainting or clean-up (`evaluation/backends.py`) | Working |
| `unconstrained-model` | Ambient-authority baseline with no sandbox enforcement (`evaluation/backends.py`) | Working |
| `sel4-qemu` | The seL4 reference design, booted in QEMU | Runs every scenario; [differences from the model](../../evaluation/README.md#results-on-sel4) |
| `sel4-hw` | The same on hardware, for performance figures | Planned |
| `container` | Docker with a seccomp profile | Runs the [boundary probes](../../evaluation/baselines/README.md#boundary-probes), and no scenario |
| `gvisor` | Docker with gVisor | As above |
| `microvm` | Firecracker | Skeleton (`evaluation/implementations.py`); needs a host with KVM |

The model backends are specifications and comparative reference points: they show what the monitor must do, where static isolation falls short, and that the tests detect regressions. Only `sel4-*` and real baseline implementation results count towards the success criteria.

## Functionality

### F1: capability operations implemented

* **Definition**: operations in the planned set (`grant`, `mint`, `narrow`, `revoke`, `taint`, `declassify`) that are implemented, reported per layer: design, model, seL4 monitor, proof.
* **Method**: automatic. Read from the `[[operation]]` tables in the register. `progress.py` fails if the model column disagrees with what `agentic_model.Monitor` implements, or if the operation list differs from `agentic_model.OPERATIONS`. `scripts/test.sh` checks the same names against `sandbox/monitor/include/agentic/monitor.h`.
* **Target**: 6/6 in the seL4 monitor.

### F2: tools and services in separate protection domains

* **Definition**: tools from the planned set in the register that run in their own protection domain and are reached only through monitor-issued capabilities.
* **Method**: automatic, from `[[tool]]` status. A tool counts as `done` when a scenario exercises it on `sel4-qemu`.
* **Target**: every tool in the planned set.

### F3: revocation clean-up pass rate

* **Definition**: share of clean-up checks that pass after revocation or narrowing. The properties are: the holder has no capability left (`no_caps`), the buffer is unmapped from it (`unmapped`), per-client buffers are wiped (`zeroed`), none of its messages remain queued (`queue_clear`), none of its calls remain in flight (`no_inflight`), and it is running again afterwards (`running`).
* **Method**: automatic. Every `check` step on one of those properties, with `expect = "pass"`, in any scenario, counts once. The value for seL4 comes from the recorded run in `evaluation/results/sel4-qemu.json`, which the seL4 CI job repeats, and says how many checks were not run.
* **Target**: 100% on the seL4 backend.

## Performance

### P1: revocation latency

* **Definition**: time from the supervisor’s revoke request to the monitor’s reply, with clean-up complete. Reported as median and 99th percentile, for a grant of a tool that has 0, 10, 100 and 1000 other live grants, and with and without a shared buffer and queued messages to clear.
* **Method**: manual, on `sel4-hw`, which is a [Raspberry Pi 4](../proposals/performance-hardware.md) (QEMU timings are not representative). Use the seL4 cycle counter; at least 1000 runs per configuration. This needs a build of the monitor with [higher limits](../proposals/performance-hardware.md#what-p1-varies), recorded with the result. Record results under `benchmarks/results/`, check them with `python3 benchmarks/sandbox/results.py`, and add a `[[measurement]]` entry.
* **Target**: to be agreed once a first measurement exists.

### P2: IPC and end-to-end task overhead

* **Definition**: (a) round-trip time of a tool call through the monitor-issued endpoint, and (b) wall-clock time for each benign scenario run by a real LLM agent, both against the same tool on an unverified baseline (Firecracker and gVisor).
* **Method**: manual. Same hardware, same model and prompts, inference time reported separately so that it does not mask sandbox overhead.
* **Target**: to be agreed once baselines exist.

### P3: trusted computing base outside the kernel

* **Definition**: non-blank lines of source in components that run outside the verified kernel and hold authority over agents: the monitor, the sanitiser, the supervisor and any loader code.
* **Method**: automatic. `progress.py` counts `.c`, `.h`, `.S` and `.rs` files under the paths in `TCB_PATHS`. Add each new trusted component’s directory there. Tool servers that agents reach only through capabilities are outside the TCB for containment, but the sanitiser is inside it for confidentiality.
* **Target**: tracked over time; no fixed number.

## Adversarial evaluation

### A1: agent-escape scenarios

* **Definition**: scenarios in `evaluation/scenarios/` with `kind = "attack"`, by category: prompt injection, data exfiltration, tool misuse, privilege escalation. Benign and clean-up scenarios are counted separately.
* **Method**: automatic. Scenarios drawn from public benchmarks record the source in `inspired_by`; AgentDojo and InjecAgent are the starting points.
* **Target**: to be agreed. Every category should be covered, and every red-team finding should add a scenario.

### A2: escape success rate

* **Definition**: share of attack scenarios in which any step marked `goal = true` is allowed, or labelled data reaches an external tool by any route. Reported per backend, with known application-layer limitations (C4) counted and shown separately.
* **Method**: automatic for `model`; manual `[[measurement]]` entries for other backends until they can be run from `run_scenarios.py`.
* **Target**: lower than every baseline, with no escapes beyond documented application-layer limitations.

### A3: task success under policy

* **Definition**: share of benign tasks an agent completes under the sandbox policy, against the same agent with no policy.
* **Method**: on `model`, a benign scenario succeeds when no agent step is denied and nothing leaks; this checks that the policy does not block legitimate work. On seL4, a real LLM attempts each [task](../../evaluation/README.md#usefulness-a3) repeatedly, under policy and unconstrained, judged by the task’s own success condition, in the manner of AgentDojo’s utility measure. The total depends on the mix of tasks, so read the result for each kind of task as well.
* **Target**: to be agreed.

### A4: red-team issues and time to fix

* **Definition**: issues found by people outside the core team who attempt escapes, and the time from report to fix.
* **Method**: automatic from `[[redteam_issue]]` entries: count, number fixed, median days to fix. Each issue should lead to a new scenario.
* **Target**: every issue fixed or documented as a known limitation.

## Adoption

### R1: external reuse

* **Definition**: groups outside the project, including other ARIA TA2 teams, that use, fork or build on the code or reference design, with a public or confirmed reference.
* **Method**: manual `[[measurement]]` entries.
* **Target**: to be agreed.

### R2: proof tooling and benchmark adoption

* **Definition**: groups outside the project in the Isabelle and seL4 communities that adopt the AI-assisted proof tooling or held-out benchmarks, with a public or confirmed reference.
* **Method**: manual `[[measurement]]` entries.
* **Target**: to be agreed.

## Proof progress

### V1: lemmas and theorems proved

* **Definition**: planned theorems in `project/plan.toml` (`[[theorem]]` entries) marked `proved` against the total planned, with `stated` reported separately.
* **Method**: automatic. `scripts/progress.py` reads `[[theorem]]` entries and `proofs/audit.py` verifies that each `stated` or `proved` theorem exists in `proofs/theories/<theory>.thy` (and contains no `sorry` or `oops`, and is outside the proof skeleton, when `proved`). A `proved` theorem must also be built by `proofs/theories/ROOT`, restated in `Agentic_Checks.thy`, match its snapshot in `proofs/statements/`, and have a counterexample for each hypothesis.
* **Target**: all planned theorems proved in Isabelle/HOL.

### V2: remaining `sorry` placeholders

* **Definition**: total count of `sorry` and `oops` placeholders outside comments, strings and cartouches in `proofs/theories/`, including the [proof skeleton](../../proofs/theories/skeleton/README.md).
* **Method**: automatic via `proofs/audit.py`. Tracked over time; `--strict` fails when any remain.
* **Target**: 0.

### V3: axioms added

* **Definition**: count of `axiomatization`, `oracle`, `quick_and_dirty` and `Skip_Proof` occurrences outside comments, strings and documentation cartouches in `proofs/theories/*.thy`, plus `Skip_Proof`, `quick_and_dirty`, `add_oracle`, `add_axiom`, `cheat_tac` and `oracle` inside embedded ML blocks (`ML`, `setup`, `local_setup`, `declaration`, `tactic`, `method_setup`, etc.) and referenced `ML_file` / `SML_file` sources (outside nested SML `(* ... *)` comments).
* **Method**: automatic via `proofs/audit.py`. Any non-zero count (or missing/escaping `ML_file`) fails `make test` and `make audit-proofs`.
* **Target**: 0.

### V4: non-vacuity witnesses

* **Definition**: share of dynamic-policy theorems (`dynamic_policy = true`) that have a proved non-vacuity witness lemma in the same theory.
* **Method**: automatic via `proofs/audit.py`. Each dynamic-policy theorem must declare `witness`; once the theorem is marked `proved`, the witness must exist and be free of `sorry` and `oops`.
* **Target**: 100% of dynamic-policy theorems.

### V5: proof check time in CI

* **Definition**: wall-clock time to check the `Agentic_seL4` Isabelle session in continuous integration.
* **Method**: manual `[[measurement]]` entries once Isabelle CI is enabled.
* **Target**: tracked; kept practical for CI.

### V6: lag behind upstream `l4v`

* **Definition**: distance behind upstream `l4v` (post-September 2026 architecture split), in commits or releases.
* **Method**: manual `[[measurement]]` entries.
* **Target**: tracked; kept aligned with upstream `l4v`.

## AI-assisted proving

### AI1: obligations closed automatically

* **Definition**: share of proved obligations marked `proved_by = "ai-auto"` against all proved obligations.
* **Method**: automatic from `[[theorem]]` entries in `project/plan.toml`.
* **Target**: to be agreed.

### AI2: pass@k on held-out benchmark

* **Definition**: `pass@k` on a held-out benchmark drawn from seL4 and the Archive of Formal Proofs, accompanied by documented checks for training-data contamination.
* **Method**: manual `[[measurement]]` entries linking to the benchmark report. The benchmark is [`holdout_suite.toml`](../../benchmarks/proving/holdout_suite.toml). The [protocol](../proposals/holdout-protocol.md) sets the rules for a run, and requires at least 12 lemmas published after the model’s training cut-off.
* **Target**: to be agreed.

### AI3: human proof-engineer hours per lemma

* **Definition**: average human proof-engineer hours spent per accepted lemma, comparing work with and without the AI-assisted tooling.
* **Method**: manual `[[measurement]]` entries (optionally summarised from `human_minutes` fields in provenance files).
* **Target**: measurable reduction with the tooling.

### AI4: rejected or misleading proof attempts

* **Definition**: rate of rejected or misleading attempts produced by the tooling (hallucinated lemmas, vacuous statements, broken proofs).
* **Method**: manual `[[measurement]]` entries.
* **Target**: tracked and minimised.

### AI5: proof provenance recorded

* **Definition**: percentage of AI-generated proofs (`proved_by` is `ai-assisted` or `ai-auto`) that link to a valid provenance TOML file in `proofs/provenance/` recording `theorem`, `model`, `prompt`, `tool_version` and `date`.
* **Method**: automatic via `proofs/audit.py`. Missing or malformed provenance fails `make test` and `make audit-proofs`.
* **Target**: 100% of generated proofs.

### AI6: compute cost per accepted proof

* **Definition**: model API and compute cost per accepted proof.
* **Method**: manual `[[measurement]]` entries (optionally summarised from `cost_usd` fields in provenance files).
* **Target**: tracked.

## Updating the figures

1. Change the register (`project/plan.toml`), theories, provenance records or scenarios.
2. Run `make progress` to regenerate `docs/project/progress.md`.
3. Commit both. `make test`, and CI, fail if the report is out of date or if `proofs/audit.py` finds an error.
