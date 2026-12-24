---
name: run-experiment
description: Plan, run, and record prover evaluations and seL4 benchmarks locally or on Stanage HPC with manifests, contamination checks, and plan.toml measurements. Use when preparing or recording live prover evaluations, ablations, or seL4 performance benchmarks.
---

# Run an experiment

Workflow for running live prover evaluations (`AI1`–`AI6`) and seL4 performance benchmarks (`P1`, `P2`), and recording their results reproducibly.

## Hard rejections (never allow)

* **Never report mock results** (`--mock`, `PROVER_MOCK=1`, `BUILD_MOCK=1`) as evidence of prover performance. Mock runs are pipeline smoke tests only.
* **Never report QEMU timings as `P1` or `P2` results.** `P1` and `P2` require real hardware (`sel4-hw`, using the seL4 cycle counter for `P1`, with inference time reported separately for `P2`).
* **Never store or process restricted or sensitive data, prompts, or secrets on Stanage.** Stanage filestores are not encrypted at rest.

## Workflow

### 1. Choose the execution environment

* **Local run:** small prover runs (`python3 -m proofs.prover eval ...`, see `proofs/prover/README.md`) or single-machine hardware benchmarks (`sel4-hw`).
* **Stanage HPC:** multi-model/multi-suite prover sweeps via Snakemake (`hpc/README.md`) or standalone Slurm + Apptainer jobs (`hpc/stanage/README.md`).

### 2. Agree cost and compute budget before starting

* Before starting any paid API run or large compute/GPU sweep, confirm the model, attempt/dollar/wall-clock caps, and Slurm resource request with a human.

### 3. Check benchmark contamination (AI2)

* Before reporting `pass@k` on a held-out seL4 or AFP benchmark, run and document the contamination checks required by metric `AI2` (`docs/spec/proofs.md`, `docs/project/metrics.md`).

### 4. Preserve the run manifest and provenance

* Keep `run_manifest.json` (and `summary.json`, `*.attempts.jsonl`, `runs.sqlite` for prover runs) alongside the results.
* Verify that every run records: git commit SHA and dirty state, exact model/checkpoint ID, hardware (CPU/GPU type or target board), and full configuration (suite, budget, backend, worker count).

### 5. Record results and report all outcomes

* **Report failed and partial runs as well as successful ones** (including failure-taxonomy breakdowns for `AI4` and Slurm `seff` efficiency where applicable).
* Add headline figures as `[[measurement]]` entries in `project/plan.toml` (`metric`, `value`, unquoted `date`, `backend`, and `source` pointing to the results file).
* Regenerate the progress report and run the fast suite:

```sh
make progress
make test
```
