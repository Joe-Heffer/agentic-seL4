---
name: run-experiment
description: Plan, run, and record prover evaluations and seL4 benchmarks locally or on Stanage HPC with manifests, contamination checks, and plan.toml measurements. Use when preparing or recording live prover evaluations, ablations, or seL4 performance benchmarks.
---

# Run an experiment

Workflow for running live prover evaluations (`AI1`–`AI6`) and seL4 performance benchmarks (`P1`, `P2`), and recording their results reproducibly.

## Hard rejections (never allow)

* **Never report mock results** (`--mock`, `PROVER_MOCK=1`, `BUILD_MOCK=1`, `mock: true` such as `hpc/profiles/local-mock/config.yaml`) as evidence of prover performance. Mock runs are pipeline smoke tests only. Snakemake adds the `mock-baseline` model from `hpc/workflow/config.yaml` to every sweep, even with your own `--configfile`: leave its rows of `comparison.md` and `comparison.json` out of anything you report.
* **Never report QEMU timings as `P1` or `P2` results.** `P1` and `P2` require real hardware (`sel4-hw`, using the seL4 cycle counter for `P1`, with inference time reported separately for `P2`).
* **Never store or process restricted or sensitive data, prompts, or secrets on Stanage.** Stanage filestores are not encrypted at rest. The sole exception is an LLM provider API key for a hosted-model job (`prover_eval_cpu.sbatch` or the Snakemake `api` backend): export it in the submitting shell environment only (for example via `read -rs`), never write it to any file, script, Slurm config, shell history, or `notes.md`, and use a spending-limited key. In a Snakemake config, `api_key_env` holds the environment variable name (such as `OPENAI_API_KEY`), never the key itself.

## Workflow

### 1. Choose the execution environment

* **Local run:** small prover runs with `python3 -m proofs.prover eval` (run `python3 -m proofs.prover eval --help` for live flags; overview in [`proofs/prover/README.md`](../../../proofs/prover/README.md)). A live run needs a running Isabelle server ([set-up](../../../proofs/docker/README.md)), `--isabelle-session Agentic_seL4` (the CLI defaults to `HOL`), and `--output <dir>` (without it, nothing is written to disk).
* **Stanage HPC:** multi-model or multi-suite prover sweeps via Snakemake ([`hpc/README.md`](../../../hpc/README.md)), or standalone Slurm + Apptainer jobs ([`hpc/stanage/README.md`](../../../hpc/stanage/README.md)). Offline GPU jobs (`prover_eval_gpu.sbatch` / Snakemake `vllm`) need no API key; hosted CPU jobs (`prover_eval_cpu.sbatch` / `api`) need outbound network access and an env-var-only key.
* **seL4 benchmarks:** `P1` and `P2` cannot be run yet, because the hardware target and the measuring programs do not exist (issue #70). Stop and tell the person who asked. [`benchmarks/README.md`](../../../benchmarks/README.md) gives the procedure to follow once they do.

### 2. Check the benchmark before paying for a run

* `benchmarks/proving/dev_suite.toml` is not held out. Its results are never evidence for `AI2`.
* `benchmarks/proving/holdout_suite.toml` is the held-out suite for `AI2`. Follow its [protocol](../../../docs/proposals/holdout-protocol.md#rules-for-a-run): run `python3 -m proofs.prover holdout` with both baselines first and keep its output, then pass `--model-cutoff` and `--no-feedback`.
* Record an `AI2` figure only if at least 12 lemmas were published after the model’s cut-off, and say that the kernel proofs are not covered.
* Never commit `*.attempts.jsonl`, `runs.sqlite` or logs of a held-out run, whatever step 6 says for other runs. They contain the statements.

### 3. Agree cost and compute budget before starting

Confirm the model, the worst-case cost and the Slurm resource request with a human before any paid API run or large compute/GPU sweep.

* **Pass the current token prices on every paid run:** `--llm-input-cost` and `--llm-output-cost` (USD per 1M tokens), `LLM_INPUT_COST` and `LLM_OUTPUT_COST` for the CPU job, or `input_cost` and `output_cost` in the Snakemake config. They default to 0, which records every call as free, so the dollar cap never triggers and `AI6` is wrong.
* **Work out the worst case:** the caps are fixed in `default_ablation_configs()` and `factor_ablation_configs()` (`proofs/prover/evaluate.py`). The default ones allow $0.50 and 60 seconds for each obligation in each of three configurations, and are checked only between waves of calls, so a run can exceed them. The nine obligations of the dev suite allow about $13.50 plus any overshoot.
* **Limit the whole run** with `--max-run-cost` and `--llm-max-tokens` ([details](../../../proofs/prover/README.md#running-with-a-live-model)). The Stanage scripts and Snakemake do not pass these options yet, so nothing limits a whole run there. Ask the human to set a spending limit with the provider as well. If the worst case is more than they agreed, do not start.

### 4. Record the run’s provenance

No single file holds everything, and local runs write no manifest. Use a fresh output directory for each run: rerunning into the same directory overwrites `summary.json` and `*.attempts.jsonl` while appending to `runs.sqlite`. **Before starting**, write a `notes.md` to keep with the results, containing:

* the full commit (`git rev-parse HEAD`) and uncommitted changes (`git status --porcelain`);
* the exact model ID, and the checkpoint revision for open weights;
* the hardware (CPU and GPU type), suite, backend, worker count (`NUM_WORKERS`) and token prices;
* the full command, without any key.

Keep it with the files that the run writes:

| File | Holds |
| --- | --- |
| `summary.json` | Suite, short commit, results and failure taxonomy |
| `*.attempts.jsonl` | Each attempt, with the model that answered |
| `runs.sqlite` | Budget and configuration, and every attempt as it finishes |
| `run_manifest.json` (Stanage scripts only) | Full commit, dirty state, host, version pins and Slurm variables |

### 5. Report all outcomes

* **Report failed and partial runs as well as successful ones**, with the failure taxonomy for `AI4` and Slurm `seff` efficiency where applicable.
* A failed run usually has no `summary.json` or `run_manifest.json`. Keep `notes.md` and whatever exists of `runs.sqlite`, `*.attempts.jsonl`, `worker-*.log`, `vllm.log` and the Slurm or Snakemake log, and state how many obligations finished in each configuration.

### 6. Record the results

* Check which models answered. If `mock-worker` or `mock-sketcher` appears, the results are not evidence:

  ```sh
  grep -oh '"model": "[^"]*"' <results-dir>/*.attempts.jsonl | sort | uniq -c
  ```

* For a held-out run, commit only `notes.md`, `summary.json` and the output of the checks.
* Copy the results into the repository and commit them, because `workspace/` is git-ignored and Stanage fastdata is not backed up. Prover runs go in `benchmarks/results/proving/<run>/` (`notes.md`, `summary.json`, `*.attempts.jsonl`, `runs.sqlite`, and `run_manifest.json` if present; include logs only when documenting a failed or partial run). `P1` and `P2` results go in `benchmarks/results/YYYY-MM-DD-<what>.json` and must pass `python3 benchmarks/sandbox/results.py`.
* Add headline figures as `[[measurement]]` entries in `project/plan.toml` (`metric`, `value`, unquoted `date`, `backend`, and `source` giving the committed file’s path) for manual metrics: `AI4` and `AI6`, plus `AI2`, `AI3`, `P1`, and `P2` once available ([`docs/project/metrics.md`](../../../docs/project/metrics.md)). `AI1` and `AI5` are computed automatically from `[[theorem]]` and `proofs/provenance/`. Name the suite in `value`.
* Regenerate the progress report and run the fast suite:

  ```sh
  make progress
  make test
  ```
