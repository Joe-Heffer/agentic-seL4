# HPC workflow orchestration

`hpc/` provides a reproducible [**Snakemake**](https://snakemake.readthedocs.io/) workflow on top of the standalone [**Stanage**](https://docs.hpc.shef.ac.uk/en/latest/stanage/) [Slurm](https://slurm.schedmd.com/) + [Apptainer](https://apptainer.org/) scripts in [`stanage/`](stanage/README.md).

Core repository code and `make test` remain Python 3.11+ standard-library only; Snakemake and the Slurm executor plugin are optional dependencies used when orchestrating sweeps.

## Workflow architecture

The DAG in [`workflow/Snakefile`](workflow/Snakefile) chains the proving pipeline end to end:

```mermaid
flowchart LR
    Audit["audit_proofs<br/>(local)"] --> Heaps["build_heaps<br/>(build_heaps.sbatch)"]
    Heaps --> Eval["eval_prover<br/>(CPU or GPU sbatch)"]
    Eval --> Rep["report_single<br/>(local)"]
    Rep --> Agg["aggregate_reports<br/>(local)"]
```

* `audit_proofs` (local): runs `proofs/audit.py` and writes `{output_dir}/audit/audit.ok`.
* `build_heaps`: depends on `audit.ok`, `proofs/theories/*.thy` and `proofs/theories/ROOT`; runs `hpc/stanage/build_heaps.sbatch` once per theory change and records `build_summary.json` and `run_manifest.json`.
* `eval_prover`: wildcarded over `{suite}` and `{model}`; depends on `build_summary.json` and the suite TOML. Selects `prover_eval_gpu.sbatch` (`vllm` backend, requesting `gpu` partition + `--qos=gpu --gres=gpu:<type>:1`) or `prover_eval_cpu.sbatch` (`api` or `mock` backend).
* `report_single` (local): renders `{output_dir}/eval/{suite}/{model}/report.md` via `python3 -m proofs.prover report`.
* `aggregate_reports` (local): runs [`workflow/scripts/aggregate_reports.py`](workflow/scripts/aggregate_reports.py) to merge every `(suite, model)` `summary.json` and sibling `run_manifest.json` into `{output_dir}/reports/comparison.md` and `comparison.json`.

Editing a `.thy` file or `ROOT` automatically invalidates `build_heaps` and downstream evaluation jobs. Failed or interrupted jobs can be resumed with `--rerun-incomplete` without re-running completed `(suite, model)` pairs.

## Layout

| Path | Role |
| --- | --- |
| `hpc/workflow/Snakefile` | Snakemake DAG connecting audit, heap build, evaluations and reporting |
| `hpc/workflow/config.yaml` | Default suites, models, backend selection and resource settings |
| `hpc/workflow/requirements.txt` | Optional Snakemake + Slurm executor plugin requirements |
| `hpc/workflow/scripts/aggregate_reports.py` | Stdlib-only aggregator producing comparison Markdown and JSON |
| `hpc/workflow/tests/test_aggregate.py` | Unit tests for the report aggregator |
| `hpc/profiles/local-mock/config.yaml` | Offline local mock profile (no Slurm, Apptainer or API keys) |
| `hpc/profiles/stanage/config.yaml` | Stanage Slurm profile (`jobs: 12`, matching the per-user GPU cap) |
| `hpc/stanage/` | Standalone Apptainer/Slurm staging and batch scripts |

## Local mock run

Run the full workflow locally without Slurm, Apptainer or LLM endpoints:

```sh
python3 -m pip install -r hpc/workflow/requirements.txt
snakemake -s hpc/workflow/Snakefile --profile hpc/profiles/local-mock
```

Outputs are written under `workspace/hpc-runs/local-mock/` (git-ignored).

To inspect the DAG without executing jobs:

```sh
snakemake -s hpc/workflow/Snakefile --profile hpc/profiles/local-mock -n
```

## Stanage setup and execution

### 1. Create a Snakemake venv on Lustre fastdata

Keep the virtual environment under `/mnt/parscratch/users/$USER` rather than the 50 GB `$HOME` quota:

```sh
source hpc/stanage/env.sh
stanage_ensure_fastdata
stanage_ensure_python

VENV="${STANAGE_FASTDATA}/venv-snakemake"
python3 -m venv "$VENV"
source "${VENV}/bin/activate"
pip install -r hpc/workflow/requirements.txt
```

### 2. Stage Apptainer images and model weights

One-time staging still runs inside an interactive worker allocation because Apptainer is only installed on Stanage worker nodes:

```sh
salloc --cpus-per-task=4 --mem=16G --time=01:00:00
./hpc/stanage/00_setup.sh --with-vllm --model Qwen/Qwen2.5-Coder-7B-Instruct
exit
```

### 3. Configure suites and models

Copy or edit [`workflow/config.yaml`](workflow/config.yaml) (or pass `--configfile my_sweep.yaml`). Each entry under `models` uses one of three backends:

* `mock`: offline smoke test using `--mock` on CPU.
* `api`: calls an OpenAI-compatible HTTP endpoint from a CPU node (`prover_eval_cpu.sbatch`). Set `input_cost` and `output_cost` (USD per 1M tokens) so the per-obligation spending cap and `AI6` work, set `api_key_env` to the environment variable name (never the key itself), and export the key in the submitting shell only (see [`stanage/README.md`](stanage/README.md#storage-and-security)).
* `vllm`: runs an offline local vLLM server co-located with Isabelle workers on a single GPU node (`prover_eval_gpu.sbatch`). Set `gpu_type` to `a100`, `h100` or `h100nvl` to apply Stanage's per-GPU CPU/RAM defaults automatically.

### 4. Submit the sweep via Slurm

```sh
source "${STANAGE_FASTDATA}/venv-snakemake/bin/activate"
snakemake -s hpc/workflow/Snakefile \
    --profile hpc/profiles/stanage \
    --configfile my_sweep.yaml
```

Inspect the combined results in `<output_dir>/reports/comparison.md` and `<output_dir>/reports/comparison.json`.

For standalone single-job `sbatch` instructions and Stanage hardware limits, see [`stanage/README.md`](stanage/README.md).
