# Stanage HPC workflows (University of Sheffield)

Reproducible Slurm + Apptainer workflows for running Strand 2 (Isabelle/HOL heap builds, upstream `l4v` verification, parallel prover evaluation and offline GPU LLM inference) on the University of Sheffield's **Stanage** HPC cluster.

All pinned versions (`Isabelle2025-2`, AFP `2026-02-06`, `l4v` and `seL4` commits) live in [`env.sh`](env.sh) and are checked against [`proofs/docker/Dockerfile`](../../proofs/docker/Dockerfile) by `scripts/test.sh`.

## Architecture

* **Staging in a worker allocation (`00_setup.sh`)**: on Stanage, Apptainer is installed on **worker nodes only**, not login nodes, and unprivileged user namespaces / fakeroot builds are disabled. Running `00_setup.sh` inside an interactive `salloc` session pulls pinned Docker/OCI images into `.sif` files (no `sudo` required) and optionally downloads AFP, `l4v`/`seL4` sources and HuggingFace model weights into Lustre fastdata so batch jobs run offline.
* **Container isolation**: every `apptainer exec` call uses `--containall --cleanenv --cwd /tmp` with explicit `--bind` mounts so host `~/.bashrc`, `~/.isabelle`, or `~/.local` files cannot affect reproducibility and Docker/OCI `WORKDIR` differences cannot break execution.
* **Environment export**: every `.sbatch` script sets `export SLURM_EXPORT_ENV=ALL` as recommended by the official Stanage Python and Apptainer guides.
* **Python module portability**: `env.sh` falls back to `Python/3.13.5-GCCcore-14.3.0` if system `python3` is older than 3.11; this version is installed on both Intel Icelake (H100 NVL) and AMD Znver3 (CPU, A100, H100) nodes.
* **Multi-worker safety**: `prover_eval_cpu.sbatch` and `prover_eval_gpu.sbatch` give each `isabelle server` worker its own writable `~/.isabelle` in node-local `$TMPDIR` while mounting pre-built heaps read-only at `/home/isabelle/.isabelle/heaps`. Temporary `.thy` snippets also stay in `$TMPDIR` rather than hammering Lustre.
* **Provenance**: every setup and batch job writes `run_manifest.json` (or `staging_manifest.json`) capturing the UTC timestamp, git commit/dirty state, hostname, Slurm variables, Apptainer version, pinned URIs/commits and the SHA-256 of the Isabelle `.sif` image.

## Storage and security

* **`$HOME` (`/users/$USER`, NFS, 50 GB or 300,000 files quota, no backups)**: keep only the git checkout here. Check usage with `quota -u -s`.
* **`/mnt/parscratch/users/$USER/agentic-sel4` (Lustre fastdata, no automated quota, no backups)**: stores `.sif` images, built heaps, downloaded sources, model weights, logs and results. `env.sh` creates directories with mode `700` and warns if your existing `/mnt/parscratch/users/$USER` directory is group- or world-readable (fix with `chmod 700` or `STANAGE_FIX_PERMS=1`).
* **`$TMPDIR` (node-local XFS temporary store)**: holds per-worker Isabelle runtime state, scratch `.thy` snippets and caches; deleted automatically by Slurm when the job ends. Node totals: ~837 GB (CPU / large / very large memory), ~2.6 TB (A100), ~0.9 TB (H100), ~1.8 TB (H100 NVL).
* **Data classification**: Stanage filestores are not encrypted at rest. Do not store or process restricted or sensitive data, prompts, or secrets on Stanage. The sole exception is an LLM provider API key for a hosted-model job: pass it via the submitting shell environment only (never write it to any file, script, Slurm config, shell history, or `notes.md`), and use a spending-limited key.

## Orchestrated sweeps (Snakemake)

For multi-model or multi-suite experiments with automatic dependency tracking, partial resume and cross-run comparison tables, use the Snakemake workflow in [`../README.md`](../README.md) (`hpc/workflow/Snakefile` + `hpc/profiles/stanage/`). It calls the same `.sbatch` scripts below with deterministic `OUT_DIR` paths.

## Step-by-step workflow

### 1. Stage containers and sources in an interactive worker allocation

```sh
git clone https://github.com/Joe-Heffer/agentic-seL4.git
cd agentic-seL4

# Apptainer is only available on worker nodes, not login nodes.
salloc --cpus-per-task=4 --mem=16G --time=01:00:00

# Minimal Isabelle2025-2 image
./hpc/stanage/00_setup.sh

# Optional: include AFP (THM-08), pinned l4v/seL4 sources (C7), and offline vLLM + weights
./hpc/stanage/00_setup.sh --with-afp --with-l4v --model <huggingface-repo-id>

# Release the interactive allocation when finished
exit

# Offline dry-run check (works anywhere; no Apptainer or network required)
./hpc/stanage/00_setup.sh --dry-run
```

### 2. Audit and build Isabelle/HOL heaps

```sh
sbatch hpc/stanage/build_heaps.sbatch

# Include AFP Bounded_Deducibility_Security (requires --with-afp in step 1)
BUILD_AFP=1 sbatch hpc/stanage/build_heaps.sbatch
```

### 3. Run parallel prover evaluation (CPU)

```sh
# Offline smoke test using --mock (no LLM endpoint needed)
PROVER_MOCK=1 sbatch hpc/stanage/prover_eval_cpu.sbatch

# Export the API key in the current shell without writing it to a file or shell history
read -rs -p "OPENAI_API_KEY: " OPENAI_API_KEY; printf '\n'; export OPENAI_API_KEY

# Live run against an OpenAI-compatible endpoint (if reachable from compute nodes;
# set LLM_INPUT_COST and LLM_OUTPUT_COST in USD per 1M tokens so the budget cap works)
LLM_BASE_URL=https://api.example.com/v1 \
LLM_MODEL=my-prover-model \
LLM_INPUT_COST=<input-usd-per-1M> \
LLM_OUTPUT_COST=<output-usd-per-1M> \
NUM_WORKERS=8 \
sbatch hpc/stanage/prover_eval_cpu.sbatch
```

### 4. Run fully offline prover evaluation with local vLLM (GPU)

```sh
# Requires: ./hpc/stanage/00_setup.sh --model <hf-repo-id> inside salloc
LLM_MODEL=<hf-repo-id> \
NUM_WORKERS=4 \
sbatch hpc/stanage/prover_eval_gpu.sbatch
```

### 5. Inspect results and efficiency

Each job writes its outputs under `/mnt/parscratch/users/$USER/agentic-sel4/results/<job-dir>/`:

* `summary.json`, `*.attempts.jsonl`, `runs.sqlite`
* `run_manifest.json`
* `worker-*.log` (and `vllm.log` for GPU jobs)

Render a Markdown ablation report and check Slurm resource efficiency:

```sh
python3 -m proofs.prover report /mnt/parscratch/users/$USER/agentic-sel4/results/<job-dir>/summary.json
seff <JOB_ID>
```

## Scaling guide and Stanage limits

Standard batch QoS limits per user: **50 running** and **1000 submitted** (pending + running) jobs, **96 hrs** max walltime (`interactive` CPU partition: max **8 hrs**, **16 cores**, **64256 MB**, **2 running** jobs; GPU: max **12 GPUs** concurrently per user across A100 + H100 + H100 NVL).

Always request a specific GPU type (`--gres=gpu:a100:1`, `h100:1`, or `h100nvl:1`) because A100/H100 nodes use AMD Zen 3 CPUs while H100 NVL nodes use Intel Ice Lake CPUs, and keep host RAM within per-GPU guidance to prevent GPU resource stranding.

| Workload | `sbatch` override | Official node specs / per-GPU guidance |
| --- | --- | --- |
| `Agentic_seL4` heap & small suites | Default (`--cpus-per-task=16 --mem=64G`) | Standard CPU (`sheffield`): 64 cores, 251 GB RAM, 96 hrs |
| Large `l4v` heap builds | `--cpus-per-task=64 --mem=250G` or `--mem=512G --time=08:00:00` | Large RAM: 1007 GB; Very Large RAM: 2014 GB (Poly/ML uses shared-memory threads, not MPI) |
| 1× A100 (80 GB) offline vLLM | Default in `prover_eval_gpu.sbatch` (`--gres=gpu:a100:1 --cpus-per-task=8 --mem=82G`) | AMD Zen 3; 82–120G RAM/GPU, 8–12 CPUs/GPU |
| 1× H100 (80 GB) offline vLLM | `--gres=gpu:h100:1 --cpus-per-task=12 --mem=82G` | AMD Zen 3; 82–240G RAM/GPU, 12–24 CPUs/GPU |
| 1× H100 NVL (94 GB) offline vLLM | `--gres=gpu:h100nvl:1 --cpus-per-task=12 --mem=96G` | Intel Ice Lake; 96–120G RAM/GPU, 12–24 CPUs/GPU |

## Official Stanage documentation

* [Stanage overview](https://docs.hpc.shef.ac.uk/en/latest/stanage/index.html)
* [Slurm job submission and control](https://docs.hpc.shef.ac.uk/en/latest/stanage/slurm.html)
* [Using GPUs on Stanage](https://docs.hpc.shef.ac.uk/en/latest/stanage/GPUComputingStanage.html)
* [Apptainer/Singularity on Stanage](https://docs.hpc.shef.ac.uk/en/latest/stanage/software/apps/apptainer.html)
* [Python on Stanage](https://docs.hpc.shef.ac.uk/en/latest/stanage/software/apps/python.html)
* [Filestores (home, `/mnt/parscratch`, `$TMPDIR`)](https://docs.hpc.shef.ac.uk/en/latest/hpc/filestore.html)
