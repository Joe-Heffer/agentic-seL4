#!/bin/bash
#SBATCH --job-name=agentic-prover-cpu
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=04:00:00
#SBATCH --output=slurm-%x-%j.out
#
# Launch a pool of isolated Apptainer `isabelle server` workers on a Stanage CPU
# node and run `python3 -m proofs.prover eval` against a frozen benchmark suite.
#
# Offline smoke test (no LLM API required):
#   PROVER_MOCK=1 sbatch hpc/stanage/prover_eval_cpu.sbatch
# Live evaluation against an OpenAI-compatible endpoint (export OPENAI_API_KEY
# in the submitting shell via `read -rs` rather than on the command line, and
# set LLM_INPUT_COST and LLM_OUTPUT_COST in USD per 1M tokens so the cap works):
#   LLM_BASE_URL=https://... LLM_MODEL=... LLM_INPUT_COST=... LLM_OUTPUT_COST=... sbatch hpc/stanage/prover_eval_cpu.sbatch
# Note: verify outbound network access from compute nodes if calling external APIs;
# for 100% offline proving with local open-weights models use prover_eval_gpu.sbatch.

set -euo pipefail
export SLURM_EXPORT_ENV=ALL

REPO_ROOT="${REPO_ROOT:-${SLURM_SUBMIT_DIR:-$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)}}"
# shellcheck source=hpc/stanage/env.sh
source "${REPO_ROOT}/hpc/stanage/env.sh"

PROVER_MOCK="${PROVER_MOCK:-0}"
JOB_ID="${SLURM_JOB_ID:-local-$(date +%Y%m%dT%H%M%S)}"
OUT_DIR_EXPLICIT="${OUT_DIR:+1}"
OUT_DIR="${OUT_DIR:-${STANAGE_RESULTS_DIR}/prover-cpu-${JOB_ID}}"

if [ "$PROVER_MOCK" != "1" ] || [ -z "$OUT_DIR_EXPLICIT" ]; then
    stanage_ensure_fastdata
fi
stanage_ensure_python

SUITE="${SUITE:-benchmarks/proving/dev_suite.toml}"
NUM_WORKERS="${NUM_WORKERS:-4}"
BASE_PORT="${BASE_PORT:-19100}"
ISABELLE_SESSION="${ISABELLE_SESSION:-Agentic_seL4}"
WORKER_WAIT_S="${WORKER_WAIT_S:-180}"
LLM_BASE_URL="${LLM_BASE_URL:-https://api.openai.com/v1}"
LLM_MODEL="${LLM_MODEL:-}"
LLM_API_KEY_ENV="${LLM_API_KEY_ENV:-OPENAI_API_KEY}"
LLM_INPUT_COST="${LLM_INPUT_COST:-0.0}"
LLM_OUTPUT_COST="${LLM_OUTPUT_COST:-0.0}"

mkdir -p "$OUT_DIR"

WORKER_PIDS=()
JOB_TMP=""
cleanup() {
    local pid
    for pid in "${WORKER_PIDS[@]:-}"; do
        if [ -n "$pid" ] && kill -0 "$pid" 2>/dev/null; then
            kill "$pid" 2>/dev/null || true
            wait "$pid" 2>/dev/null || true
        fi
    done
    if [ -n "$JOB_TMP" ] && [ -d "$JOB_TMP" ]; then
        rm -rf "$JOB_TMP"
    fi
}
trap cleanup EXIT

if [ "$PROVER_MOCK" = "1" ]; then
    printf 'step running prover ablation in --mock mode on %s\n' "$SUITE"
    (
        cd "$REPO_ROOT"
        python3 -m proofs.prover eval \
            --suite "$SUITE" \
            --mock \
            --output "$OUT_DIR"
    )
    stanage_record_manifest "$REPO_ROOT" "$OUT_DIR"
    printf 'ok   mock results written to %s\n' "$OUT_DIR"
    exit 0
fi

[ -n "$LLM_MODEL" ] || stanage_die "LLM_MODEL must be set (or pass PROVER_MOCK=1 for an offline dry run)"
command -v apptainer >/dev/null 2>&1 || stanage_die "apptainer not found on PATH"
[ -f "$ISABELLE_SIF" ] || stanage_die "Isabelle SIF not found at $ISABELLE_SIF (run hpc/stanage/00_setup.sh first)"

BASE_TMP="${TMPDIR:-${STANAGE_FASTDATA}/tmp}"
mkdir -p "$BASE_TMP"
chmod 700 "$BASE_TMP"
JOB_TMP="$(mktemp -d "${BASE_TMP}/agentic-prover-cpu-${JOB_ID}-XXXXXX")"

INFO_DIR="${JOB_TMP}/info"
SCRATCH_DIR="${JOB_TMP}/scratch"
mkdir -p "$INFO_DIR" "$SCRATCH_DIR"
chmod 755 "$SCRATCH_DIR"

SERVER_PASSWORD="$(python3 -c 'import secrets; print(secrets.token_hex(24))')"

# Start NUM_WORKERS isolated Isabelle servers; each gets its own writable
# ~/.isabelle in node-local $TMPDIR while sharing pre-built heaps read-only.
for ((i = 0; i < NUM_WORKERS; i++)); do
    worker_dir="${JOB_TMP}/worker-${i}"
    mkdir -p "${worker_dir}/isabelle_home/heaps" "${worker_dir}/tmp"
    listen_port="$((BASE_PORT + 2 * i))"
    internal_port="$((BASE_PORT + 2 * i + 1))"

    apptainer exec \
        --containall \
        --cleanenv \
        --cwd /tmp \
        --bind "${REPO_ROOT}:/work:ro" \
        --bind "${REPO_ROOT}/proofs/docker/entrypoint.sh:/usr/local/bin/entrypoint.sh:ro" \
        --bind "${worker_dir}/isabelle_home:/home/isabelle/.isabelle" \
        --bind "${STANAGE_HEAPS_DIR}:/home/isabelle/.isabelle/heaps:ro" \
        --bind "${SCRATCH_DIR}:/scratch:ro" \
        --bind "${INFO_DIR}:/info" \
        --bind "${worker_dir}/tmp:/tmp" \
        --env "HOME=/home/isabelle" \
        --env "ISABELLE_HOME_USER=/home/isabelle/.isabelle" \
        --env "ISABELLE_SERVER_NAME=worker-${i}" \
        --env "ISABELLE_LISTEN_HOST=127.0.0.1" \
        --env "ISABELLE_SERVER_PORT=${listen_port}" \
        --env "ISABELLE_INTERNAL_PORT=${internal_port}" \
        --env "ISABELLE_SERVER_PASSWORD=${SERVER_PASSWORD}" \
        --env "ISABELLE_INFO_FILE=/info/worker-${i}.json" \
        "$ISABELLE_SIF" \
        /usr/local/bin/entrypoint.sh > "${OUT_DIR}/worker-${i}.log" 2>&1 &
    WORKER_PIDS+=("$!")
done

# Wait for every worker to publish its JSON info file.
printf 'step waiting for %s Isabelle server worker(s)\n' "$NUM_WORKERS"
deadline="$(( $(date +%s) + WORKER_WAIT_S ))"
while true; do
    ready=0
    for ((i = 0; i < NUM_WORKERS; i++)); do
        if [ -s "${INFO_DIR}/worker-${i}.json" ]; then
            ready="$((ready + 1))"
        fi
    done
    if [ "$ready" -eq "$NUM_WORKERS" ]; then
        break
    fi
    if [ "$(date +%s)" -ge "$deadline" ]; then
        stanage_die "timed out waiting for Isabelle workers (${ready}/${NUM_WORKERS} ready); inspect ${OUT_DIR}/worker-*.log"
    fi
    sleep 1
done
printf 'ok   all %s Isabelle worker(s) ready\n' "$NUM_WORKERS"

(
    cd "$REPO_ROOT"
    python3 -m proofs.prover eval \
        --suite "$SUITE" \
        --isabelle-info-dir "$INFO_DIR" \
        --isabelle-session "$ISABELLE_SESSION" \
        --isabelle-session-dir /work/proofs/theories \
        --scratch-dir "$SCRATCH_DIR" \
        --container-scratch-dir /scratch \
        --llm-base-url "$LLM_BASE_URL" \
        --llm-model "$LLM_MODEL" \
        --llm-api-key-env "$LLM_API_KEY_ENV" \
        --llm-input-cost "$LLM_INPUT_COST" \
        --llm-output-cost "$LLM_OUTPUT_COST" \
        --output "$OUT_DIR"
)

stanage_record_manifest "$REPO_ROOT" "$OUT_DIR"
printf 'ok   results and run_manifest.json written to %s\n' "$OUT_DIR"
