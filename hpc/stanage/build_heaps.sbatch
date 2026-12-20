#!/bin/bash
#SBATCH --job-name=agentic-heaps
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=02:00:00
#SBATCH --output=slurm-%x-%j.out
#
# Build and verify Isabelle/HOL heaps on a Stanage CPU node (quick_and_dirty=false).
# For heavy l4v builds, override resources at submit time, e.g.:
#   sbatch --cpus-per-task=64 --mem=250G hpc/stanage/build_heaps.sbatch
#   sbatch --cpus-per-task=64 --mem=512G --time=08:00:00 hpc/stanage/build_heaps.sbatch
# To also pre-build AFP Bounded_Deducibility_Security (requires 00_setup.sh --with-afp):
#   BUILD_AFP=1 sbatch hpc/stanage/build_heaps.sbatch

# To run an offline audit-only smoke test without Apptainer or /mnt/parscratch:
#   BUILD_MOCK=1 OUT_DIR=workspace/heaps sbatch hpc/stanage/build_heaps.sbatch

set -euo pipefail
export SLURM_EXPORT_ENV=ALL

REPO_ROOT="${REPO_ROOT:-${SLURM_SUBMIT_DIR:-$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)}}"
# shellcheck source=hpc/stanage/env.sh
source "${REPO_ROOT}/hpc/stanage/env.sh"

BUILD_MOCK="${BUILD_MOCK:-0}"
JOB_ID="${SLURM_JOB_ID:-local-$(date +%Y%m%dT%H%M%S)}"
OUT_DIR_EXPLICIT="${OUT_DIR:+1}"
OUT_DIR="${OUT_DIR:-${STANAGE_RESULTS_DIR}/heaps-${JOB_ID}}"

if [ "$BUILD_MOCK" != "1" ] || [ -z "$OUT_DIR_EXPLICIT" ]; then
    stanage_ensure_fastdata
fi
stanage_ensure_python

mkdir -p "$OUT_DIR"

if [ "$BUILD_MOCK" = "1" ]; then
    printf 'step running static proof audit (mock heap build)\n'
    python3 "${REPO_ROOT}/proofs/audit.py"
    THREADS="${SLURM_CPUS_PER_TASK:-4}"
    printf '{\n  "job_id": "%s",\n  "elapsed_s": 0,\n  "threads": %s,\n  "build_afp": %s,\n  "mock": true\n}\n' \
        "$JOB_ID" "$THREADS" "${BUILD_AFP:-0}" > "${OUT_DIR}/build_summary.json"
    STANAGE_SKIP_SIF_HASH=1 stanage_record_manifest "$REPO_ROOT" "$OUT_DIR"
    printf 'ok   mock heap summary and run_manifest.json written to %s\n' "$OUT_DIR"
    exit 0
fi

command -v apptainer >/dev/null 2>&1 || stanage_die "apptainer not found on PATH"
[ -f "$ISABELLE_SIF" ] || stanage_die "Isabelle SIF not found at $ISABELLE_SIF (run hpc/stanage/00_setup.sh first)"

BASE_TMP="${TMPDIR:-${STANAGE_FASTDATA}/tmp}"
mkdir -p "$BASE_TMP"
chmod 700 "$BASE_TMP"
JOB_TMP="$(mktemp -d "${BASE_TMP}/agentic-heaps-${JOB_ID}-XXXXXX")"
cleanup() {
    rm -rf "$JOB_TMP"
}
trap cleanup EXIT

mkdir -p "${JOB_TMP}/isabelle_home/heaps" "${JOB_TMP}/tmp"

# 1. Static proof audit before launching Isabelle.
printf 'step running static proof audit\n'
python3 "${REPO_ROOT}/proofs/audit.py"

THREADS="${SLURM_CPUS_PER_TASK:-4}"
BUILD_START="$(date +%s)"

# 2. Build Agentic_seL4 heap into fastdata with quick_and_dirty=false.
# Bind a writable per-job ~/.isabelle in node-local $TMPDIR and persist only heaps/.
printf 'step building Agentic_seL4 with %s thread(s)\n' "$THREADS"
apptainer exec \
    --containall \
    --cleanenv \
    --cwd /tmp \
    --bind "${REPO_ROOT}:/work:ro" \
    --bind "${JOB_TMP}/isabelle_home:/home/isabelle/.isabelle" \
    --bind "${STANAGE_HEAPS_DIR}:/home/isabelle/.isabelle/heaps" \
    --bind "${JOB_TMP}/tmp:/tmp" \
    --env "HOME=/home/isabelle" \
    --env "ISABELLE_HOME_USER=/home/isabelle/.isabelle" \
    "$ISABELLE_SIF" \
    /home/isabelle/Isabelle/bin/isabelle build -b -v \
    -D /work/proofs/theories \
    -o quick_and_dirty=false \
    -o "threads=${THREADS}" \
    Agentic_seL4

# 3. Optional: pre-build AFP Bounded_Deducibility_Security (THM-08).
if [ "${BUILD_AFP:-0}" = "1" ]; then
    AFP_THYS="${STANAGE_SOURCES_DIR}/afp-${AFP_VERSION}/thys"
    [ -d "$AFP_THYS" ] || stanage_die "AFP sources missing at $AFP_THYS (run 00_setup.sh --with-afp)"
    printf 'step building AFP Bounded_Deducibility_Security\n'
    apptainer exec \
        --containall \
        --cleanenv \
        --cwd /tmp \
        --bind "${AFP_THYS}:/opt/agentic-sel4/afp/thys:ro" \
        --bind "${JOB_TMP}/isabelle_home:/home/isabelle/.isabelle" \
        --bind "${STANAGE_HEAPS_DIR}:/home/isabelle/.isabelle/heaps" \
        --bind "${JOB_TMP}/tmp:/tmp" \
        --env "HOME=/home/isabelle" \
        --env "ISABELLE_HOME_USER=/home/isabelle/.isabelle" \
        "$ISABELLE_SIF" \
        /home/isabelle/Isabelle/bin/isabelle build -b -v \
        -d /opt/agentic-sel4/afp/thys \
        -o quick_and_dirty=false \
        -o "threads=${THREADS}" \
        Bounded_Deducibility_Security
fi

BUILD_END="$(date +%s)"
ELAPSED="$((BUILD_END - BUILD_START))"
printf 'ok   heap build completed in %ss\n' "$ELAPSED"
printf '{\n  "job_id": "%s",\n  "elapsed_s": %s,\n  "threads": %s,\n  "build_afp": %s\n}\n' \
    "$JOB_ID" "$ELAPSED" "$THREADS" "${BUILD_AFP:-0}" > "${OUT_DIR}/build_summary.json"

stanage_record_manifest "$REPO_ROOT" "$OUT_DIR"
printf 'ok   wrote %s/run_manifest.json\n' "$OUT_DIR"
