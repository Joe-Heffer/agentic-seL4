#!/usr/bin/env bash
#
# One-time staging for Stanage HPC workflows.
# Pulls pinned Apptainer images and optional sources/model weights into
# /mnt/parscratch/users/$USER/agentic-sel4 so compute jobs run 100% offline.
#
# Run inside an interactive worker allocation (Apptainer is installed on worker
# nodes only, not on Stanage login nodes):
#   salloc --cpus-per-task=4 --mem=16G --time=01:00:00
#   ./hpc/stanage/00_setup.sh

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
# shellcheck source=hpc/stanage/env.sh
source "${SCRIPT_DIR}/env.sh"

usage() {
    cat <<EOF
Usage: hpc/stanage/00_setup.sh [options]

Stages pinned Apptainer containers and optional sources/models onto Stanage
Lustre fastdata (${STANAGE_FASTDATA}) so Slurm batch jobs can run offline.

Note: Apptainer is provided on Stanage worker nodes only (not login nodes).
Start an interactive allocation first:
  salloc --cpus-per-task=4 --mem=16G --time=01:00:00

Options:
  --with-afp         Download pinned AFP ${AFP_VERSION} sources (for THM-08)
  --with-l4v         Download pinned l4v (${L4V_COMMIT:0:12}) and seL4 (${SEL4_COMMIT:0:12}) sources
  --with-vllm        Pull pinned vLLM OpenAI-compatible image (${VLLM_IMAGE_URI})
  --model <repo-id>  Pre-download HuggingFace model weights into fastdata (implies --with-vllm)
  --dry-run          Validate directories/permissions and print actions without pulling
  -h, --help         Show this help message
EOF
}

WITH_AFP=0
WITH_L4V=0
WITH_VLLM=0
MODEL_ID=""
DRY_RUN=0

while [ "$#" -gt 0 ]; do
    case "$1" in
        --with-afp)
            WITH_AFP=1
            shift
            ;;
        --with-l4v)
            WITH_L4V=1
            shift
            ;;
        --with-vllm)
            WITH_VLLM=1
            shift
            ;;
        --model)
            if [ "$#" -lt 2 ] || [ -z "$2" ]; then
                stanage_die "--model requires a HuggingFace model repo ID"
            fi
            MODEL_ID="$2"
            WITH_VLLM=1
            shift 2
            ;;
        --dry-run)
            DRY_RUN=1
            shift
            ;;
        -h | --help)
            usage
            exit 0
            ;;
        *)
            stanage_die "unknown option: $1 (try 'hpc/stanage/00_setup.sh --help')"
            ;;
    esac
done

stanage_ensure_fastdata
stanage_ensure_python

export APPTAINER_CACHEDIR="${STANAGE_APPTAINER_CACHE}"
export APPTAINER_TMPDIR="${TMPDIR:-${STANAGE_FASTDATA}/tmp}"
mkdir -p "$APPTAINER_TMPDIR"
chmod 700 "$APPTAINER_TMPDIR"

run_or_echo() {
    if [ "$DRY_RUN" -eq 1 ]; then
        printf '[dry-run]'
        printf ' %q' "$@"
        printf '\n'
    else
        "$@"
    fi
}

if [ "$DRY_RUN" -eq 0 ]; then
    command -v apptainer >/dev/null 2>&1 \
        || stanage_die "apptainer not found on PATH (on Stanage, Apptainer is installed on worker nodes only; start an interactive session with: salloc --cpus-per-task=4 --mem=16G --time=01:00:00)"
    if [ "$WITH_AFP" -eq 1 ] || [ "$WITH_L4V" -eq 1 ]; then
        command -v curl >/dev/null 2>&1 || stanage_die "curl not found on PATH"
        command -v tar >/dev/null 2>&1 || stanage_die "tar not found on PATH"
    fi
fi

# 1. Isabelle2025-2 container image.
if [ -f "$ISABELLE_SIF" ]; then
    printf 'ok   Isabelle SIF already staged: %s\n' "$ISABELLE_SIF"
else
    printf 'step pulling Isabelle SIF: %s -> %s\n' "$ISABELLE_IMAGE_URI" "$ISABELLE_SIF"
    run_or_echo apptainer pull "$ISABELLE_SIF" "$ISABELLE_IMAGE_URI"
fi

# 2. Optional AFP sources (e.g. Bounded_Deducibility_Security for THM-08).
if [ "$WITH_AFP" -eq 1 ]; then
    AFP_DEST="${STANAGE_SOURCES_DIR}/afp-${AFP_VERSION}"
    AFP_URL="https://www.isa-afp.org/release/afp-${AFP_VERSION}.tar.gz"
    if [ -d "$AFP_DEST/thys" ]; then
        printf 'ok   AFP %s already staged: %s\n' "$AFP_VERSION" "$AFP_DEST"
    else
        printf 'step downloading AFP %s -> %s\n' "$AFP_VERSION" "$AFP_DEST"
        if [ "$DRY_RUN" -eq 1 ]; then
            printf '[dry-run] curl -fsSL %q | tar -xz -C %q --strip-components=1\n' "$AFP_URL" "$AFP_DEST"
        else
            mkdir -p "$AFP_DEST"
            curl -fsSL "$AFP_URL" | tar -xz -C "$AFP_DEST" --strip-components=1
        fi
    fi
fi

# 3. Optional pinned l4v & seL4 sources (downstream refinement / C7).
if [ "$WITH_L4V" -eq 1 ]; then
    L4V_DEST="${STANAGE_SOURCES_DIR}/l4v-${L4V_COMMIT}"
    SEL4_DEST="${STANAGE_SOURCES_DIR}/sel4-${SEL4_COMMIT}"
    L4V_URL="https://github.com/seL4/l4v/archive/${L4V_COMMIT}.tar.gz"
    SEL4_URL="https://github.com/seL4/seL4/archive/${SEL4_COMMIT}.tar.gz"

    if [ -d "$L4V_DEST" ]; then
        printf 'ok   l4v already staged: %s\n' "$L4V_DEST"
    else
        printf 'step downloading l4v %s -> %s\n' "$L4V_COMMIT" "$L4V_DEST"
        if [ "$DRY_RUN" -eq 1 ]; then
            printf '[dry-run] curl -fsSL %q | tar -xz -C %q --strip-components=1\n' "$L4V_URL" "$L4V_DEST"
        else
            mkdir -p "$L4V_DEST"
            curl -fsSL "$L4V_URL" | tar -xz -C "$L4V_DEST" --strip-components=1
        fi
    fi

    if [ -d "$SEL4_DEST" ]; then
        printf 'ok   seL4 already staged: %s\n' "$SEL4_DEST"
    else
        printf 'step downloading seL4 %s -> %s\n' "$SEL4_COMMIT" "$SEL4_DEST"
        if [ "$DRY_RUN" -eq 1 ]; then
            printf '[dry-run] curl -fsSL %q | tar -xz -C %q --strip-components=1\n' "$SEL4_URL" "$SEL4_DEST"
        else
            mkdir -p "$SEL4_DEST"
            curl -fsSL "$SEL4_URL" | tar -xz -C "$SEL4_DEST" --strip-components=1
        fi
    fi
fi

# 4. Optional vLLM container & offline HuggingFace model weights.
if [ "$WITH_VLLM" -eq 1 ]; then
    if [ -f "$VLLM_SIF" ]; then
        printf 'ok   vLLM SIF already staged: %s\n' "$VLLM_SIF"
    else
        printf 'step pulling vLLM SIF: %s -> %s\n' "$VLLM_IMAGE_URI" "$VLLM_SIF"
        run_or_echo apptainer pull "$VLLM_SIF" "$VLLM_IMAGE_URI"
    fi
fi

if [ -n "$MODEL_ID" ]; then
    printf 'step pre-downloading model %s into %s\n' "$MODEL_ID" "$STANAGE_MODELS_DIR"
    if [ "$DRY_RUN" -eq 1 ]; then
        printf '[dry-run] apptainer exec --containall --cleanenv --cwd /tmp --bind %q:/models --env HF_HOME=/models %q python3 -c "from huggingface_hub import snapshot_download; snapshot_download(%q)"\n' \
            "$STANAGE_MODELS_DIR" "$VLLM_SIF" "$MODEL_ID"
    else
        apptainer exec \
            --containall \
            --cleanenv \
            --cwd /tmp \
            --bind "${STANAGE_MODELS_DIR}:/models" \
            --bind "${APPTAINER_TMPDIR}:/tmp" \
            --env "HF_HOME=/models" \
            "$VLLM_SIF" \
            python3 -c 'import sys; from huggingface_hub import snapshot_download; snapshot_download(sys.argv[1])' "$MODEL_ID"
    fi
fi

# 5. Record staging manifest.
if [ "$DRY_RUN" -eq 1 ]; then
    printf '[dry-run] write %s/staging_manifest.json\n' "$STANAGE_FASTDATA"
else
    stanage_record_manifest "$REPO_ROOT" "$STANAGE_FASTDATA"
    mv -f "${STANAGE_FASTDATA}/run_manifest.json" "${STANAGE_FASTDATA}/staging_manifest.json"
    printf 'ok   wrote %s/staging_manifest.json\n' "$STANAGE_FASTDATA"
fi
