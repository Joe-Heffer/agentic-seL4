#!/usr/bin/env bash
#
# Build and check the Agentic_seL4 Isabelle/HOL session with quick_and_dirty=false.
# Uses makarius/isabelle:Isabelle2025-2 in Docker unless ISABELLE_NATIVE=1 is set.

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ISABELLE_IMAGE="${ISABELLE_IMAGE:-makarius/isabelle:Isabelle2025-2}"
ISABELLE_SESSION="${ISABELLE_SESSION:-Agentic_seL4}"
ISABELLE_CACHE_DIR="${ISABELLE_CACHE_DIR:-}"

die() {
    printf 'error: %s\n' "$*" >&2
    exit 1
}

usage() {
    cat <<EOF
Usage: scripts/isabelle.sh <command>

Commands:
  build       Build and check the ${ISABELLE_SESSION} Isabelle/HOL session (quick_and_dirty=false)
  crosscheck  Export SML monitor semantics and cross-check against evaluation/scenarios/
  help        Show this help message

Environment:
  ISABELLE_IMAGE      Docker image (default: ${ISABELLE_IMAGE})
  ISABELLE_NATIVE     Set to 1 to run a locally installed \`isabelle\` binary
  ISABELLE_CACHE_DIR  Optional host directory mounted at /home/isabelle/.isabelle for heap caching
  ISABELLE_SESSION    Isabelle session name (default: ${ISABELLE_SESSION})
EOF
}

cmd_build() {
    if [ "$#" -ne 0 ]; then
        die "unexpected argument(s) for build: $*"
    fi

    local start_s end_s elapsed_s
    start_s="$(date +%s)"

    if [ "${ISABELLE_NATIVE:-0}" = "1" ]; then
        if ! command -v isabelle >/dev/null 2>&1; then
            die "isabelle binary not found on PATH (unset ISABELLE_NATIVE to use Docker)"
        fi
        isabelle build -v -D "$ROOT/proofs/theories" -o quick_and_dirty=false "$ISABELLE_SESSION"
    else
        if ! command -v docker >/dev/null 2>&1; then
            die "docker not found on PATH (install Docker or set ISABELLE_NATIVE=1)"
        fi
        local docker_args=(--rm --entrypoint /bin/bash -v "$ROOT:/work:ro")
        if [ -n "$ISABELLE_CACHE_DIR" ]; then
            mkdir -p "$ISABELLE_CACHE_DIR"
            docker_args+=(-v "$ISABELLE_CACHE_DIR:/home/isabelle/.isabelle")
        fi
        docker run "${docker_args[@]}" "$ISABELLE_IMAGE" \
            -c '/home/isabelle/Isabelle/bin/isabelle build -v -D /work/proofs/theories -o quick_and_dirty=false "$1"' \
            _ "$ISABELLE_SESSION"
    fi

    end_s="$(date +%s)"
    elapsed_s=$((end_s - start_s))
    printf 'isabelle: %s built cleanly in %ss\n' "$ISABELLE_SESSION" "$elapsed_s"
}

CROSSCHECK_TMP=""

cleanup_crosscheck_tmp() {
    if [ -n "$CROSSCHECK_TMP" ]; then
        rm -rf "$CROSSCHECK_TMP"
        CROSSCHECK_TMP=""
    fi
}

cmd_crosscheck() {
    if [ "$#" -ne 0 ]; then
        die "unexpected argument(s) for crosscheck: $*"
    fi

    local export_entry="${ISABELLE_SESSION}.Agentic_Export:code/agentic_monitor.ML"
    local tmp
    tmp="$(mktemp -d)"
    CROSSCHECK_TMP="$tmp"
    trap cleanup_crosscheck_tmp EXIT
    chmod 0777 "$tmp"

    if [ "${ISABELLE_NATIVE:-0}" = "1" ]; then
        if ! command -v isabelle >/dev/null 2>&1; then
            die "isabelle binary not found on PATH (unset ISABELLE_NATIVE to use Docker)"
        fi
        isabelle export -d "$ROOT/proofs/theories" -x "$export_entry" -p 1 -O "$tmp" "$ISABELLE_SESSION"
        python3 "$ROOT/proofs/crosscheck_scenarios.py" \
            --generate-sml "$tmp/driver.sml" \
            --exported-ml "$tmp/code/agentic_monitor.ML"
        isabelle env bash -c 'exec "$POLYML_HOME/$ISABELLE_PLATFORM64/poly" -q --use "$1"' \
            _ "$tmp/driver.sml" > "$tmp/results.jsonl"
    else
        if ! command -v docker >/dev/null 2>&1; then
            die "docker not found on PATH (install Docker or set ISABELLE_NATIVE=1)"
        fi
        local docker_args=(--rm --entrypoint /bin/bash -v "$ROOT:/work:ro" -v "$tmp:/out")
        if [ -n "$ISABELLE_CACHE_DIR" ]; then
            mkdir -p "$ISABELLE_CACHE_DIR"
            docker_args+=(-v "$ISABELLE_CACHE_DIR:/home/isabelle/.isabelle")
        fi
        docker run "${docker_args[@]}" "$ISABELLE_IMAGE" \
            -c '/home/isabelle/Isabelle/bin/isabelle export -d /work/proofs/theories -x "$1" -p 1 -O /out "$2"' \
            _ "$export_entry" "$ISABELLE_SESSION"
        python3 "$ROOT/proofs/crosscheck_scenarios.py" \
            --generate-sml "$tmp/driver.sml" \
            --exported-ml "/out/code/agentic_monitor.ML"
        docker run "${docker_args[@]}" "$ISABELLE_IMAGE" \
            -c '/home/isabelle/Isabelle/bin/isabelle env bash -c '\''exec "$POLYML_HOME/$ISABELLE_PLATFORM64/poly" -q --use /out/driver.sml'\''' \
            > "$tmp/results.jsonl"
    fi

    python3 "$ROOT/proofs/crosscheck_scenarios.py" --compare "$tmp/results.jsonl"
}

main() {
    if [ "$#" -eq 0 ]; then
        usage
        exit 0
    fi

    local cmd="$1"
    shift

    case "$cmd" in
        build)
            cmd_build "$@"
            ;;
        crosscheck)
            cmd_crosscheck "$@"
            ;;
        help | -h | --help)
            usage
            ;;
        *)
            die "unknown command: $cmd (try 'scripts/isabelle.sh help')"
            ;;
    esac
}

main "$@"
