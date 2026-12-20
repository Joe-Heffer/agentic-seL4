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
  build   Build and check the ${ISABELLE_SESSION} Isabelle/HOL session (quick_and_dirty=false)
  help    Show this help message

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
        help | -h | --help)
            usage
            ;;
        *)
            die "unknown command: $cmd (try 'scripts/isabelle.sh help')"
            ;;
    esac
}

main "$@"
