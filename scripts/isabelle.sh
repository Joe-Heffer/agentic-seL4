#!/usr/bin/env bash
#
# Build and check the Agentic_seL4 Isabelle/HOL session with quick_and_dirty=false.
# The skeleton command checks proofs/theories/skeleton, where sorry is allowed.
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
  skeleton    Check the proof skeleton (${ISABELLE_SESSION}_Skeleton), where sorry is allowed
  crosscheck  Run the scenarios on the exported semantics and compare with the reference model
  planted     Plant each error in proofs/planted_errors.toml and check that a proof fails
  help        Show this help message

Environment:
  ISABELLE_IMAGE      Docker image (default: ${ISABELLE_IMAGE})
  ISABELLE_NATIVE     Set to 1 to run a locally installed \`isabelle\` binary
  ISABELLE_CACHE_DIR  Optional host directory mounted at /home/isabelle/.isabelle for heap caching
  ISABELLE_SESSION    Isabelle session name (default: ${ISABELLE_SESSION})
EOF
}

# Prints the dependencies that Agentic_Checks.thy exports for each theorem, for
# proofs/statements.py to compare. Runs wherever the session was built.
# Arguments: isabelle binary, theories directory, session.
# shellcheck disable=SC2016 # expanded by the inner shell
LIST_DEPENDENCIES='
set -euo pipefail
out="$(mktemp -d)"
trap "rm -rf \"$out\"" EXIT
"$1" export -n -d "$2" -o quick_and_dirty=false -O "$out" -x "*:statements/*" "$3" >/dev/null
find "$out" -type f -path "*/statements/*" | sort | while read -r file; do
    sed "s|^|statement-check: $(basename "$file") |" "$file"
done'

# Usage: run_build SESSION [isabelle build option ...]
# Options may refer to the repository as @ROOT@.
run_build() {
    local session="$1"
    shift

    local start_s end_s elapsed_s
    start_s="$(date +%s)"

    if [ "${ISABELLE_NATIVE:-0}" = "1" ]; then
        if ! command -v isabelle >/dev/null 2>&1; then
            die "isabelle binary not found on PATH (unset ISABELLE_NATIVE to use Docker)"
        fi
        isabelle build -v "${@//@ROOT@/$ROOT}" "$session"
        if [ -n "${AFTER_BUILD:-}" ]; then
            bash -c "$AFTER_BUILD" _ isabelle "$ROOT/proofs/theories" "$session"
        fi
    else
        if ! command -v docker >/dev/null 2>&1; then
            die "docker not found on PATH (install Docker or set ISABELLE_NATIVE=1)"
        fi
        local docker_args=(--rm --entrypoint /bin/bash -v "$ROOT:/work:ro")
        if [ -n "$ISABELLE_CACHE_DIR" ]; then
            mkdir -p "$ISABELLE_CACHE_DIR"
            docker_args+=(-v "$ISABELLE_CACHE_DIR:/home/isabelle/.isabelle")
        fi
        # The build is not kept without a cache, so AFTER_BUILD runs in the same container.
        # shellcheck disable=SC2016 # expanded by the shell in the container
        docker run -e AFTER_BUILD="${AFTER_BUILD:-}" -e SESSION="$session" \
            "${docker_args[@]}" "$ISABELLE_IMAGE" \
            -c 'isabelle=/home/isabelle/Isabelle/bin/isabelle
                "$isabelle" build -v "$@" || exit
                if [ -n "$AFTER_BUILD" ]; then
                    exec /bin/bash -c "$AFTER_BUILD" _ "$isabelle" /work/proofs/theories "$SESSION"
                fi' \
            _ "${@//@ROOT@//work}" "$session"
    fi

    end_s="$(date +%s)"
    elapsed_s=$((end_s - start_s))
    printf 'isabelle: %s built cleanly in %ss\n' "$session" "$elapsed_s"
}

cmd_build() {
    if [ "$#" -ne 0 ]; then
        die "unexpected argument(s) for build: $*"
    fi
    local log
    log="$(mktemp)"
    # shellcheck disable=SC2064 # expand now: log is local
    trap "rm -f '$log'" EXIT
    AFTER_BUILD="$LIST_DEPENDENCIES" \
        run_build "$ISABELLE_SESSION" -D "@ROOT@/proofs/theories" -o quick_and_dirty=false |
        tee "$log" | grep -v '^statement-check: '
    python3 "$ROOT/proofs/statements.py" --confirm "$log"
}

cmd_skeleton() {
    if [ "$#" -ne 0 ]; then
        die "unexpected argument(s) for skeleton: $*"
    fi
    run_build "${ISABELLE_SESSION}_Skeleton" -d "@ROOT@/proofs/theories" \
        -D "@ROOT@/proofs/theories/skeleton"
    printf 'skeleton: %s sorry placeholder(s) remain, so nothing in it counts as proved\n' \
        "$(python3 "$ROOT/proofs/audit.py" --json | python3 -c 'import json, sys; print(len(json.load(sys.stdin)["sorries"]))')"
}

# Every session but the baseline is expected to fail, so the build's exit status
# is ignored and planted.py decides from the log. No cache is used: a cached
# session would not appear in the log. One thread per session makes Isabelle stop
# at the first broken proof, so the lemma that catches an error is always the same.
cmd_planted() {
    if [ "$#" -ne 0 ]; then
        die "unexpected argument(s) for planted: $*"
    fi

    local dir
    dir="$(mktemp -d)"
    # shellcheck disable=SC2064 # expand now: dir is local
    trap "rm -rf '$dir'" EXIT
    python3 "$ROOT/proofs/planted.py" prepare "$dir/theories"
    chmod -R a+rX "$dir"

    printf 'isabelle: building the planted errors (about three minutes on four cores)\n'
    if [ "${ISABELLE_NATIVE:-0}" = "1" ]; then
        command -v isabelle >/dev/null 2>&1 ||
            die "isabelle binary not found on PATH (unset ISABELLE_NATIVE to use Docker)"
        isabelle build -f -j 4 -o threads=1 -o quick_and_dirty=false -D "$dir/theories" \
            >"$dir/build.log" 2>&1 || true
    else
        command -v docker >/dev/null 2>&1 ||
            die "docker not found on PATH (install Docker or set ISABELLE_NATIVE=1)"
        docker run --rm --entrypoint /home/isabelle/Isabelle/bin/isabelle \
            -v "$dir/theories:/planted:ro" "$ISABELLE_IMAGE" \
            build -j 4 -o threads=1 -o quick_and_dirty=false -D /planted \
            >"$dir/build.log" 2>&1 || true
    fi

    if ! python3 "$ROOT/proofs/planted.py" judge "$dir/theories" "$dir/build.log"; then
        printf '\nLast lines of the build log:\n' >&2
        tail -n 40 "$dir/build.log" >&2
        return 1
    fi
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
        skeleton)
            cmd_skeleton "$@"
            ;;
        planted)
            cmd_planted "$@"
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
