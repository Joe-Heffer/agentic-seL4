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
  refinement  Check the C refinement proofs in proofs/refinement. The first run also
              builds AutoCorres2; set ISABELLE_CACHE_DIR to keep it
  crosscheck  Compare the semantics with the reference model, on scenarios and planted errors
  planted [I/N]
              Plant each error in proofs/planted_errors.toml and check that a proof
              fails. With I/N, only the I-th of N parts of the errors.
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
    # -b keeps the heap image, so that the skeleton and cross-check sessions,
    # which build on this one, do not build it again.
    AFTER_BUILD="$LIST_DEPENDENCIES" \
        run_build "$ISABELLE_SESSION" -b -D "@ROOT@/proofs/theories" -o quick_and_dirty=false |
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

# AutoCorres2 writes generated files beside its sources, so the build uses a copy.
# shellcheck disable=SC2016 # expanded by the inner shell
REFINEMENT_RUN='set -eu
isabelle="$1" repo="$2" afp="$3"
copy="$(mktemp -d)"
trap "rm -rf \"$copy\"" EXIT
cp -r "$afp"/. "$copy"
chmod -R u+w "$copy"
"$isabelle" build -b -v -o quick_and_dirty=false -d "$copy" \
    -d "$repo/proofs/theories" -D "$repo/proofs/refinement"'

cmd_refinement() {
    if [ "$#" -ne 0 ]; then
        die "unexpected argument(s) for refinement: $*"
    fi
    "$ROOT/scripts/fetch-proof-sources.sh" refinement
    local version afp
    version="$(sed -n 's/^ARG AFP_VERSION=//p' "$ROOT/proofs/docker/Dockerfile")"
    afp="${PROOF_SOURCES_DIR:-$ROOT/workspace/proof-sources}/afp-$version/thys"

    if [ "${ISABELLE_NATIVE:-0}" = "1" ]; then
        command -v isabelle >/dev/null 2>&1 ||
            die "isabelle binary not found on PATH (unset ISABELLE_NATIVE to use Docker)"
        L4V_ARCH=ARM64 bash -c "$REFINEMENT_RUN" _ isabelle "$ROOT" "$afp"
    else
        command -v docker >/dev/null 2>&1 ||
            die "docker not found on PATH (install Docker or set ISABELLE_NATIVE=1)"
        local image=agentic-sel4-refinement
        docker build -q -t "$image" "$ROOT/proofs/refinement" >/dev/null
        local docker_args=(--rm --entrypoint /bin/bash -v "$ROOT:/work:ro" -v "$afp:/afp:ro")
        if [ -n "$ISABELLE_CACHE_DIR" ]; then
            mkdir -p "$ISABELLE_CACHE_DIR"
            docker_args+=(-v "$ISABELLE_CACHE_DIR:/home/isabelle/.isabelle")
        fi
        docker run "${docker_args[@]}" "$image" -c "$REFINEMENT_RUN" \
            _ /home/isabelle/Isabelle/bin/isabelle /work /afp
    fi
}

# Every session but the baseline is expected to fail, so the build's exit status
# is ignored and planted.py decides from the log. No cache is used: a cached
# session would not appear in the log. One thread per session makes Isabelle stop
# at the first broken proof, so the lemma that catches an error is always the same.
cmd_planted() {
    if [ "$#" -gt 1 ]; then
        die "unexpected argument(s) for planted: $*"
    fi
    local shard=()
    if [ "$#" -eq 1 ]; then
        shard=(--shard "$1")
    fi

    local dir
    dir="$(mktemp -d)"
    # shellcheck disable=SC2064 # expand now: dir is local
    trap "rm -rf '$dir'" EXIT
    python3 "$ROOT/proofs/planted.py" prepare "$dir/theories" ${shard[@]+"${shard[@]}"}
    chmod -R a+rX "$dir"

    printf 'isabelle: building the planted errors (all of them take about eight minutes on four cores)\n'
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

    if ! python3 "$ROOT/proofs/planted.py" judge "$dir/theories" "$dir/build.log" ${shard[@]+"${shard[@]}"}; then
        printf '\nLast lines of the build log:\n' >&2
        tail -n 40 "$dir/build.log" >&2
        return 1
    fi
}

# Runs in the container, or on the host with ISABELLE_NATIVE=1.
# Arguments: isabelle binary, theory directory, scratch directory, session.
# shellcheck disable=SC2016 # expanded by the inner shell
CROSSCHECK_RUN='set -eu
isabelle="$1" theories="$2" work="$3" session="$4"
trap '\''chmod -R a+rwX "$work/ml" "$work/results" 2>/dev/null || true'\'' EXIT
# The planted session first: it builds the image of its parent, which the other needs.
for s in "${session}_Planted" "$session"; do
    "$isabelle" export -d "$theories" -d "$work/planted" -x "*:code/*" -O "$work/ml" "$s"
done
run_one() {
    name="${1##*.}"; name="${name#Export_}"
    [ "$name" != Agentic_Export ] || name=faithful
    AGENTIC_MONITOR_ML="$1/code/agentic_monitor.ML" "$isabelle" env bash -c \
        "exec \"\$POLYML_HOME/\$ISABELLE_PLATFORM64/poly\" -q --use \"\$1\"" _ "$work/driver.sml" \
        > "$work/results/$name.jsonl" || { tail -n 20 "$work/results/$name.jsonl" >&2; return 1; }
}
export -f run_one
export isabelle work
printf "%s\0" "$work"/ml/*/ | xargs -0 -n 1 -P "$(nproc 2>/dev/null || echo 1)" bash -c "run_one \"\${1%/}\"" _'

cmd_crosscheck() {
    if [ "$#" -ne 0 ]; then
        die "unexpected argument(s) for crosscheck: $*"
    fi

    CROSSCHECK_TMP="$(mktemp -d)"
    trap 'rm -rf "$CROSSCHECK_TMP"' EXIT
    mkdir "$CROSSCHECK_TMP/ml" "$CROSSCHECK_TMP/results"
    python3 "$ROOT/proofs/crosscheck_scenarios.py" prepare "$CROSSCHECK_TMP" --session "$ISABELLE_SESSION"
    # The container runs as another user.
    chmod -R a+rwX "$CROSSCHECK_TMP"

    if [ "${ISABELLE_NATIVE:-0}" = "1" ]; then
        if ! command -v isabelle >/dev/null 2>&1; then
            die "isabelle binary not found on PATH (unset ISABELLE_NATIVE to use Docker)"
        fi
        bash -c "$CROSSCHECK_RUN" _ isabelle "$ROOT/proofs/theories" "$CROSSCHECK_TMP" "$ISABELLE_SESSION"
    else
        if ! command -v docker >/dev/null 2>&1; then
            die "docker not found on PATH (install Docker or set ISABELLE_NATIVE=1)"
        fi
        local docker_args=(--rm --init --entrypoint /bin/bash -v "$ROOT:/work:ro" -v "$CROSSCHECK_TMP:/out")
        if [ -n "$ISABELLE_CACHE_DIR" ]; then
            mkdir -p "$ISABELLE_CACHE_DIR"
            docker_args+=(-v "$ISABELLE_CACHE_DIR:/home/isabelle/.isabelle")
        fi
        docker run "${docker_args[@]}" "$ISABELLE_IMAGE" -c "$CROSSCHECK_RUN" \
            _ /home/isabelle/Isabelle/bin/isabelle /work/proofs/theories /out "$ISABELLE_SESSION"
    fi

    python3 "$ROOT/proofs/crosscheck_scenarios.py" compare "$CROSSCHECK_TMP"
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
        refinement)
            cmd_refinement "$@"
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
