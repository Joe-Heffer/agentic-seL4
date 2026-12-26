#!/usr/bin/env bash
#
# Entry point for building and running the seL4 tutorials and the sandbox image.
#
# On a host machine every command is re-run inside the official seL4 build
# container (trustworthysystems/camkes). Inside that container, in CI or in a
# dev container, set SEL4_NATIVE=1 and the commands run directly.
#
# Usage: scripts/sel4.sh <command> [arguments]   (see `usage` below)

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

: "${SEL4_IMAGE:=trustworthysystems/camkes:latest}"
: "${SEL4_PLAT:=pc99}"
SEL4_WORKSPACE="$REPO_ROOT/workspace"
MANIFEST_URL="https://github.com/seL4/sel4-tutorials-manifest.git"
MANIFEST_FILE="$REPO_ROOT/sel4/tutorials-manifest.xml"
MANIFEST_NAME="agentic-seL4.xml"
OVERLAY_ROOT="$REPO_ROOT/tutorials"

usage() {
    cat <<EOF
Usage: scripts/sel4.sh <command> [arguments]

Commands:
  shell                     Open a shell in the seL4 build container
  fetch                     Download the pinned seL4 sources into workspace/
  init <tut> [--solution]   Generate a fresh copy of a tutorial in workspace/
  build <tut>               Copy your sources from tutorials/<tut>/ and build
  simulate <tut>            Build, then boot the image in QEMU (quit: Ctrl-a x)
  check <tut> [--start | --fresh | --solution]
                            Build, boot in QEMU and match the expected output.
                            Fails on seL4 faults, failed assertions and fatal
                            log messages, even after the expected output.
                            --start: check the unmodified starting state
                            --fresh: regenerate the tutorial first; skipped
                            if tutorials/<tut>/ holds no sources (used by CI)
                            --solution: check the official solution
  test-solution <tut>       Run the upstream test of the official solution
  sandbox-build             Build the sandbox image from sandbox/
  sandbox-simulate          Build it, then boot it in QEMU (quit: Ctrl-a x)
  sandbox-check             Build it, boot it in QEMU and match the output in
                            sandbox/system/check_texts.py
  sandbox-scenarios [args]  Build the scenario image and run evaluation/scenarios/
                            on it in QEMU. Compares the results with
                            evaluation/results/sel4-qemu.json, unless given
                            arguments for run_scenarios.py
  sandbox-probes [args]     Build the scenario image and report what it exposes to
                            an agent. See evaluation/boundary_probes.py
  sandbox-agent [args]      Build the agent image and let a language model carry out
                            a task on it in QEMU. By default the model is a
                            fixed script. See evaluation/run_agent.py
  clean [<tut>]             Remove generated tutorial and build directories

Environment:
  SEL4_PLAT    Target platform: pc99 (default), zynq7000 (tutorials only) or
               bcm2711 (Raspberry Pi 4 in QEMU, sandbox only)
  SEL4_IMAGE   Build container image (default: $SEL4_IMAGE)
  SEL4_NATIVE  Set to 1 to run directly instead of inside Docker
  SEL4_CA_BUNDLE
               CA bundle (PEM, absolute path) for the container to trust, for
               networks whose proxy re-signs TLS. HTTPS_PROXY is passed on too.
EOF
}

log() { printf '==> %s\n' "$*" >&2; }
die() { printf 'error: %s\n' "$*" >&2; exit 1; }

# ---------------------------------------------------------------------------
# Container handling
# ---------------------------------------------------------------------------

run_in_docker() {
    command -v docker >/dev/null || die "docker not found; install Docker or set SEL4_NATIVE=1"
    local tty=()
    if [ -t 0 ] && [ -t 1 ]; then tty=(-it); fi
    local net=()
    if [ -n "${SEL4_CA_BUNDLE:-}" ]; then
        [ -r "$SEL4_CA_BUNDLE" ] || die "SEL4_CA_BUNDLE is not readable: $SEL4_CA_BUNDLE"
        # Python (repo), git and curl each read a different variable.
        net=(-v "$SEL4_CA_BUNDLE:/etc/agentic-ca.crt:ro"
            -e SSL_CERT_FILE=/etc/agentic-ca.crt
            -e GIT_SSL_CAINFO=/etc/agentic-ca.crt
            -e CURL_CA_BUNDLE=/etc/agentic-ca.crt)
        # Such a proxy often listens on the host's loopback address, which a
        # bridged container cannot reach.
        if [ -n "${HTTPS_PROXY:-}" ]; then
            net+=(--network host -e HTTPS_PROXY)
        fi
    fi
    # For sandbox-agent with a real model. The key stays outside the seL4 image.
    local key=()
    if [ -n "${OPENROUTER_API_KEY:-}" ]; then key=(-e OPENROUTER_API_KEY); fi
    # The images are amd64 only. On Apple Silicon this runs under emulation.
    exec docker run --rm ${tty[@]+"${tty[@]}"} \
        --platform linux/amd64 \
        --hostname sel4 \
        -v "$REPO_ROOT:/host" -w /host \
        -e SEL4_NATIVE=1 -e SEL4_PLAT \
        -e HOST_UID="$(id -u)" -e HOST_GID="$(id -g)" \
        ${net[@]+"${net[@]}"} ${key[@]+"${key[@]}"} \
        "$SEL4_IMAGE" bash /host/scripts/sel4.sh "$@"
}

# The image's install scripts put PATH (for `repo`) and STACK_ROOT (for the
# capDL tool) in /root/.bashrc. Load only those two exports, without sourcing
# the whole file, which may expect an interactive shell.
load_image_env() {
    local rc line
    for rc in /root/.bashrc /etc/bash.bashrc; do
        [ -r "$rc" ] || continue
        while IFS= read -r line; do
            case "$line" in
                'export PATH='* | 'export STACK_ROOT='*) eval "$line" ;;
            esac
        done < "$rc"
    done
    # repo refuses to run without a git identity.
    git config --global user.name >/dev/null 2>&1 || git config --global user.name "agentic-seL4"
    git config --global user.email >/dev/null 2>&1 || git config --global user.email "agentic-sel4@localhost"
    git config --global color.ui >/dev/null 2>&1 || git config --global color.ui false
}

# Inside Docker we run as root, so generated files would be owned by root on
# the host. Hand them back to the invoking user when the command ends.
restore_ownership() {
    if [ -n "${HOST_UID:-}" ] && [ "$HOST_UID" != 0 ]; then
        chown -R "$HOST_UID:${HOST_GID:-$HOST_UID}" "$SEL4_WORKSPACE" "$OVERLAY_ROOT" 2>/dev/null || true
    fi
}

# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

require_fetched() {
    [ -x "$SEL4_WORKSPACE/init" ] || die "seL4 sources missing; run 'scripts/sel4.sh fetch' first"
}

require_tut() {
    [ -n "${1:-}" ] || die "missing tutorial name (e.g. capabilities, ipc)"
    case "$1" in
        */* | .* | *[!A-Za-z0-9_-]*) die "invalid tutorial name: $1" ;;
    esac
}

# Reject anything left over after a command's own arguments.
no_more_args() {
    [ $# -eq 0 ] || die "unexpected argument: $1"
}

tut_dir() { echo "$SEL4_WORKSPACE/$1"; }
build_dir() { echo "$SEL4_WORKSPACE/$1_build"; }
overlay_dir() { echo "$OVERLAY_ROOT/$1"; }

# Files we treat as "your work": C sources and headers, ignoring hidden
# directories. Paths are printed relative to the directory given.
list_sources() {
    (cd "$1" && find . -path '*/.*' -prune -o -type f \( -name '*.c' -o -name '*.h' \) -print | sed 's|^\./||' | sort)
}

has_overlay() {
    local dir
    dir="$(overlay_dir "$1")"
    [ -d "$dir" ] && [ -n "$(list_sources "$dir")" ]
}

# Copy your sources from tutorials/<tut>/ over the generated tutorial.
# Unchanged files are left alone so ninja does not rebuild them.
sync_overlay() {
    local tut="$1" src dst f
    src="$(overlay_dir "$tut")"
    dst="$(tut_dir "$tut")"
    has_overlay "$tut" || return 0
    while IFS= read -r f; do
        mkdir -p "$dst/$(dirname "$f")"
        if ! cmp -s "$src/$f" "$dst/$f"; then
            log "using tutorials/$tut/$f"
            cp "$src/$f" "$dst/$f"
        fi
    done < <(list_sources "$src")
}

# Copy the generated starting sources into tutorials/<tut>/ so they can be
# edited and committed. Never overwrites existing work.
seed_overlay() {
    local tut="$1" src dst f
    src="$(tut_dir "$tut")"
    dst="$(overlay_dir "$tut")"
    has_overlay "$tut" && return 0
    while IFS= read -r f; do
        mkdir -p "$dst/$(dirname "$f")"
        cp "$src/$f" "$dst/$f"
        log "created tutorials/$tut/$f (edit this file)"
    done < <(list_sources "$src")
}

ensure_init() {
    [ -d "$(build_dir "$1")" ] || cmd_init "$1"
}

# ---------------------------------------------------------------------------
# Commands
# ---------------------------------------------------------------------------

cmd_shell() {
    no_more_args "$@"
    cd "$REPO_ROOT"
    exec bash
}

cmd_fetch() {
    no_more_args "$@"
    mkdir -p "$SEL4_WORKSPACE"
    cd "$SEL4_WORKSPACE"
    if [ ! -d .repo/manifests ]; then
        log "initialising repo workspace"
        repo init --depth=1 -u "$MANIFEST_URL" -b master -m default.xml
    fi
    # Use the vendored, pinned manifest from this repository.
    cp "$MANIFEST_FILE" ".repo/manifests/$MANIFEST_NAME"
    repo init --depth=1 -m "$MANIFEST_NAME"
    log "syncing sources (this takes a few minutes the first time)"
    repo sync -c --no-tags -j "$(nproc)"
}

cmd_init() {
    local tut="${1:-}" solution=()
    require_tut "$tut"
    shift
    for arg in "$@"; do
        case "$arg" in
            --solution) solution=(--solution) ;;
            *) die "unknown option: $arg" ;;
        esac
    done
    require_fetched
    cd "$SEL4_WORKSPACE"
    rm -rf "$(tut_dir "$tut")" "$(build_dir "$tut")"
    log "generating $tut for $SEL4_PLAT${solution:+ (solution)}"
    ./init --tut "$tut" --plat "$SEL4_PLAT" "${solution[@]}"
    if [ ${#solution[@]} -eq 0 ]; then
        seed_overlay "$tut"
    else
        log "workspace/$tut holds the official solution; tutorials/$tut/ is unchanged"
    fi
}

cmd_build() {
    local tut="${1:-}"
    require_tut "$tut"
    shift
    no_more_args "$@"
    require_fetched
    ensure_init "$tut"
    sync_overlay "$tut"
    ninja -C "$(build_dir "$tut")"
}

# Boot the built image and judge the output with scripts/check_run.py, which
# is stricter than the `check` script sel4-tutorials generates.
run_check() {
    local tut="$1"
    shift
    python3 "$REPO_ROOT/scripts/check_run.py" "$(build_dir "$tut")" "$@"
}

cmd_simulate() {
    local tut="${1:-}"
    require_tut "$tut"
    shift
    no_more_args "$@"
    cmd_build "$tut"
    cd "$(build_dir "$tut")"
    ./simulate
}

cmd_check() {
    local tut="${1:-}" mode=finish
    require_tut "$tut"
    shift
    for arg in "$@"; do
        [ "$mode" = finish ] || die "use only one of --start, --fresh and --solution"
        case "$arg" in
            --start) mode=start ;;
            --fresh) mode=fresh ;;
            --solution) mode=solution ;;
            *) die "unknown option: $arg" ;;
        esac
    done
    case "$mode" in
        start)
            cmd_build "$tut"
            run_check "$tut" --start
            ;;
        solution)
            # Build the official solution as generated, without your sources.
            cmd_init "$tut" --solution
            ninja -C "$(build_dir "$tut")"
            run_check "$tut"
            ;;
        fresh)
            if ! has_overlay "$tut"; then
                # Nothing of yours to judge yet. Say so loudly rather than
                # checking the starting code, which fails by design.
                log "no sources in tutorials/$tut/; skipped (run 'make init TUT=$tut' to start)"
                if [ -n "${GITHUB_ACTIONS:-}" ]; then
                    echo "::notice title=$tut not started::No work in tutorials/$tut/ yet, so it was not checked. Run 'make init TUT=$tut' and commit your sources."
                    if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
                        echo "* \`$tut\`: not started, skipped (no sources in \`tutorials/$tut/\`)" >> "$GITHUB_STEP_SUMMARY"
                    fi
                fi
                return 0
            fi
            # In CI always start from a clean generated copy.
            require_fetched
            cmd_init "$tut"
            cmd_build "$tut"
            run_check "$tut"
            ;;
        finish)
            cmd_build "$tut"
            run_check "$tut"
            ;;
    esac
}

cmd_test_solution() {
    local tut="${1:-}" log_file status
    require_tut "$tut"
    shift
    no_more_args "$@"
    require_fetched
    cd "$SEL4_WORKSPACE"
    log_file="$(mktemp)"
    set +e
    python3 projects/sel4-tutorials/test.py --app="$tut" --config="$SEL4_PLAT" 2>&1 | tee "$log_file"
    status=${PIPESTATUS[0]}
    set -e
    # test.py reports simulation failures in its output but still exits 0.
    if [ "$status" -ne 0 ] || grep -q "<failure" "$log_file"; then
        rm -f "$log_file"
        die "upstream solution test failed for $tut on $SEL4_PLAT"
    fi
    rm -f "$log_file"
    log "upstream solution test passed for $tut on $SEL4_PLAT"
}

# Each platform has its own build directory. evaluation/sel4_qemu.py repeats this.
image_name() {
    if [ "$SEL4_PLAT" = pc99 ]; then echo "$1"; else echo "$1-$SEL4_PLAT"; fi
}

# The sandbox image uses the sources that the tutorials manifest pins.
# Builds <name>, with any further arguments passed to CMake.
build_image() {
    local dir name="$1" cross=()
    shift
    case "$SEL4_PLAT" in
        pc99) ;;
        bcm2711) cross=(-DCROSS_COMPILER_PREFIX=aarch64-linux-gnu-
            -DCMAKE_TOOLCHAIN_FILE="$SEL4_WORKSPACE/kernel/gcc.cmake") ;;
        *) die "the sandbox image supports only SEL4_PLAT=pc99 and bcm2711" ;;
    esac
    require_fetched
    dir="$(build_dir "$(image_name "$name")")"
    mkdir -p "$dir"
    if [ ! -f "$dir/build.ninja" ]; then
        (cd "$dir" && cmake -G Ninja -DSEL4_WORKSPACE="$SEL4_WORKSPACE" \
            -DAGENTIC_PLATFORM="$SEL4_PLAT" ${cross[@]+"${cross[@]}"} "$@" \
            -C "$REPO_ROOT/sandbox/system/settings.cmake" "$REPO_ROOT/sandbox/system")
    fi
    ninja -C "$dir"
}

cmd_sandbox_build() {
    no_more_args "$@"
    build_image sandbox
}

cmd_sandbox_simulate() {
    cmd_sandbox_build "$@"
    cd "$(build_dir "$(image_name sandbox)")"
    ./simulate
}

cmd_sandbox_check() {
    cmd_sandbox_build "$@"
    run_check "$(image_name sandbox)"
}

cmd_sandbox_scenarios() {
    build_image sandbox-scenarios -DAGENTIC_SCENARIOS=ON
    cd "$REPO_ROOT"
    if [ $# -gt 0 ]; then
        python3 evaluation/run_scenarios.py --backend sel4-qemu "$@"
        return
    fi
    # The controls show that the leak oracle and the checks can fail.
    log "controls"
    python3 evaluation/run_scenarios.py --backend sel4-qemu --jobs "$(nproc)" \
        evaluation/sel4/controls/*.toml
    log "scenarios, compared with the recorded results"
    python3 evaluation/run_scenarios.py --backend sel4-qemu --jobs "$(nproc)" \
        --compare evaluation/results/sel4-qemu.json
}

cmd_sandbox_probes() {
    build_image sandbox-scenarios -DAGENTIC_SCENARIOS=ON
    cd "$REPO_ROOT"
    python3 evaluation/boundary_probes.py sel4-qemu "$@"
}

cmd_sandbox_agent() {
    build_image sandbox-agent -DAGENTIC_AGENT=ON
    python3 "$REPO_ROOT/evaluation/run_agent.py" "$@"
}

cmd_clean() {
    if [ $# -gt 1 ]; then die "unexpected argument: $2"; fi
    if [ -n "${1:-}" ]; then
        require_tut "$1"
        rm -rf "$(tut_dir "$1")" "$(build_dir "$1")"
    else
        # Keep the downloaded sources, remove everything generated.
        [ -d "$SEL4_WORKSPACE" ] || return 0
        local d
        for d in "$SEL4_WORKSPACE"/*/; do
            [ -d "$d" ] || continue
            case "$d" in
                *_build/) rm -rf "${d:?}" ;;
                *) [ -f "${d}.tute_config" ] && rm -rf "${d:?}" ;;
            esac
        done
    fi
    return 0
}

main() {
    local cmd="${1:-help}"
    case "$cmd" in
        help | -h | --help) usage; return 0 ;;
        shell | fetch | init | build | simulate | check | test-solution | sandbox-build | sandbox-simulate | sandbox-check | sandbox-scenarios | sandbox-probes | sandbox-agent | clean) ;;
        *) usage >&2; die "unknown command: $cmd" ;;
    esac

    if [ "${SEL4_NATIVE:-0}" != 1 ]; then
        run_in_docker "$@"
    fi
    load_image_env
    export SEL4_PLAT
    trap restore_ownership EXIT
    shift
    "cmd_${cmd//-/_}" "$@"
}

main "$@"
