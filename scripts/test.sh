#!/usr/bin/env bash
#
# Fast checks of scripts/sel4.sh that need no Docker, QEMU or seL4 sources.
# Run with: scripts/test.sh   (or: make test)

set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SEL4="$ROOT/scripts/sel4.sh"
failures=0

# expect <description> <expected exit status> <command...>
expect() {
    local desc="$1" want="$2" got
    shift 2
    "$@" >/dev/null 2>&1
    got=$?
    if [ "$got" -eq "$want" ]; then
        printf 'ok   %s\n' "$desc"
    else
        printf 'FAIL %s (exit %s, wanted %s)\n' "$desc" "$got" "$want"
        failures=$((failures + 1))
    fi
}

export SEL4_NATIVE=1

expect "help exits 0" 0 "$SEL4" help
expect "no arguments prints help" 0 "$SEL4"
expect "unknown command is rejected" 1 "$SEL4" frobnicate
expect "path-like tutorial name is rejected" 1 "$SEL4" build ../evil
expect "hidden tutorial name is rejected" 1 "$SEL4" build .hidden
expect "missing tutorial name is rejected" 1 "$SEL4" build
expect "build without sources fails cleanly" 1 "$SEL4" build capabilities
expect "unknown init option is rejected" 1 "$SEL4" init capabilities --bogus

# The container image must be named identically everywhere it is used.
images=$(grep -rhoE 'trustworthysystems/[a-z0-9]+(:[A-Za-z0-9._-]+|@sha256:[0-9a-f]+)' \
    "$ROOT/scripts/sel4.sh" "$ROOT/.devcontainer/devcontainer.json" \
    "$ROOT/.github/workflows/sel4-tutorials.yml" | sort -u | wc -l)
if [ "$images" -eq 1 ]; then
    echo "ok   build image is the same in script, devcontainer and workflow"
else
    echo "FAIL build image differs between script, devcontainer and workflow"
    failures=$((failures + 1))
fi

if [ "$failures" -ne 0 ]; then
    printf '%d check(s) failed\n' "$failures"
    exit 1
fi
