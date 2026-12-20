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
expect "unknown check option is rejected" 1 "$SEL4" check capabilities --bogus
expect "simulate without a tutorial name fails cleanly" 1 "$SEL4" simulate
expect "extra build argument is rejected" 1 "$SEL4" build capabilities extra
expect "extra clean argument is rejected" 1 "$SEL4" clean capabilities extra
expect "invalid clean name is rejected" 1 "$SEL4" clean ../evil

# Errors must come from die(), not from bash itself (e.g. "unbound variable").
for args in "simulate" "build" "check" "init" "test-solution" "clean ../evil"; do
    # shellcheck disable=SC2086 # word splitting of $args is intended
    out=$("$SEL4" $args 2>&1)
    case "$out" in
        error:*) printf 'ok   %s reports a clean error\n' "$args" ;;
        *)
            printf 'FAIL %s: unexpected output: %s\n' "$args" "$out"
            failures=$((failures + 1))
            ;;
    esac
done

# Every command sel4.sh accepts should have a Make target, and vice versa
# (allowing for the solution, check-start and test targets that add options).
script_cmds=$(sed -n 's/^ *\(shell | fetch .*\)) ;;$/\1/p' "$SEL4" | tr -d ' ' | tr '|' '\n' | sort)
make_phony=$(sed -n 's/^\.PHONY: *//p' "$ROOT/Makefile" | tr ' ' '\n' | grep -vxE 'help|solution|check-start|test' | sort)
if [ -n "$script_cmds" ] && [ "$script_cmds" = "$make_phony" ]; then
    echo "ok   Makefile targets match sel4.sh commands"
else
    echo "FAIL Makefile targets and sel4.sh commands differ"
    diff <(echo "$script_cmds") <(echo "$make_phony") | sed 's/^/     /'
    failures=$((failures + 1))
fi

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
