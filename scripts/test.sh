#!/usr/bin/env bash
#
# Fast checks that need no Docker, QEMU or seL4 sources: scripts/sel4.sh,
# scripts/check_run.py, the reference model, the scenario suite and the
# progress report.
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

# later <description> <expected exit status> <command...>
# As expect, but in the background. finish_later prints the results in order. Use it for
# slow commands that write nothing to the checkout.
later_pids=()
later() {
    local out="$FAKE/later/${#later_pids[@]}"
    mkdir -p "$FAKE/later"
    (
        failures=0
        expect "$@"
        exit "$failures"
    ) >"$out" &
    later_pids+=("$!")
}
finish_later() {
    local i
    for i in "${!later_pids[@]}"; do
        wait "${later_pids[$i]}" || failures=$((failures + 1))
        cat "$FAKE/later/$i"
    done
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
expect "conflicting check options are rejected" 1 "$SEL4" check capabilities --start --fresh
expect "check --solution without sources fails cleanly" 1 "$SEL4" check capabilities --solution
expect "check --fresh with no work in tutorials/ is skipped" 0 "$SEL4" check no-such-tutorial --fresh

# check_run.py against fake build directories: each `simulate` prints canned
# output (modelled on real tutorial runs) and then hangs, as QEMU does.
CHECK="$ROOT/scripts/check_run.py"
FAKE="$(mktemp -d)"
trap 'rm -rf "$FAKE"' EXIT
# Keep the mock prover runs below out of the shared agent log.
export AGENTLOG_DIR="$FAKE/agents"
KMSG='\033[0m<<seL4(CPU 0) [decodeCNodeInvocation/106 T0x1 "rootserver" @401397]: CNode Copy/Mint/Move/Mutate: Source slot invalid or empty.>>\033[0m\n'

# fake_build <name> <output, with printf %b escapes>
fake_build() {
    local dir="$FAKE/$1_build"
    mkdir -p "$dir"
    cat > "$dir/check" <<'EOF'
def main():
    finish_completion_text = """The CNode is [0-9]+ bytes in size
Suspending current thread"""
    start_completion_text = """Failed to set priority"""
EOF
    printf '%b' "$2" > "$dir/out.txt"
    printf '%s\n' 'import sys, time' 'sys.stdout.write(open("out.txt").read())' \
        'sys.stdout.flush()' 'time.sleep(60)' > "$dir/simulate"
}

fake_build pass "Booting\nThe CNode is 4096 bytes in size\n$KMSG${KMSG}Suspending current thread\n"
fake_build late_log "The CNode is 4096 bytes in size\nSuspending current thread\nmain@main.c:56 Failed to suspend current thread\n"
fake_build late_assert "The CNode is 4096 bytes in size\nSuspending current thread\nAssertion failed: error == 0 (main.c: main: 40)\n"
fake_build cond "${KMSG}main@main.c:31 [Cond failed: error]\n\tFailed to set priority\n"
fake_build fault "The CNode is 4096 bytes in size\nCaught cap fault in send phase at address 0\nwhile trying to handle:\nvm fault on data at address 0 with status 0x4\nin thread 0xffffff80083ab400 \"rootserver\" at address 0x401397\nWith stack:\n"
# As the official ipc solution ends: a thread returns from its entry function.
fake_build thread_exit "The CNode is 4096 bytes in size\nSuspending current thread\nCaught cap fault in send phase at address 0\nwhile trying to handle:\nvm fault on data at address 0 with status 0x4\nin thread 0xffffff80083ab400 \"tcb_client_1\" at address 0\nWith stack:\n0x41cee8: 0x4076cd\n"
fake_build silent "Booting\n"

run_fake() { python3 "$CHECK" "$FAKE/$1_build" --timeout 3 --settle 1 "${@:2}"; }
later "check passes expected output with kernel debug messages" 0 run_fake pass
later "check fails on a fatal log after the expected output" 1 run_fake late_log
later "check fails on an assertion after the expected output" 1 run_fake late_assert
later "check fails on ZF_LOGF_IF" 1 run_fake cond
later "check fails on an unhandled fault" 1 run_fake fault
later "check allows a thread returning to address 0" 0 run_fake thread_exit
later "check fails when the expected output never appears" 1 run_fake silent
later "check --start accepts the failing starting state" 0 run_fake cond --start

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

# With a stub docker that prints its arguments: SEL4_CA_BUNDLE is mounted and
# trusted when set, and the container is unchanged when it is not.
mkdir "$FAKE/bin"
printf '#!/bin/sh\necho "$*"\n' > "$FAKE/bin/docker"
chmod +x "$FAKE/bin/docker"
touch "$FAKE/ca.crt"
docker_args() { env SEL4_NATIVE=0 PATH="$FAKE/bin:$PATH" HTTPS_PROXY=http://127.0.0.1:1 "$@" "$SEL4" fetch; }
ca_args_ok() {
    local out
    out=$(docker_args SEL4_CA_BUNDLE="$FAKE/ca.crt") || return 1
    case "$out" in *"$FAKE/ca.crt:/etc/agentic-ca.crt:ro"*"--network host -e HTTPS_PROXY "*) ;; *) return 1 ;; esac
    out=$(docker_args SEL4_CA_BUNDLE=) || return 1
    case "$out" in *agentic-ca* | *--network*) return 1 ;; esac
}
expect "SEL4_CA_BUNDLE is passed to the container only when set" 0 ca_args_ok
expect "unreadable SEL4_CA_BUNDLE is rejected" 1 docker_args SEL4_CA_BUNDLE="$FAKE/missing.crt"

# Every command sel4.sh accepts should have a Make target, and vice versa
# (allowing for the solution, check-start, check-solution and test targets
# that add options).
script_cmds=$(sed -n 's/^ *\(shell | fetch .*\)) ;;$/\1/p' "$SEL4" | tr -d ' ' | tr '|' '\n' | sort)
make_phony=$(sed -n 's/^\.PHONY: *//p' "$ROOT/Makefile" | tr ' ' '\n' | grep -vxE 'help|solution|check-start|check-solution|test|lint-c|scenarios|container-probes|evaluate|community|progress|audit-proofs|check-proofs|crosscheck-proofs|check-skeleton|check-planted|statements|agents|docs|docs-serve|check-citations|references' | sort)
if [ -n "$script_cmds" ] && [ "$script_cmds" = "$make_phony" ]; then
    echo "ok   Makefile targets match sel4.sh commands"
else
    echo "FAIL Makefile targets and sel4.sh commands differ"
    diff <(echo "$script_cmds") <(echo "$make_phony") | sed 's/^/     /'
    failures=$((failures + 1))
fi

expect "isabelle.sh help exits 0" 0 "$ROOT/scripts/isabelle.sh" help
expect "isabelle.sh unknown command is rejected" 1 "$ROOT/scripts/isabelle.sh" frobnicate
expect "isabelle.sh crosscheck rejects extra args" 1 "$ROOT/scripts/isabelle.sh" crosscheck extra

# With a stub isabelle: a build fails if Isabelle reports a dependency that the
# snapshot leaves out, or reports nothing.
mkdir "$FAKE/isabelle"
cat >"$FAKE/isabelle/isabelle" <<'EOF'
#!/usr/bin/env bash
[ "$1" = export ] || exit 0
while [ "$1" != -O ]; do shift; done
mkdir -p "$2/Agentic_seL4.Agentic_Checks/statements"
out="$2/Agentic_seL4.Agentic_Checks/statements"
# Every statement depends on the type of rights. DEPENDENCY is reported for THM-12.
for snapshot in "$SNAPSHOTS"/thm-*.txt; do
    id="$(basename "$snapshot" .txt)"
    echo "Agentic_Model $RIGHT_LINE type right" >"$out/${id^^}"
done
rm "$out/THM-12"
[ -z "$DEPENDENCY" ] || echo "$DEPENDENCY" >"$out/THM-12"
EOF
chmod +x "$FAKE/isabelle/isabelle"
run_line=$(grep -n '^definition run ::' "$ROOT/proofs/theories/Agentic_Dynamic_Flow.thy" | cut -d: -f1)
right_line=$(grep -n '^datatype right =' "$ROOT/proofs/theories/Agentic_Model.thy" | cut -d: -f1)
isabelle_build() {
    PATH="$FAKE/isabelle:$PATH" ISABELLE_NATIVE=1 DEPENDENCY="$1" \
        SNAPSHOTS="$ROOT/proofs/statements" RIGHT_LINE="$right_line" "$ROOT/scripts/isabelle.sh" build
}
expect "isabelle.sh accepts a dependency that the snapshot shows" 0 \
    isabelle_build "Agentic_Dynamic_Flow $run_line const run"
expect "isabelle.sh rejects a dependency that the snapshot leaves out" 1 \
    isabelle_build "Agentic_Dynamic_Flow 1 const run"
expect "isabelle.sh rejects a build that reports no dependencies" 1 isabelle_build ""

# With a stub curl that serves a small archive: sources are fetched once, at the
# pinned versions, and a failed download leaves nothing behind.
FETCH="$ROOT/scripts/fetch-proof-sources.sh"
mkdir -p "$FAKE/archive/top" "$FAKE/curl-bin"
echo ok > "$FAKE/archive/top/ROOTS"
tar -czf "$FAKE/sources.tar.gz" -C "$FAKE/archive" top
cat > "$FAKE/curl-bin/curl" <<EOF
#!/bin/sh
echo "\$*" >> "$FAKE/curl.log"
[ -z "\${FAIL:-}" ] || exit 22
while [ "\$1" != -o ]; do shift; done
cp "$FAKE/sources.tar.gz" "\$2"
EOF
chmod +x "$FAKE/curl-bin/curl"
fetch_sources() { env PATH="$FAKE/curl-bin:$PATH" PROOF_SOURCES_DIR="$FAKE/src" "$@"; }
fetch_ok() {
    local commit
    commit=$(sed -n 's/^ARG L4V_COMMIT=//p' "$ROOT/proofs/docker/Dockerfile")
    fetch_sources "$FETCH" && fetch_sources "$FETCH" l4v || return 1
    [ -f "$FAKE/src/l4v-$commit/ROOTS" ] && ls "$FAKE"/src/afp-*/thys/Bounded_Deducibility_Security/ROOTS &&
        [ "$(wc -l < "$FAKE/curl.log")" -eq 2 ]
}
fetch_failure_is_clean() {
    ! fetch_sources FAIL=1 PROOF_SOURCES_DIR="$FAKE/src2" "$FETCH" afp && [ -z "$(ls -A "$FAKE/src2")" ]
}
expect "fetch-proof-sources.sh fetches each pinned source once" 0 fetch_ok
expect "fetch-proof-sources.sh leaves nothing after a failed download" 0 fetch_failure_is_clean
expect "fetch-proof-sources.sh rejects an unknown source" 1 "$FETCH" frobnicate

# The container image must be named identically everywhere it is used.
images=$(grep -rhoE 'trustworthysystems/[a-z0-9]+(:[A-Za-z0-9._-]+|@sha256:[0-9a-f]+)' \
    "$ROOT/scripts/sel4.sh" "$ROOT/.devcontainer/devcontainer.json" \
    "$ROOT/.github/workflows/sel4-smoke.yml" | sort -u | wc -l)
if [ "$images" -eq 1 ]; then
    echo "ok   build image is the same in script, devcontainer and workflow"
else
    echo "FAIL build image differs between script, devcontainer and workflow"
    failures=$((failures + 1))
fi

# actionlint is pinned in the lint workflow and in the local installer.
actionlint_version=$(sed -n 's/^ACTIONLINT_VERSION=//p' "$ROOT/scripts/install-linters.sh")
expect "actionlint version matches the lint workflow" 0 \
    grep -qF "ACTIONLINT_VERSION: $actionlint_version" "$ROOT/.github/workflows/lint.yml"

# The pre-commit hooks use the same linter versions as CI.
expect "pre-commit actionlint version matches the installer" 0 \
    grep -qF "rev: v$actionlint_version" "$ROOT/.pre-commit-config.yaml"
markdownlint_version=$(sed -n 's/^MARKDOWNLINT_CLI2_VERSION=//p' "$ROOT/scripts/install-linters.sh")
expect "pre-commit markdownlint version matches the installer" 0 \
    grep -qF "rev: v$markdownlint_version" "$ROOT/.pre-commit-config.yaml"

expect "CI installs the same pre-commit as setup-env.sh" 0 \
    grep -qF "pre-commit==$(sed -n 's/^PRE_COMMIT_VERSION=//p' "$ROOT/scripts/setup-env.sh")" \
    "$ROOT/.github/workflows/lint.yml"

# Stanage HPC workflow checks: syntax, offline dry-run, flag rejection, and
# pinned-version consistency against proofs/docker/Dockerfile.
for hpc_script in "$ROOT"/hpc/stanage/*.sh "$ROOT"/hpc/stanage/*.sbatch; do
    expect "syntax ok: ${hpc_script#"$ROOT"/}" 0 bash -n "$hpc_script"
done
expect "stanage 00_setup.sh --help exits 0" 0 "$ROOT/hpc/stanage/00_setup.sh" --help
expect "stanage 00_setup.sh rejects unknown option" 1 "$ROOT/hpc/stanage/00_setup.sh" --bogus
expect "stanage 00_setup.sh --dry-run succeeds offline" 0 \
    env STANAGE_PARSCRATCH_USER="$FAKE/parscratch" STANAGE_FASTDATA="$FAKE/fastdata" \
    "$ROOT/hpc/stanage/00_setup.sh" --dry-run --with-afp --with-l4v --with-vllm --model test/org-model

DOCKERFILE="$ROOT/proofs/docker/Dockerfile"
ENV_SH="$ROOT/hpc/stanage/env.sh"
df_isa=$(sed -n 's/^FROM \(makarius\/isabelle:[^ ]*\)$/\1/p' "$DOCKERFILE")
env_isa=$(sed -n 's/^ISABELLE_IMAGE_URI="\${ISABELLE_IMAGE_URI:-docker:\/\/\([^}]*\)}".*/\1/p' "$ENV_SH")
df_afp=$(sed -n 's/^ARG AFP_VERSION=\(.*\)$/\1/p' "$DOCKERFILE")
env_afp=$(sed -n 's/^AFP_VERSION="\${AFP_VERSION:-\([^}]*\)}".*/\1/p' "$ENV_SH")
df_l4v=$(sed -n 's/^ARG L4V_COMMIT=\(.*\)$/\1/p' "$DOCKERFILE")
env_l4v=$(sed -n 's/^L4V_COMMIT="\${L4V_COMMIT:-\([^}]*\)}".*/\1/p' "$ENV_SH")
if [ -n "$df_isa" ] && [ "$df_isa" = "$env_isa" ] \
    && [ -n "$df_afp" ] && [ "$df_afp" = "$env_afp" ] \
    && [ -n "$df_l4v" ] && [ "$df_l4v" = "$env_l4v" ]; then
    echo "ok   Stanage env.sh pins match proofs/docker/Dockerfile"
else
    echo "FAIL Stanage env.sh pins differ from proofs/docker/Dockerfile"
    echo "     isabelle: Dockerfile='$df_isa' env.sh='$env_isa'"
    echo "     afp:      Dockerfile='$df_afp' env.sh='$env_afp'"
    echo "     l4v:      Dockerfile='$df_l4v' env.sh='$env_l4v'"
    failures=$((failures + 1))
fi

# Snakemake HPC workflow files, aggregator unit tests and offline mock pipeline.
for hpc_file in \
    "$ROOT/hpc/workflow/Snakefile" \
    "$ROOT/hpc/workflow/config.yaml" \
    "$ROOT/hpc/profiles/local-mock/config.yaml" \
    "$ROOT/hpc/profiles/stanage/config.yaml"; do
    if [ -f "$hpc_file" ]; then
        printf 'ok   present: %s\n' "${hpc_file#"$ROOT"/}"
    else
        printf 'FAIL missing: %s\n' "${hpc_file#"$ROOT"/}"
        failures=$((failures + 1))
    fi
done
expect "HPC workflow aggregator unit tests pass" 0 \
    python3 -m unittest discover -s "$ROOT/hpc/workflow/tests"
expect "mock heap build writes build_summary.json" 0 \
    env BUILD_MOCK=1 OUT_DIR="$FAKE/heaps" bash "$ROOT/hpc/stanage/build_heaps.sbatch"
expect "mock prover eval writes summary.json" 0 \
    env PROVER_MOCK=1 OUT_DIR="$FAKE/eval/dev_suite/mock-baseline" bash "$ROOT/hpc/stanage/prover_eval_cpu.sbatch"
expect "report aggregator succeeds on mock output" 0 \
    python3 "$ROOT/hpc/workflow/scripts/aggregate_reports.py" \
    --output-md "$FAKE/comparison.md" \
    --output-json "$FAKE/comparison.json" \
    "$FAKE/eval/dev_suite/mock-baseline/summary.json"
if [ -s "$FAKE/heaps/build_summary.json" ] \
    && [ -s "$FAKE/eval/dev_suite/mock-baseline/summary.json" ] \
    && [ -s "$FAKE/comparison.md" ] \
    && [ -s "$FAKE/comparison.json" ]; then
    echo "ok   offline mock HPC pipeline produced non-empty outputs"
else
    echo "FAIL offline mock HPC pipeline missing expected outputs"
    failures=$((failures + 1))
fi

# ---------------------------------------------------------------------------
# Project framework: reference model, scenario suite, register and report.
# Needs Python 3.11 or later (tomllib).
# ---------------------------------------------------------------------------

later "reference model unit tests pass" 0 \
    python3 -m unittest discover -s "$ROOT/sandbox/model/tests"
if command -v cc >/dev/null; then
    later "monitor core matches the reference model, and tool stubs fail closed" 0 \
        python3 -m unittest discover -s "$ROOT/sandbox/tests"
else
    echo "skip sandbox C tests (no C compiler)"
fi
later "seL4 code keeps to sandbox/architecture.toml" 0 \
    python3 "$ROOT/scripts/check_c.py" --compile
expect "performance results checker unit tests pass" 0 \
    python3 -m unittest discover -s "$ROOT/benchmarks/tests"
expect "committed performance results are valid" 0 \
    python3 "$ROOT/benchmarks/sandbox/results.py"
expect "every scenario step matches its expected outcome" 0 \
    python3 "$ROOT/evaluation/run_scenarios.py"
expect "evaluation framework unit tests pass" 0 \
    python3 -m unittest discover -s "$ROOT/evaluation/tests"
expect "safeguarding evaluation gates pass across reference backends" 0 \
    python3 "$ROOT/evaluation/evaluate.py" --all-backends --check-gates --strict-expect
expect "community submission validator unit tests pass" 0 \
    python3 -m unittest discover -s "$ROOT/community/tests"
# Submissions sit outside the trusted suite, so one that a model change has made
# stale is reported here and does not fail the run.
python3 "$ROOT/community/submit.py" stale ||
    echo "warn could not check community submissions; run make community"
expect "progress report is up to date with the register" 0 \
    python3 "$ROOT/scripts/progress.py" --check
expect "agent log unit tests pass" 0 \
    python3 -m unittest discover -s "$ROOT/agentlog/tests"
later "proof auditor unit tests pass" 0 \
    python3 -m unittest discover -s "$ROOT/proofs/tests"
expect "proof audit passes" 0 \
    python3 "$ROOT/proofs/audit.py"
expect "proof style check passes" 0 \
    python3 "$ROOT/proofs/lint.py"
later "every planted model error is caught" 0 \
    python3 "$ROOT/proofs/planted.py" model
later "every planted error that Isabelle accepts is caught by the audit" 0 \
    python3 "$ROOT/proofs/planted.py" audit
expect "reference list is well formed" 0 \
    python3 "$ROOT/scripts/citations.py"
later "unit tests of scripts/ pass" 0 \
    python3 -m unittest discover -s "$ROOT/scripts" -p "test_*.py"
expect "docs site staging and link check pass" 0 \
    python3 "$ROOT/scripts/build_docs.py" check

# A malformed scenario must be rejected, not silently skipped.
printf 'id = "BAD"\ntitle = "x"\ncategory = "tool-misuse"\nkind = "attack"\ndescription = "x"\n[[step]]\nactor = "agent"\nop = "read"\ncap = "c"\nexpect = "denied"\n' \
    > "$FAKE/bad.toml"
expect "attack scenario without a goal step is rejected" 2 \
    python3 "$ROOT/evaluation/run_scenarios.py" "$FAKE/bad.toml"

# The monitor's C interface must compile and name the same operations as the
# reference model.
HEADER="$ROOT/sandbox/monitor/include/agentic/monitor.h"
if command -v cc >/dev/null; then
    expect "monitor.h compiles with -Wall -Werror" 0 \
        cc -std=c11 -Wall -Wextra -Werror -fsyntax-only -x c "$HEADER"
else
    echo "skip monitor.h compile check (no C compiler)"
fi
header_ops=$(sed -n 's/^ *AGENTIC_OP_\([A-Z_]*\) *=.*/\1/p' "$HEADER" | tr 'A-Z' 'a-z')
model_ops=$(cd "$ROOT/sandbox/model" && python3 -c 'from agentic_model import OPERATIONS; print("\n".join(OPERATIONS))')
if [ -n "$model_ops" ] && [ "$header_ops" = "$model_ops" ]; then
    echo "ok   monitor.h operations match the reference model"
else
    echo "FAIL monitor.h operations differ from agentic_model.OPERATIONS"
    diff <(echo "$header_ops") <(echo "$model_ops") | sed 's/^/     /'
    failures=$((failures + 1))
fi

finish_later

if [ "$failures" -ne 0 ]; then
    printf '%d check(s) failed\n' "$failures"
    exit 1
fi
