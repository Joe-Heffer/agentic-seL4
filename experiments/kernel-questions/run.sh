#!/usr/bin/env bash
#
# Build the experiments for several kernel configurations, boot each in QEMU and
# compare the output with check_texts.py. Needs `make fetch` first; output goes to
# workspace/kernel-questions-<configuration>_build/.
#
# Usage: experiments/kernel-questions/run.sh [configuration...]
# Configurations: pc99 pc99-mcs zynqmp zynqmp-mcs (the default), and spike
# spike-mcs, which also need OpenSBI (see README.md).

set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
IMAGE="$(sed -n 's/^: "${SEL4_IMAGE:=\(.*\)}"$/\1/p' "$ROOT/scripts/sel4.sh")"

run_one() {
    local name="$1" dir="$ROOT/workspace/kernel-questions-$1_build" mcs=OFF cross=()
    case "$name" in *-mcs) mcs=ON ;; esac
    case "$name" in
        zynqmp*) cross=(-DCROSS_COMPILER_PREFIX=aarch64-linux-gnu-) ;;
        spike*) cross=(-DCROSS_COMPILER_PREFIX=riscv64-unknown-elf-) ;;
    esac
    mkdir -p "$dir"
    cd "$dir"
    if [ ! -f build.ninja ]; then
        cmake -G Ninja -DSEL4_WORKSPACE="$ROOT/workspace" -DEXPERIMENT_MCS="$mcs" \
            -DEXPERIMENT_PLATFORM="${name%-mcs}" "${cross[@]}" \
            -DCMAKE_TOOLCHAIN_FILE="$ROOT/workspace/kernel/gcc.cmake" \
            -C "$HERE/settings.cmake" "$HERE"
    fi
    ninja
    # A kernel with hypervisor support starts in EL2, which QEMU's board leaves
    # out by default, and the generated script does not ask for.
    case "$name" in zynqmp*) sed -i 's/"xlnx-zcu102"/"xlnx-zcu102,virtualization=on"/' simulate ;; esac
    python3 "$ROOT/scripts/check_run.py" "$dir" --timeout 30 --settle 1
}

if [ "${1:-}" = --one ]; then
    run_one "$2"
    exit
fi
[ "$#" -gt 0 ] || set -- pc99 pc99-mcs zynqmp zynqmp-mcs

declare -A pids
for name in "$@"; do
    case "$name" in pc99 | pc99-mcs | zynqmp | zynqmp-mcs | spike | spike-mcs) ;; *) echo "unknown: $name" >&2; exit 1 ;; esac
    docker run --rm --platform linux/amd64 -v "$ROOT:/host" "${SEL4_IMAGE:-$IMAGE}" \
        bash /host/experiments/kernel-questions/run.sh --one "$name" \
        > "$ROOT/workspace/kernel-questions-$name.log" 2>&1 &
    pids[$name]=$!
done
status=0
for name in "$@"; do
    if wait "${pids[$name]}"; then
        echo "PASS $name"
    else
        echo "FAIL $name (workspace/kernel-questions-$name.log)"
        status=1
    fi
done
exit "$status"
