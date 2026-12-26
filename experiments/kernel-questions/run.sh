#!/usr/bin/env bash
#
# Build the experiments for several kernel configurations, boot each in QEMU and
# compare the output with check_texts.py. Needs `make fetch` first; output goes to
# workspace/kernel-questions-<configuration>_build/.
#
# Usage: experiments/kernel-questions/run.sh [configuration...]
# Configurations: pc99 pc99-mcs zynqmp zynqmp-mcs zynqmp-el1 (the default), and
# bcm2711 (Raspberry Pi 4), and spike spike-mcs, which also need OpenSBI (see
# README.md).

set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
IMAGE="$(sed -n 's/^: "${SEL4_IMAGE:=\(.*\)}"$/\1/p' "$ROOT/scripts/sel4.sh")"

restore_ownership() {
    if [ -n "${HOST_UID:-}" ] && [ "$HOST_UID" != 0 ] && [ -n "${1:-}" ]; then
        chown -R "$HOST_UID:${HOST_GID:-$HOST_UID}" "$1" 2>/dev/null || true
    fi
}

run_one() {
    local name="$1" dir="$ROOT/workspace/kernel-questions-$1_build" mcs=OFF cross=()
    RUN_DIR="$dir"
    trap 'restore_ownership "${RUN_DIR:-}"' EXIT
    case "$name" in *-mcs) mcs=ON ;; esac
    case "$name" in
        zynqmp* | bcm2711) cross=(-DCROSS_COMPILER_PREFIX=aarch64-linux-gnu-) ;;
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
    case "$name" in zynqmp | zynqmp-mcs) sed -i 's/"xlnx-zcu102"/"xlnx-zcu102,virtualization=on"/' simulate ;; esac
    # The build system has no QEMU settings for the Pi 4. seL4 uses its second UART.
    # Without security extensions in the interrupt controller, no interrupt arrives.
    case "$name" in bcm2711) cat > simulate <<'EOF' ;; esac
import os
os.execvp("qemu-system-aarch64", [
    "qemu-system-aarch64", "-machine", "raspi4b", "-m", "2G", "-display", "none",
    "-global", "arm_gic.has-security-extensions=on",
    "-serial", "null", "-serial", "mon:stdio",
    "-kernel", "images/experiment-image-arm-bcm2711"])
EOF
    python3 "$ROOT/scripts/check_run.py" "$dir" --timeout 30 --settle 1
}

if [ "${1:-}" = --one ]; then
    run_one "${2:?missing configuration name}"
    exit
fi
[ "$#" -gt 0 ] || set -- pc99 pc99-mcs zynqmp zynqmp-mcs zynqmp-el1

if [ ! -d "$ROOT/workspace/kernel" ]; then
    echo "error: workspace/kernel missing; run 'make fetch' first" >&2
    exit 1
fi

names=()
for name in "$@"; do
    case "$name" in
        pc99 | pc99-mcs | zynqmp | zynqmp-mcs | zynqmp-el1 | bcm2711 | spike | spike-mcs) ;;
        *) echo "unknown: $name" >&2; exit 1 ;;
    esac
    case "$name" in
        spike*)
            if [ ! -d "$ROOT/workspace/opensbi" ]; then
                echo "error: workspace/opensbi missing for $name; see experiments/kernel-questions/README.md" >&2
                exit 1
            fi
            ;;
    esac
    for seen in ${names[@]+"${names[@]}"}; do
        if [ "$seen" = "$name" ]; then
            echo "error: duplicate configuration: $name" >&2
            exit 1
        fi
    done
    names+=("$name")
done

mkdir -p "$ROOT/workspace"

pids=()
for name in "${names[@]}"; do
    if [ "${SEL4_NATIVE:-0}" = 1 ]; then
        bash "$HERE/run.sh" --one "$name" \
            > "$ROOT/workspace/kernel-questions-$name.log" 2>&1 &
    else
        docker run --rm --platform linux/amd64 \
            -v "$ROOT:/host" \
            -e HOST_UID="$(id -u)" -e HOST_GID="$(id -g)" \
            "${SEL4_IMAGE:-$IMAGE}" \
            bash /host/experiments/kernel-questions/run.sh --one "$name" \
            > "$ROOT/workspace/kernel-questions-$name.log" 2>&1 &
    fi
    pids+=($!)
done
status=0
for i in "${!names[@]}"; do
    name="${names[$i]}"
    if wait "${pids[$i]}"; then
        echo "PASS $name"
    else
        echo "FAIL $name (workspace/kernel-questions-$name.log)"
        status=1
    fi
done
exit "$status"
