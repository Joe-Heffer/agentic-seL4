# Kernel experiments for #62

A small seL4 system that tests how the kernel behaves in the cases that the monitor design depends on. The results support the [proposals for the open kernel questions](../../docs/proposals/kernel-design.md). It is test code, separate from the sandbox image, and nothing in `sandbox/` uses it.

The root task (`src/experiment.c`) plays the monitor and the tool server. It loads one process (`src/probe.c`) that plays a compromised agent, whose CSpace starts empty.

## Run it

This needs Docker and the pinned sources ([set-up](../../docs/running-sel4.md)):

```sh
make fetch
experiments/kernel-questions/run.sh              # five kernels, in parallel
experiments/kernel-questions/run.sh pc99         # one of them
```

Each run builds the image, boots it in QEMU and compares every line with `check_texts.py`. The first run takes about a minute, and later ones a few seconds. Output is in `workspace/kernel-questions-<configuration>.log`.

| Configuration | Kernel |
| --- | --- |
| `pc99`, `pc99-mcs` | x86-64 |
| `zynqmp`, `zynqmp-mcs` | AArch64 with hypervisor support, on the board of `AARCH64_zynqmp_verified.cmake` |
| `zynqmp-el1` | The same board without hypervisor support or MCS |
| `bcm2711` | AArch64 with hypervisor support, on the board of `AARCH64_bcm2711_verified.cmake` (Raspberry Pi 4). Not run by default |
| `spike`, `spike-mcs` | RISC-V 64. Not run by default, because it needs OpenSBI |

The project’s manifest does not include OpenSBI. To run the RISC-V configurations, fetch version 0.9 (commit `234ed8e427f4d92903123199f6590d144e0d9351`) first:

```sh
git clone --depth 1 -b v0.9 https://github.com/riscv-software-src/opensbi.git workspace/opensbi
experiments/kernel-questions/run.sh spike spike-mcs
```

All are debug kernels, so none is a configuration that the seL4 proofs cover.

## Results

On 2026-12-24 the first four configurations and both RISC-V ones gave the results in `check_texts.py`, apart from the `T`, `W`, `N`, `S4` and `R` lines. Those were added on 2026-12-25 and ran on the five default configurations, not on RISC-V. `bcm2711` was added on 2026-12-26. A value of 1 means yes and 0 means no, unless the line says that it counts something.

| Lines | Tests |
| --- | --- |
| `L1` to `L5` | What a process can do without a capability to its own CNode |
| `D1` to `D5` | Which copies `seL4_CNode_Revoke` reaches, for frames and for endpoints |
| `B1` to `B8` | Granting, narrowing, revoking and wiping a buffer, as in RC-001 |
| `T1` to `T4` | Which capabilities sent over IPC a revocation reaches, and whether it removes a mapping in use |
| `C0` to `C4` | Replacing one endpoint capability and keeping copies of it |
| `M1` to `M9` | Rights on endpoints, blocked senders, and calls in flight when a thread is suspended |
| `W1` to `W8` | Leaving a domain running while the monitor works, and what a repeated call carries |
| `N1`, `N2` | A process with a capability to a CNode that is not its own |
| `S1` to `S4` | MCS only: stopping a thread by taking away its scheduling context, and receiving with a reply object that is in use |
| `R1` to `R4` | MCS only: aborting a call to a server that runs on its caller’s scheduling context |

As a check on the test itself, removing the wipe made `B7` fail, and removing the unmap made `B6` fail.

`W1` is the control for `W2`: at equal priority the timer lets the other domain run between the monitor’s calls, and at the top priority it does not run. `W1` to `W5` need the timer to take the processor from a thread that never blocks. On `bcm2711` that needs an [option for QEMU’s interrupt controller](../../docs/running-sel4.md#on-aarch64), which `run.sh` gives, and all five then give the same results as on the other kernels. On `zynqmp` with hypervisor support no interrupt arrives, and those lines print “not tested”. The cause is probably the same, but the image did not boot when QEMU’s ZCU102 was given security extensions. The same board without hypervisor support passes.
