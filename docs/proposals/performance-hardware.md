# Hardware for the performance measurements (#70)

**Status: decided on 2026-12-26.** Joe asked for the three decisions below to be made on his behalf, and they follow the recommendations here. The board has not been bought. This covers the first part of [#70](https://github.com/Joe-Heffer/agentic-seL4/issues/70): which machine to use for revocation latency (P1) and overhead against gVisor and Firecracker (P2).

**The project uses a Raspberry Pi 4 Model B with 8 GB of memory.** seL4 has a verified configuration for it, it can run both baselines in principle, and the project’s pinned tools already build an image for it that boots in QEMU. It is much cheaper than the ZCU102 that the reference design named before.

## Decisions

| # | Question | Decision | Confidence |
| --- | --- | --- | --- |
| 1 | Which board to obtain | Raspberry Pi 4 Model B, 8 GB | Medium: neither baseline has been run on one |
| 2 | Whether the reference design moves from ZynqMP to the same board | Yes. ZynqMP is the fallback if the sandbox cannot run on the Pi 4 | Medium: the sandbox runs on AArch64 in QEMU, and not yet on the board |
| 3 | What P1 varies in place of the number of descendants | The number of other live grants of the same tool: 0, 10, 100 and 1000 | High that a change is needed, medium on the replacement |

## What the machine must do

1. **Match the architecture chosen in [#62](kernel-design.md#2-kernel-configuration)**: AArch64 without MCS, in a configuration that seL4’s integrity and confidentiality proofs cover.
2. **Run the baselines on the same machine.** Firecracker needs Linux with `/dev/kvm`. gVisor needs Linux 5.9 or later on x86-64 or ARM64.
3. **Give user programs a cycle counter**, for P1 and the tool-call part of P2.
4. **Load images and return output without a person**, for the `sel4-hw` target.

## Options

The first four boards have an `AARCH64_*_verified.cmake` file in the pinned kernel (`6afa59fb`), and its `CAVEATS.md` lists them as having a functional correctness proof to C. The seL4 documentation gives AArch64 integrity and confidentiality proofs as well.

| Board | Processor | For | Against | Price seen |
| --- | --- | --- | --- | --- |
| **Raspberry Pi 4B** (chosen) | Cortex-A72 | The pinned kernel has settings for 1, 2, 4 and 8 GB. QEMU emulates it, so images can be tested in CI first | No IOMMU. Not on Firecracker’s tested list | Not found for 8 GB |
| Raspberry Pi 5 | Cortex-A76 | Faster. Firecracker’s change log names it in a fix for snapshots | No IOMMU. The pinned kernel uses only the first 1 GB unless given an overlay. QEMU 10.0 in the build image does not emulate it | $385, or £275 to £339, for 16 GB |
| ZCU102 | Cortex-A53 | Named by the reference design until this decision. Emulated by QEMU. Has an IOMMU, which the verified configuration does not use | Cost. An older, slower core. Booting needs AMD’s tools to build a boot image | $3,234 |
| Ultra96-V2 | Cortex-A53 | The same chip family as the ZCU102 | Reported as discontinued, with little stock | About $300 to $550 |
| Kria KV260 | Cortex-A53 | The same chip family, and cheap | The pinned kernel has no settings or verified configuration for it. 26 weeks’ lead time | $249 |
| x86-64 PC | Any | Easiest for both baselines, and what the sandbox runs on today | seL4 has no integrity or confidentiality proof for x86-64, so the figures would describe a different design from the claims | Not checked |

Prices were found by web search on 2026-12-26 and need checking with a supplier. Raspberry Pi prices rose several times in 2026 because of memory costs. A 4 GB Pi 4 would serve P1, and leaves less room for several microVMs in P2.

A rented Arm server does not fit: the seL4 kernel has no verified configuration for one.

## What was tested

These ran on 2026-12-26 with the pinned sources, in the project’s build image. No hardware was used.

| Check | Raspberry Pi 4 | Raspberry Pi 5 | ZCU102 |
| --- | --- | --- | --- |
| Verified kernel builds | Yes | Yes | Yes |
| [Kernel experiment](../../experiments/kernel-questions/README.md) builds, with hypervisor support | Yes | Yes | Yes |
| It boots in QEMU | Yes | No emulator | Yes |
| Its results | The same 54 lines as the ZCU102 | Not run | As recorded before |

To repeat the Raspberry Pi 4 run: `experiments/kernel-questions/run.sh bcm2711`.

## Can the baselines run on a Raspberry Pi 4?

Probably, and this is the main risk.

* **Firecracker.** Its tested Arm machines are all AWS Graviton servers. The Pi 4 has an older interrupt controller (GICv2), which Firecracker did not support at first. Its [source](https://github.com/firecracker-microvm/firecracker/blob/main/src/vmm/src/arch/aarch64/gic/mod.rs) now falls back to GICv2, and the [request for Pi 4 support](https://github.com/firecracker-microvm/firecracker/issues/1196) is closed as implemented. The host kernel should be one that Firecracker supports; 6.18 has the longest support.
* **gVisor.** Its default platform, `systrap`, does not need KVM. Users report that gVisor fails on a Raspberry Pi 5 with the stock Raspberry Pi OS kernel, which has 39-bit virtual addresses, and that a 48-bit kernel such as Ubuntu’s works. gVisor’s own advice is that KVM is usually fastest outside a virtual machine, so a fair comparison should try both platforms.

The Raspberry Pi 5 and the ZCU102 also use GICv2, so choosing one of them would not avoid the Firecracker risk.

**Test this first.** Before any seL4 work on the board, install Ubuntu, start one Firecracker microVM and run one container under `runsc`. If Firecracker fails, P1 is unaffected, and P2 needs another machine or a comparison with gVisor alone.

## Limits on what the figures can claim

* **The measured kernel is not exactly the verified one.** Reading the cycle counter from a user program needs `KernelArmExportPMUUser`, which the verified configurations leave off. Switching it on in the Pi 4 configuration still builds, and changes nothing else that was selected. Every result must record this setting. The generic timer could check that it does not change the timings, at a much coarser resolution (54 MHz).
* **Debug kernels must not be used.** The sandbox image and the experiment print through the kernel’s debug interface. The hardware image needs a serial driver of its own.
* **Fix the clock speed.** Cycle counts hide changes in frequency, but memory does not speed up with the core. Set the same fixed frequency for seL4 and Linux, use a heat sink, and record both.
* **One core.** The seL4 design uses one core and the baselines can use four. Report the baselines pinned to one core as well as unrestricted.
* **No IOMMU protection.** The verified AArch64 configuration has the SMMU off on every board, so this does not separate the options. It matters for the network domain ([#68](https://github.com/Joe-Heffer/agentic-seL4/issues/68)).

## What P1 varies

[P1](../project/metrics.md#p1-revocation-latency) used to ask for revocation of a capability with 1, 10, 100 and 1000 descendants. The design has since ruled this out. Agents cannot copy a capability, so a grant on seL4 has [at most two descendants](../spec/sandbox.md#copies), the `call` and `send` slots of its holder. The larger cases could not be produced on any hardware.

What can grow is the number of **other** live grants of the same tool, which a revocation has to leave alone. P1 now uses 0, 10, 100 and 1000 of them, with and without shared state to clear. This tests whether the cost of a revocation depends on how many other clients a tool has.

**The benchmark needs its own build of the monitor with higher limits.** The normal build allows 255 badges for each tool, 64 grants for each domain and 64 live tool grants in all. It never reuses a badge or a grant’s slot number, so 1000 runs would use them up even with no other grants. The limits are constants in `core.h` and `platform_sel4.c`. Some of the monitor’s loops run up to them, so they can affect the timing, and each result has to record them in `configuration`.

## Loading images without a person

For either Raspberry Pi, seL4’s documentation boots U-Boot from an SD card and loads the image by hand. For `sel4-hw`:

1. U-Boot fetches the image over the network (TFTP) at every start, so that the SD card never changes.
2. A USB serial adapter on GPIO pins 14 and 15 carries the output to a host, where a script checks it as `scripts/check_run.py` does for QEMU.
3. A power switch that the host controls restarts the board.

Linux for the baselines goes on a second SD card or a USB disk. Network loading is a standard U-Boot feature and has not been tried here.

## What to buy

* Raspberry Pi 4 Model B, 8 GB, with its power supply and a heat sink or fan case
* two microSD cards
* a 3.3 V USB serial adapter (5 V can damage the board)
* an Ethernet cable
* a USB-controlled power switch or a smart plug with a local interface

## Next steps

1. Test both baselines on the board, as above.
2. Port the sandbox image to AArch64. **Done in QEMU on 2026-12-26** ([how to run it](../running-sel4.md#on-aarch64)). On the board, check the pins of the two serial ports: the driver for the line out of the system leaves them as the firmware set them, and the kernel’s console may need the same ones.
3. Check on the board that the timer takes the processor from a thread that never blocks, because the monitor’s [limit on waiting](../spec/sandbox.md#waiting-for-a-tool-server) depends on it. It does in QEMU, once QEMU’s interrupt controller is [set up as the board’s is](../running-sel4.md#on-aarch64).
4. Add the `sel4-hw` target, then the P1 and P2 programs.

## Not confirmed

* No board was available, so nothing here was tested on hardware.
* The list of boards on the rendered seL4 verified-configurations page was not read, because the site was not reachable. The board list comes from the pinned kernel’s `CAVEATS.md`, and the AArch64 proofs from the page’s source.
* The reports about gVisor on a Raspberry Pi are from users and concern the Pi 5.

## Sources

* seL4: `configs/`, `CAVEATS.md`, `config.cmake` and `src/plat/` in the pinned kernel; documentation sources for [verified configurations](https://github.com/seL4/docs/blob/master/projects/sel4/verified-configurations.md), [Raspberry Pi 4](https://github.com/seL4/docs/blob/master/Hardware/Rpi4.md), [Raspberry Pi 5](https://github.com/seL4/docs/blob/master/Hardware/Rpi5.md) and [ZCU102](https://github.com/seL4/docs/blob/master/Hardware/ZCU102.md)
* Firecracker: [README](https://github.com/firecracker-microvm/firecracker/blob/main/README.md), [kernel policy](https://github.com/firecracker-microvm/firecracker/blob/main/docs/kernel-policy.md) and [change log](https://github.com/firecracker-microvm/firecracker/blob/main/CHANGELOG.md)
* gVisor: [installation](https://github.com/google/gvisor/blob/master/g3doc/user_guide/install.md), [platforms](https://github.com/google/gvisor/blob/master/g3doc/architecture_guide/platforms.md) and [issue 9613](https://github.com/google/gvisor/issues/9613) on virtual address sizes
* Prices: AMD for the [ZCU102](https://www.amd.com/en/products/adaptive-socs-and-fpgas/evaluation-boards/ek-u1-zcu102-g.html) and [KV260](https://www.amd.com/en/products/system-on-modules/kria/k26/kv260-vision-starter-kit.html); [TechSpot](https://www.techspot.com/news/114465-raspberry-pi-5-16gb-now-costs-385-more.html) for the Raspberry Pi 5; [PYNQ forum](https://discuss.pynq.io/t/reaching-out-to-the-ultra96-pynq-community/8173) and [Octopart](https://octopart.com/part/avnet/AES-ULTRA96-V2-I-G) for the Ultra96-V2
