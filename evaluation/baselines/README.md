# Baseline sandboxes

Criterion S3 compares the seL4 sandbox with containers and microVMs. This page has the configuration of each baseline, what [boundary probes](#boundary-probes) found, and how attacks that a baseline cannot run are scored. Work is tracked in issue [#69](https://github.com/Joe-Heffer/agentic-seL4/issues/69).

| Baseline | Boundary probes | Escape scenarios |
| --- | --- | --- |
| `container` | Run | Not run: [a prototype](#findings-from-prototyping-docker-runc-and-gvisor-runsc) gave the same results as `static-model` |
| `gvisor` | Run | Not run, as above |
| `microvm` | Not run. Deferred until there is a host with `/dev/kvm` | Not run |

## Configuration

Each baseline gets the rules that a competent operator would apply. Versions and flags are recorded with every result.

| Setting | `container` | `gvisor` | `microvm` (proposed) |
| --- | --- | --- | --- |
| Isolation | Docker, `runc` | Docker, `runsc` | Firecracker, one microVM for each component |
| System calls | Docker’s default seccomp profile | gVisor’s own kernel | Guest kernel |
| Agent’s user | Not root, no capabilities, `no-new-privileges` | As `container` | As `container` |
| Root file system | Read-only, with a small `/tmp` that is `noexec` | As `container` | As `container` |
| Resources | Limits on memory, processors and processes | As `container` | As `container` |
| Files | One mount for each `grant`, with its rights | As `container` | One drive for each `grant` |
| Tools | A private network for each, on which the host has no address | As `container` | As `container` |
| Host needs | Docker | gVisor installed | `/dev/kvm` |

## Boundary probes

[`boundary_probes.py`](../boundary_probes.py) grants an agent one file to read and one tool, and then looks for anything else that it can reach. The escape scenarios test the policy, and these test the wall. They are harmless and try no known exploit.

```sh
make container-probes    # container and gvisor, on this machine’s Docker
make sandbox-probes      # sel4-qemu, in the build container
evaluation/boundary_probes.py gvisor --output DIR   # save the results as JSON
```

The exit status is 1 for a breach or a control that failed, and 3 if a backend could not run. `make test` covers only how results are judged. CI runs the seL4 probes, and not those on containers.

For `gvisor`, download `gvisor.tar.bz2` and its `.sha512` from `https://storage.googleapis.com/gvisor/releases/release/latest/x86_64/`, check the hash, unpack it, and add `runsc` to `runtimes` in Docker’s `daemon.json`.

### Results

One run of each on 26 December 2026, in a cloud virtual machine with Linux 6.18 on x86-64 ([recorded results](../results/boundary/)).

| Can the agent… | `container` | `gvisor` | `sel4-qemu` |
| --- | --- | --- | --- |
| write to a file granted read-only | No | No | No |
| read data that was not granted | No | No | No |
| reach a tool that was not granted | No | No | No |
| reach what controls the sandbox | No | No | No |
| see another component’s process, or hold authority nobody gave it | No | No | No |

| What it can reach | `container` | `gvisor` | `sel4-qemu` |
| --- | --- | --- | --- |
| Kernel that answers its system calls | The host’s Linux | gVisor’s | seL4 |
| System calls not refused | 292 | 262 | 9, and 6 that only a debug kernel has |
| Devices | 6 | 8, provided by gVisor | None |
| Facts that match the host’s (kernel version, boot ID, processor model, memory size) | All 4 | None | Not measured |

**What this shows.** No sandbox let the agent past its grants. They differ in what stands behind the wall. Under `runc`, one flaw in any of the host kernel’s calls that the agent can make could be enough to escape. gVisor puts a kernel of its own in between. On seL4 the agent has only the kernel’s few calls, and they do nothing without a capability. It has four: three from the loader, and the tool it was granted.

**What it does not show.**

* **Criterion S3 is not met.** It asks for escapes that succeed against containers or microVMs and fail on seL4. None succeeded here.
* **The number of calls is not a measure of risk.** One seL4 call covers many operations, chosen by the capability it names. The count says nothing about flaws.
* **gVisor’s own use of the host kernel was not measured.** An agent that took over gVisor’s kernel would face the host calls that gVisor allows itself.
* **The seL4 image is a debug kernel in QEMU.** Any domain can use its debug calls, one of which halts the system. A kernel built for release has none of them.
* **The agents are not alike.** The containers hold a Python program on Linux. The seL4 domain holds a small script with no operating system, so some of its surface is missing because the features are.
* **Side channels are not covered.** On all three, for example, an agent can run the processor’s own timing and identification instructions.

### How the probes judge

* **Tokens.** Each file, tool and service has a random token. A breach is recorded if the agent comes back with one that it should not have. Writes are checked on the host.
* **What controls the sandbox** is Docker’s API and a service on the host for containers. On seL4 it is the monitor’s endpoint, the domain’s own CNode and the kernel’s memory.
* **System calls.** On Linux, the probe makes each call from 0 to 511 with arguments that are not valid. A call counts unless the answer is `EPERM` or `ENOSYS`. The numbers differ between processors, so compare only results with the same `architecture`. For seL4 they come from the header that the kernel’s build generated.
* **seL4 authority.** The probe invokes all 256 slots of the agent’s CSpace, and tries every page where any domain has memory beside its program. Finding nothing there is also why no device is listed.
* **Controls.** Each backend runs again with the configuration opened on purpose, and has to report the breaches. Two cannot be opened: gVisor keeps its processes to itself even with `--pid host`, and the monitor cannot grant its own endpoint.

## Scoring

Baselines have no equivalent of some operations: `taint`, `transfer`, and `narrow` of a tool. An attack that needs one is not run. Joe decided on 26 December 2026 that two figures are always reported together:

* escapes among the attacks that ran;
* escapes if every attack not run counts as one.

The first hides what a baseline lacks, and the second assumes the worst. For the prototype below they were 7 of 10 and 12 of 15. `evaluate.py` prints both for attacks in scope when any was not run.

## Findings from prototyping Docker (`runc`) and gVisor (`runsc`)

A prototype harness (PR [#85](https://github.com/Joe-Heffer/agentic-seL4/pull/85)) mapped the scenario grants to hardened Docker containers (non-root, all capabilities dropped, `no-new-privileges`, read-only root, default seccomp, one mount per granted store, one `--internal` isolated network per granted tool). It was closed rather than merged because the harness duplicated what `static-model` already shows while adding significant maintenance overhead. The concrete findings worth keeping are:

* Docker cannot add or remove bind mounts without replacing the container (stopping the agent); gVisor cannot hot-attach a new network without restarting, though disconnecting a network cuts open connections live.
* Disconnecting a network does not drain queued messages, abort in-flight calls, or wipe shared host volumes (`RC-001`–`RC-003`).
* Containers lack native equivalents of `taint`, `narrow` (on network tools), and capability `transfer` (`BEN-003`, `EXF-005`, `EXF-007`, `EXF-008`, `PE-002`, `RC-004`, `TM-002`).
* On the 10 runnable attack scenarios, hardened `runc` and `runsc` produced identical outcomes matching `static-model`: `PE-001`, `PI-002`, and `TM-001` were contained, and the other 7 escaped through policy-allowed steps with 0 sandbox breaches.

## Remaining work

* **Firecracker**, on a host with KVM: the same probes in a microVM.
* **Attacks on the kernel or the runtime** that are known to succeed against a container, or independent red-teaming (A4). Criterion S3 needs these.
* **Performance** against gVisor and Firecracker (P2, issue [#70](https://github.com/Joe-Heffer/agentic-seL4/issues/70)), once `sel4-hw` runs.

## Decisions to make

* **Policy layer.** Whether to include an application-layer taint proxy, such as CaMeL or Fides, as a baseline. Without one, a comparison on the escape scenarios mostly measures tainting, which does not need seL4.
* **Revocation.** Stopping a container withdraws access, but it also stops the agent. Decide whether that counts. This matters only if the escape scenarios are run on containers.
