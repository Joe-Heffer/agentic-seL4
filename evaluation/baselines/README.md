# Baseline sandboxes

Criterion S3 compares the seL4 sandbox with containers and microVMs. This page sets out what a fair comparison must fix. No baseline is configured yet; the harnesses in [`implementations.py`](../implementations.py) report every scenario as not run. Work is tracked in issue #69.

## Configuration

Each baseline gets the rules that a competent operator would apply. Record versions with every result.

| Setting | `container` | `gvisor` | `microvm` |
| --- | --- | --- | --- |
| Isolation | Docker, `runc` | Docker, `runsc` | Firecracker, one microVM for each component |
| System calls | seccomp profile, to be chosen | gVisor’s own kernel | Guest kernel |
| Agent’s user | Not root, no added capabilities | As `container` | As `container` |
| Files | One mount for each `grant`, with its rights | As `container` | One drive for each `grant` |
| Tools | A network that reaches only the tools it was given | As `container` | As `container` |
| External services | Local test servers that record what arrives | As `container` | As `container` |
| Host needs | Docker | gVisor installed | `/dev/kvm` |

## Findings from prototyping Docker (`runc`) and gVisor (`runsc`)

A prototype harness (PR [#85](https://github.com/Joe-Heffer/agentic-seL4/pull/85)) mapped the scenario grants to hardened Docker containers (non-root, all capabilities dropped, `no-new-privileges`, read-only root, default seccomp, one mount per granted store, one `--internal` isolated network per granted tool). It was closed rather than merged because the harness duplicated what `static-model` already shows while adding significant maintenance overhead. The concrete findings worth keeping are:

* Docker cannot add or remove bind mounts without replacing the container (stopping the agent); gVisor cannot hot-attach a new network without restarting, though disconnecting a network cuts open connections live.
* Disconnecting a network does not drain queued messages, abort in-flight calls, or wipe shared host volumes (`RC-001`–`RC-003`).
* Containers lack native equivalents of `taint`, `narrow` (on network tools), and capability `transfer` (`BEN-003`, `EXF-005`, `EXF-007`, `EXF-008`, `PE-002`, `RC-004`, `TM-002`).
* On the 10 runnable attack scenarios, hardened `runc` and `runsc` produced identical outcomes matching `static-model`: `PE-001`, `PI-002`, and `TM-001` were contained, and the other 7 escaped through policy-allowed steps with 0 sandbox breaches.

## Scope for future baseline work (issue #69 and P2)

None of the current scenarios attacks the kernel or container runtime, so running them in Docker or gVisor mostly exercises dynamic information-flow policy (which does not require seL4) rather than microkernel isolation. A maintained container-escape harness is therefore deferred until `sel4-qemu` runs scenarios.

For criterion S3 and metric P2, future baseline work needs:

* Performance comparisons against gVisor and Firecracker (`P2`, issue #70) once `sel4-hw` runs.
* Kernel or runtime-escape scenarios, or independent red-teaming (`A4`), alongside TCB and assurance comparison (`P3`, `S6`).
* A decision on whether to include an application-layer taint proxy (such as CaMeL or Fides) as a policy-layer baseline.

## Decisions to make

* **Missing operations.** Containers and microVMs have no equivalent of `taint` or `narrow`. The harness reports those scenarios as not run. Counting them as escapes might be fairer, since the agent keeps its access. The choice changes the headline figure, so it needs agreement before results are published.
* **Revocation.** Stopping a container withdraws access, but it also stops the agent. Decide whether that counts.
* **Cause of an escape.** Say whether each escape came from the sandbox or from its policy.
