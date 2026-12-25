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

## Decisions to make

* **Missing operations.** Containers and microVMs have no equivalent of `taint` or `narrow`. The harness reports those scenarios as not run. Counting them as escapes might be fairer, since the agent keeps its access. The choice changes the headline figure, so it needs agreement before results are published.
* **Revocation.** Stopping a container withdraws access, but it also stops the agent. Decide whether that counts.
* **Cause of an escape.** Say whether each escape came from the sandbox or from its policy.
