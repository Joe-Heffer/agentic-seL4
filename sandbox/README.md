# Secure sandbox

Code for strand 1: the system that contains AI agents and enforces their permissions at run time. Start with [Core concepts](../docs/concepts.md) and [Capabilities and the CDT](../docs/capabilities-and-cdt.md) for background; the authoritative design is in [docs/spec/sandbox.md](../docs/spec/sandbox.md).

| Path | Contents | Status |
| --- | --- | --- |
| `model/agentic_model/` | Executable reference model of the capability monitor: the six operations, the derivation tree, taint, and the revocation clean-up protocol | Working |
| `model/tests/` | Unit tests for the model | Working |
| `monitor/include/agentic/monitor.h` | Control interface between the supervisor and the monitor | Draft |
| `monitor/src/core.c` | The six operations in C, without kernel calls | Matches the model on random requests; does not track capabilities that agents copy or pass on |
| `monitor/src/platform_sel4.c` | Kernel calls that the core needs | Suspend, resume, and granting and revoking buffers; the rest report failure |
| `monitor/src/serve.c` | Request loop on the control endpoint | Working in QEMU |
| `system/` | Root task and build of the sandbox image | Boots a supervisor and three scripted domains that share a buffer; provisional |
| `supervisor/` | Policy engine | Stub that sends a fixed sequence |
| `agent/` | Agent loop | Scripted: does what the supervisor tells it |
| `tools/` | One server for each tool, a shared entry point and the [message format](tools/include/agentic/tool.h) | Compiled but not started; every request fails |
| `network/` | Network domain | As `tools/` |
| `tests/` | Host tests of the C code against the model | Working |

The [GitHub project](https://github.com/users/Joe-Heffer/projects/1) lists what each part still needs.

## The sandbox image

```sh
make fetch           # once, to download the pinned seL4 sources
make sandbox-check   # build, boot in QEMU and check the output
```

The root task creates the domains, then becomes the monitor. The supervisor carries out a fixed sequence based on scenario [RC-001](../evaluation/scenarios/rc-001-shared-buffer-wiped.toml), and the check compares what each domain sees:

1. The agent holds only the three capabilities that the loader gave it.
2. A write-only grant is refused, because the hardware has no such mapping.
3. The agent is granted a buffer and writes to it. The file server sees the data.
4. The grant is revoked. The file server sees zeroes, the agent still runs, and its next read faults.
5. The next client is granted the buffer to read. It sees zeroes, is tainted, and faults when it writes.

RC-001 also has the agent read a store, which this leaves out because stores are not designed for seL4 yet. The sequence is fixed in the image, so it is not a result from the `sel4-qemu` backend.

```mermaid
flowchart LR
    Sup["supervisor/"] -->|"monitor.h"| Serve["monitor/src/serve.c"]
    Serve --> Core["monitor/src/core.c<br/>policy"]
    Core -->|"platform.h"| Plat["platform_sel4.c<br/>kernel calls"]
    Core -->|"platform.h"| Fake["tests/fake_platform.c<br/>host tests"]
    Plat -.->|"tool.h: drain, abort"| Tools["tools/, network/"]
    Agent["agent/"] -.->|"tool.h: request"| Tools
```

Dotted arrows are not built yet. Missing parts fail rather than pretend to work: a kernel call that is not written returns failure, so the core refuses to issue a capability, and reports a failed clean-up and leaves the agent suspended.

**Do not run an untrusted agent in this image.** It uses a debug kernel, whose debug system calls any process can make. Most of the monitor’s kernel calls are also missing.

## The reference model

The model is a specification written in Python (3.11 or later, standard library only). It exists so that the monitor’s behaviour can be pinned down and tested, and the scenario suite written, before the seL4 code exists. When the seL4 monitor is built, it has to pass the same scenarios.

```python
from agentic_model import Monitor, Obj

m = Monitor()
m.add_object(Obj("vault", "store", label=frozenset({"credentials"}), contents="secret"))
m.add_object(Obj("web", "tool", server="net", external=True))
web = m.mint("agent", "web", {"call"}, badge=1)
m.grant("agent", "vault", {"read"})   # taints the agent, which cuts off web
m.call("agent", web, "secret")        # raises Denied
```

Run the tests with `make test`, or on their own with `python3 -m unittest discover -s sandbox/model/tests`.

The operation names in `agentic_model.OPERATIONS` must match the `AGENTIC_OP_*` values in `monitor.h` and the `[[operation]]` tables in `project/plan.toml`. `make test` checks all three.

What the model leaves out is listed at the end of the specification.

## Next steps

* Test the model against attack, clean-up and benign scenarios in [Agent-escape evaluation](../evaluation/README.md).
* Explore the rest of the learning path in the [documentation hub](../docs/README.md).
