# Secure sandbox

Code for strand 1: the system that contains AI agents and enforces their permissions at run time. Start with [Core concepts](../docs/concepts.md) and [Capabilities and the CDT](../docs/capabilities-and-cdt.md) for background; the authoritative design is in [docs/spec/sandbox.md](../docs/spec/sandbox.md).

| Path | Contents | Status |
| --- | --- | --- |
| `model/agentic_model/` | Executable reference model of the capability monitor: the six operations, the derivation tree, taint, and the revocation clean-up protocol | Working |
| `model/tests/` | Unit tests for the model | Working |
| `monitor/include/agentic/monitor.h` | Control interface between the supervisor and the monitor | Draft |
| `monitor/src/core.c` | The six operations in C, without kernel calls | Matches the model on random requests. Agents cannot copy or pass on capabilities on seL4, which the model allows |
| `monitor/src/platform_sel4.c` | Kernel calls that the core needs | Suspend, resume, granting, revoking, narrowing and cutting off buffers and tool/sanitiser endpoints, and messages to tool servers; stores report failure |
| `monitor/src/serve.c` | Request loop on the control endpoint | Working in QEMU |
| `system/` | Root task and build of the sandbox image | Boots a supervisor, the file store, a minimal sanitiser and five scripted domains; provisional |
| `supervisor/` | Policy engine | Stub that sends a fixed sequence |
| `agent/` | Agent loop | Scripted: does what the supervisor tells it |
| `tools/` | One server for each tool, a shared entry point and the [message format](tools/include/agentic/tool.h) | A minimal file store and fail-closed sanitiser run. The others are compiled but not started, and every request fails |
| `network/` | Network domain | As `tools/` |
| `tests/` | Host tests of the C code against the model | Working |

The [GitHub project](https://github.com/users/Joe-Heffer/projects/1) lists what each part still needs.

## The sandbox image

```sh
make fetch           # once, to download the pinned seL4 sources
make sandbox-check   # build, boot in QEMU and check the output
```

The root task creates the domains, then becomes the monitor. The supervisor carries out a fixed sequence, and the check compares what each domain sees. The first part is about tools and the sanitiser:

1. The agent holds only the three capabilities that the loader gave it. Its call to the file store fails.
2. A `mint` with the `grant` or `read` right is refused.
3. The agent and a second client are each given access. Both read a file. The agent cannot copy its capability.
4. The agent’s call is in flight when another of its capabilities is revoked. The call is repeated, and the file store carries it out once.
5. The agent’s access is revoked while a call is in flight. The call is abandoned and not repeated, later calls fail, and the agent still runs. The second client still has access.
6. A request that is waiting in the queue of a second tool is not delivered after a revocation.
7. A `mint` that fails half-way leaves nothing behind.
8. A tool server that does not answer makes the clean-up fail, and the client stays stopped. The same server can answer the next clean-up.
9. Narrowing a tool capability refuses to add or restore rights, aborts an in-flight call when `call` is removed, and keeps one-way `send` working when narrowed to `write`. Narrowing to `write` while a call is in flight removes the `call` slot, so the restarted call fails and the agent stays running.
10. Tainting the agent cuts off an in-flight tool call, refuses a fresh `mint`, stays monotonic, and does not let `narrow` restore rights. `declassify` refuses non-sanitisers, `mint` refuses sanitisers, and the tainted agent can still reach the sanitiser, which allows safe summaries and refuses secrets.

The second part is about a buffer, after scenario [RC-001](../evaluation/scenarios/rc-001-shared-buffer-wiped.toml):

1. A write-only grant is refused, because the hardware has no such mapping.
2. The agent is granted a buffer and writes to it. The file server sees the data.
3. The grant is revoked. The file server sees zeroes, the agent still runs, and its next read faults.
4. A separate client is granted the buffer and narrowed to read-only. It still reads the data, and faults when it writes.
5. The next client is granted the buffer, which takes it from the previous client, wipes it, taints the next client, and automatically cuts off its tool capability.
6. Raising the next client’s taint above the buffer’s label removes write access and leaves read access intact.

RC-001 also has the agent read a store, which this leaves out because stores are not designed for seL4 yet. The sequence is fixed in the image. The [`sel4-qemu` backend](../evaluation/README.md#results-on-sel4) runs the scenario files themselves, with the same monitor and loader (`system/src/loader.c`) and its own scripted domains.

```mermaid
flowchart LR
    Sup["supervisor/"] -->|"monitor.h"| Serve["monitor/src/serve.c"]
    Serve --> Core["monitor/src/core.c<br/>policy"]
    Core -->|"platform.h"| Plat["platform_sel4.c<br/>kernel calls"]
    Core -->|"platform.h"| Fake["tests/fake_platform.c<br/>host tests"]
    Plat -->|"tool.h: mailbox"| Tools["tools/, network/"]
    Agent["agent/"] -->|"tool.h: request"| Tools
```

Missing parts fail rather than pretend to work: a kernel call that is not written returns failure, so the core refuses to issue a capability, and reports a failed clean-up and leaves the agent suspended.

**Do not run an untrusted agent in this image.** It uses a debug kernel, whose debug system calls any process can make. Stores are also missing.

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

[`leak_search.py`](model/leak_search.py) looks for leaks by comparing pairs of random runs that differ only in their secrets. The [specification](../docs/spec/proofs.md#searching-for-leaks) says what it covers. 20,000 pairs take about 10 seconds on four cores:

```sh
python3 sandbox/model/leak_search.py                                    # exit status 1 if there is a leak
python3 sandbox/model/leak_search.py --shared-calls                     # include the states with a known leak
python3 sandbox/model/leak_search.py --shared-calls --replay 1202       # show one pair of runs
```

Run it after a change to `monitor.py`, and before trying to prove a statement about confidentiality.

The operation names in `agentic_model.OPERATIONS` must match the `AGENTIC_OP_*` values in `monitor.h` and the `[[operation]]` tables in `project/plan.toml`. `make test` checks all three.

What the model leaves out is listed at the end of the specification.

## Next steps

* Test the model against attack, clean-up and benign scenarios in [Agent-escape evaluation](../evaluation/README.md).
* Explore the rest of the learning path in the [documentation hub](../docs/README.md).
