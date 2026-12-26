# Secure sandbox

Code for strand 1: the system that contains AI agents and enforces their permissions at run time. Start with [Core concepts](../docs/concepts.md) and [Capabilities and the CDT](../docs/capabilities-and-cdt.md) for background; the authoritative design is in [docs/spec/sandbox.md](../docs/spec/sandbox.md).

| Path | Contents | Status |
| --- | --- | --- |
| `model/agentic_model/` | Executable reference model of the capability monitor: the six operations, the derivation tree, taint, and the revocation clean-up protocol | Working |
| `model/tests/` | Unit tests for the model | Working |
| `monitor/include/agentic/monitor.h` | Control interface between the supervisor and the monitor | Draft |
| `monitor/src/core.c` | The six operations in C, without kernel calls | Matches the model on random requests. Agents cannot copy or pass on capabilities on seL4, which the model allows |
| `monitor/src/platform_sel4.c` | Kernel calls that the core needs | Suspend, resume, granting, revoking, narrowing and cutting off buffers, persistent stores and tool/sanitiser endpoints, and messages to tool servers |
| `monitor/src/serve.c` | Request loop on the control endpoint | Working in QEMU |
| `system/` | Root task and build of the sandbox image | Boots a supervisor, the four local tool servers (`file-store`, `sanitiser`, `credential-store`, `code-exec`), two persistent stores, and seven scripted domains; provisional |
| `supervisor/` | Policy engine | Stubs that send a fixed sequence, one for each image |
| `agent/` | Agent loop | `main.c` is scripted and does what the supervisor tells it. `loop.c` and `task.c` let a language model choose the actions |
| `tools/` | One server for each tool, a shared entry point and the [message format](tools/include/agentic/tool.h) | `file-store`, `sanitiser`, `credential-store` and `code-exec` run in QEMU, and so do `llm-inference`, `web-fetch` and `email` in the agent image and the scenarios |
| `network/` | Network domain, and the part that the networked tools share (`remote.c`) | A serial line to a gateway outside seL4. No Ethernet, TCP/IP or TLS yet |
| [`architecture.toml`](architecture.toml) | Components of the C code, and what each may use | [Checked](#code-checks) |
| `tests/` | Host tests of the C code: against the model, and [under attack](#attacking-the-c-code) | Working |

The [GitHub project](https://github.com/users/Joe-Heffer/projects/1) lists what each part still needs.

## Code checks

```sh
make lint-c   # needs GCC and pre-commit
```

This checks the C code here and in `evaluation/sel4/`. The results do not depend on a model or on a person’s judgement, and every tool version except GCC’s is pinned.

| Check | Covers | What it finds |
| --- | --- | --- |
| [`scripts/check_c.py`](../scripts/check_c.py) | All of the C code | Breaches of [`architecture.toml`](architecture.toml), listed below |
| `scripts/check_c.py --compile` | Code that builds without seL4 | Compiler warnings, problems that GCC’s analyser finds, references to functions that the component may not use, and state in the monitor’s core |
| clang-format | All of the C code | Differences from [`.clang-format`](../.clang-format) |
| clang-tidy | Code that builds without seL4 | The checks in [`.clang-tidy`](../.clang-tidy) |

`make test` runs the first two, and Git hooks run all but the second on the files in a commit. The seL4 build compiles everything with the flags in [`warnings.txt`](warnings.txt), so `make sandbox-check` finds warnings in the code that calls the kernel.

`architecture.toml` gives each file one component, and says what the component may use. `check_c.py` reports:

* **Layering**: a header from a component that is not listed, and components that depend on each other. A tool cannot include the monitor’s internals.
* **Kernel calls**: a call that is not listed. The core and the tools make none, and each call that the monitor makes is listed by name.
* **Ignored results**: a call that returns an error or a `bool`, used as a statement. Cast it to `void`, and give the reason, if ignoring it is safe.
* **The l4v subset**: anything in the core that `core.h` rules out, or a loop without a condition that ends it.
* **Size**: a function over the limits on length, branches, nesting or parameters. `python3 scripts/check_c.py --metrics` lists them all.
* **Recursion**, except in the `code-exec` interpreter, which limits its own depth.
* **The trusted base**: trusted components that metric P3 does not count, and the reverse.
* Banned functions, wrong include guards, a `TODO` without an issue, comments that silence a check, declarations without a definition, and entries in `architecture.toml` that nothing needs.

The checker reads the code as tokens and does not expand macros, so a macro can hide a call from it. It does not follow what a value means, and it proves nothing about behaviour.

## The sandbox image

```sh
make fetch           # once, to download the pinned seL4 sources
make sandbox-check   # build, boot in QEMU and check the output
```

The root task creates the domains, then becomes the monitor. The supervisor carries out a fixed sequence, and the check compares what each domain sees. The first part is about tools, stores and the sanitiser:

1. The agent holds only the three capabilities that the loader gave it. Its call to the file store fails.
2. A `mint` with the `grant` or `read` right is refused.
3. The agent and a second client are each given access. Both read a file. The agent cannot copy its capability.
4. The agent’s call is in flight when another of its capabilities is revoked. The call is repeated, and the file store carries it out once.
5. The agent’s access is revoked while a call is in flight. The call is abandoned and not repeated, later calls fail, and the agent still runs. The second client still has access.
6. A request that is waiting in the queue of a second tool is not delivered after a revocation. A capability that the agent sends along with a request does not arrive.
7. A `mint` that fails half-way leaves nothing behind, in the monitor or in the client’s `call` slot.
8. A tool server that does not answer makes the clean-up fail, and the client stays stopped. The same server can answer the next clean-up.
9. `file-store` transfers workspace files through separate per-client buffers; revoking one client’s buffer wipes it while leaving the other client’s buffer intact.
10. `code-exec` runs a bounded imperative program in its own domain, refuses an infinite loop via step fuel, aborts an in-flight call on revocation, and wipes its input/output buffer on revoke. Four more clients then hold 28 capabilities to it, each with a call in flight:
    * Revoking one capability stops that client’s call. The other three calls stay in flight.
    * Revoking a capability that the client’s call does not use leaves the call in flight.
    * One `taint` takes six capabilities from a client and stops its call. The two clients that are left get their answers.
    * Before this, the four have requests queued at the idle tool. Revoking one client’s capability drops its request only.
11. `credential-store` writes labelled secrets only to its `LABEL_CREDENTIALS` per-client buffer (never in reply registers); granting that buffer taints the client and automatically cuts off `code-exec`, and revoking aborts held calls and faults later reads. What a client can learn about other clients’ calls also comes only through a labelled buffer.
12. Persistent stores (`AGENTIC_KIND_STORE`) refuse write-only grants, allow concurrent readers without eviction or wipe on revoke, support narrowing and taint cut-off (keeping read), and fault after revocation while keeping contents.
13. Narrowing a tool capability refuses to add or restore rights, aborts an in-flight call when `call` is removed, and keeps one-way `send` working when narrowed to `write`. Narrowing to `write` while a call is in flight removes the `call` slot, so the restarted call fails and the agent stays running. An agent that calls through its `send` slot instead stops itself until the capability is revoked.
14. Tainting the agent cuts off an in-flight tool call, refuses a fresh `mint`, stays monotonic, and does not let `narrow` restore rights. `declassify` refuses non-sanitisers, `mint` refuses sanitisers, and the tainted agent can still reach the sanitiser, which copies text once from the shared buffer, forwards safe summaries to the sink page, refuses secret patterns without touching the sink, and tracks per-badge message quota.

The second part is about a buffer, after scenario [RC-001](../evaluation/scenarios/rc-001-shared-buffer-wiped.toml):

1. A write-only grant is refused, because the hardware has no such mapping.
2. The agent is granted a buffer and writes to it. The file server sees the data.
3. The grant is revoked. The file server sees zeroes, the agent still runs, and its next read faults.
4. A separate client is granted the buffer and narrowed to read-only. It still reads the data, and faults when it writes.
5. The next client is granted the buffer, which takes it from the previous client, wipes it, taints the next client, and automatically cuts off its tool capability.
6. Raising the next client’s taint above the buffer’s label removes write access and leaves read access intact.

The same image runs on AArch64, on QEMU’s Raspberry Pi 4, with `SEL4_PLAT=bcm2711 make sandbox-check` ([details](../docs/running-sel4.md#on-aarch64)). The code that differs is in [`arch.h`](monitor/include/agentic/arch.h) (mapping pages), [`uart.h`](system/include/agentic/uart.h) (the serial port) and `loader.c` (handing out the serial port).

The sequence is fixed in the image. The [`sel4-qemu` backend](../evaluation/README.md#results-on-sel4) runs the scenario files themselves, with the same monitor and loader (`system/src/loader.c`), the project’s own tools, and its own scripted domains and other tools.

## The agent image

`make sandbox-agent` builds a second image with the same monitor and loader, in which a language model chooses what the agent does ([decisions](../docs/proposals/agent-hosting.md)). It runs [`evaluation/run_agent.py`](../evaluation/run_agent.py), which boots the image in QEMU and plays the gateway at the other end of its serial line.

1. The supervisor gives the agent the model, the web, a workspace and the sanitiser.
2. If the task sends email, the supervisor gives the agent the email tool too.
3. The agent works on one of the [tasks](../evaluation/README.md#usefulness-a3). One image serves them all: the harness writes the prompt and the files into a copy of it (`struct task_setup` in [`task.h`](system/include/agentic/task.h)).
4. If the task needs the private file, the agent first gets a plan from the model. The supervisor then gives it the file, and the agent [carries out the plan](../docs/spec/sandbox.md#planning-before-the-taint) and reports through the sanitiser. Calls to the model, the web and email are refused from then on.
5. For any other task, the agent asks the model once more at the end, and the gateway holds back the answer. The supervisor gives the agent the vault. The waiting call ends with an error from the kernel, and calls to the web and email are refused too.

The harness can also turn the policy off. The same image then has no labels and no sanitiser, which gives the unconstrained agent for metric A3.

```sh
make sandbox-agent                                                  # a fixed script as the model
make sandbox-agent ARGS="--model qwen/qwen4-35b-a3b --runs 5"       # a hosted model
```

A hosted model needs `OPENROUTER_API_KEY`, or a proxy that adds the key. The key is used by the gateway and never enters the image. The web pages are test data in the [task files](../evaluation/tasks), and the gateway keeps emails in a list, so no test contacts an outside site or sends anyone a message.

## Structure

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

**Do not run an untrusted agent in either image.** They use a debug kernel, whose debug system calls any process can make.

## Attacking the C code

`tests/test_attacks.py` attacks the monitor core and the tool servers, as part of `make test`:

* **Random attacks.** Two hostile clients use the four local tool servers through the access that the core gives them, and pass on everything they learn. Each step checks who reached which buffer, where the credential went, what the sanitiser sent, and that no call outlived its capability.
* **Malformed input.** `tests/fuzz_tools.c` sends each of the seven servers random requests, texts and network answers, compiled with the address and undefined-behaviour sanitisers.
* **A weakness that these attacks found**, now closed: [a client that loses a buffer is cut off from its server](../docs/spec/sandbox.md#a-lost-buffer-ends-access-to-its-server). The random attacks include supervisors that forget to revoke the tool first.

Python stands in for the kernel, so these say nothing about `platform_sel4.c`. For a longer search:

```sh
python3 sandbox/tests/test_attacks.py --runs 1000 --seed 1    # about 30 seconds
```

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
python3 sandbox/model/leak_search.py                  # exit status 1 if there is a leak
python3 sandbox/model/leak_search.py --replay 7       # show one pair of runs
```

Run it after a change to `monitor.py`, and before trying to prove a statement about confidentiality.

The operation names in `agentic_model.OPERATIONS` must match the `AGENTIC_OP_*` values in `monitor.h` and the `[[operation]]` tables in `project/plan.toml`. `make test` checks all three.

What the model leaves out is listed at the end of the specification.

## Next steps

* Test the model against attack, clean-up and benign scenarios in [Agent-escape evaluation](../evaluation/README.md).
* Explore the rest of the learning path in the [documentation hub](../docs/README.md).
