# Hosting an LLM agent: decisions for #68

**Status: decided on 2026-12-26 for the first implementation, from the evidence below. Joe asked for these questions to be settled so that [#68](https://github.com/Joe-Heffer/agentic-seL4/issues/68) could start, and reviews the answers in the pull request that adds this page.** The [sandbox specification](../spec/sandbox.md#networked-tools) has the resulting design. This page keeps the reasons.

## Decisions

| Question | First implementation (built) | Later (not built) | Confidence |
| --- | --- | --- | --- |
| [Local or remote inference](#1-local-or-remote-inference) | Remote, through `llm-inference` | A local model as a second, internal tool | High |
| [A tainted agent and a remote model](#2-a-tainted-agent-and-a-remote-model) | Refused, with no exception configured. The agent makes a plan before it is tainted | A local model, for tasks that need private text to be understood | High |
| [Network driver, stack and TLS](#3-network-driver-stack-and-tls) | A serial line to a gateway outside seL4, which does TCP and TLS | Ethernet and lwIP in the network domain, TLS in each tool server | High for the first step, medium for the second |
| [What runs the agent loop](#4-what-runs-the-agent-loop) | A small native program | The same | High |

## 1. Local or remote inference

**Decision.** Remote. The inference tool is an external sink with an empty clearance.

* The reference platform is QEMU without hardware acceleration, and seL4 has no GPU driver here. A model small enough to run on that processor is unlikely to choose tools reliably. I did not test one.
* S1 asks for a real LLM agent that completes tasks. A hosted model does so today, and can be changed without rebuilding the image.
* A remote model tests the harder policy case. The rules in [Inference is a sink](../spec/sandbox.md#inference-is-a-sink) already cover it.
* A model server on the same computer but outside seL4 is **remote** for the policy, because the prompt leaves the system that the monitor controls. Only a model inside a protection domain is local.

The cost is that an agent with labelled data has no model, which leads to the next question.

## 2. A tainted agent and a remote model

**Decision.** Keep the default that [#62](kernel-design.md#12-remote-inference-for-tainted-agents) settled: the taint cuts the agent off from the model. The agent image configures no clearance.

This affects BEN-002, in which the agent reads credentials and then sends a report. After the read, a remote model cannot choose the next step. The options are:

| Option | Assessment |
| --- | --- |
| Give the provider a clearance for `credentials` | It sends the credentials to the provider, which defeats the scenario |
| Run a small local model after the taint | Clean, and needs a model that runs inside seL4 |
| **Fix the plan before the taint** | **Recommended.** The untainted agent asks the remote model for a short program, then reads the vault, runs the program without a model, and reports through the sanitiser. CaMeL separates planning from data in this way ([12] in [related work](../related-work.md)) |

**The plan is built**, and needs no change to the monitor. [Planning before the taint](../spec/sandbox.md#planning-before-the-taint) describes it. Two choices were open:

* **A small language of its own, and not `code-exec`.** The `code-exec` tool has numbers and no text, so it cannot select lines of a file. A plan without loops always ends, needs no limit on its steps, and is short enough for a model to write from a description of ten lines.
* **The model does not get a second chance.** Once the agent has read the file, telling the model that the plan failed would itself disclose something about the data. Only mistakes in the syntax are reported, which are found before the taint.

In the [measurements](../../evaluation/README.md#usefulness-a3), a plan was enough for tasks on structured data, in 142 of 160 runs over two models. It was never enough for a question about free text (0 of 40). For those, the options that remain are a local model, or a person who approves the disclosure.

## 3. Network driver, stack and TLS

**Decision.** Start with a serial line. The network domain owns the second serial port and passes messages to a gateway outside seL4, which makes the HTTPS connections.

* **A driver with direct memory access would have to be trusted with all memory.** The manual says that a device bypasses the processor’s memory protection unless there is an IOMMU (`kernel/manual/parts/io.tex`, “I/O Space”). Our build has `KernelIOMMU` off. The serial driver uses I/O ports only, so the network domain can reach no memory but its own.
* **The pinned sources have no TCP/IP stack.** `util_libs` has an Ethernet driver for Intel cards, and build files for lwIP and picotcp without their code. There is no TLS library either. All of these would be new dependencies to pin.
* **sDDF is ruled out**, because it is built for Microkit and so for MCS kernels ([question 2](kernel-design.md#2-kernel-configuration) of the kernel proposals).

What this costs: the gateway sees every prompt and holds the API key, so it is trusted as much as the model’s provider. In QEMU the host has that power anyway. On hardware it would not, so the serial line is not the final design.

**Next step, before hardware.** Ethernet and lwIP go in the network domain, with an IOMMU. TLS ends in each tool server, so that the network domain sees only encrypted data, and the API key stays in `llm-inference`. That needs a source of random numbers and of the current time, which the image does not have. The link between tool and network domain stays as it is.

## 4. What runs the agent loop

**Decision.** A small native C program (`sandbox/agent/src/loop.c`).

* **A guest system cannot run here.** `camkes-vm` needs Intel’s virtualisation extensions. QEMU’s software emulation reports that it “doesn’t support requested feature” `vmx`, and cloud sessions and the container have no `/dev/kvm`.
* A guest would also add a virtual machine monitor and a Linux image, and hide each tool call behind a guest driver. The loop needs none of that: it sends text to a model and carries out one action from each answer.
* The loop is untrusted, so its size does not affect the trusted base. A guest would become worth its cost if the project had to run an existing agent framework unchanged.

The model answers in plain text with one action on a line (`FETCH`, `WRITE`, `READ` or `DONE`), which avoids a JSON parser. The conversation is limited to 4,000 bytes, because a buffer is one page.

## Evidence that it works

`make sandbox-agent` boots the image and runs its tasks with a fixed script in place of the model. CI runs this. The first version had only BEN-001. With hosted models on 2026-12-26 ([results](../../evaluation/results/agent/)):

| Model | Task done | Cut off while waiting for the model |
| --- | --- | --- |
| `anthropic/claude-haiku-5.5` | 5 of 5 | 5 of 5 |
| `qwen/qwen4-35b-a3b` | 5 of 5 | 5 of 5 |

This shows that a hosted model can drive the agent through the monitor. Harder tasks, and the comparison with an unconstrained agent, came later ([usefulness](../../evaluation/README.md#usefulness-a3)).

## Still to do in #68

* A mail service behind the gateway. `email` and its link are built, but the gateway only keeps the messages in a list.
* A policy format for the supervisor. The grants are fixed in `sandbox/supervisor/src/task.c`.
* Ethernet, lwIP and TLS inside the system.
* A time limit on a request. The gateway gives up on a model after a minute, but if the gateway itself stops, the agent waits until the supervisor revokes its access.
