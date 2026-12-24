---
name: sel4-monitor-dev
description: Implement the seL4 C capability monitor and tool protection domains against docs/spec/sandbox.md and monitor.h. Use when writing C monitor operations, revocation clean-up, or tool protection domains on seL4.
---

# seL4 capability monitor development

Workflow for implementing the C capability monitor (`F1`) and isolated tool protection domains (`F2`) against `docs/spec/sandbox.md` and `sandbox/monitor/include/agentic/monitor.h`.

## Core rules

* **Verify every seL4 API call against a primary source.** Never rely on memory for invocation names, argument order, rights masks, or error codes. Check the seL4 reference manual and the pinned kernel/libsel4 sources in `workspace/` (fetched with `make fetch`).
* **Keep the TCB small (metric P3).** Keep the monitor, sanitiser, and loader minimal and free of unnecessary abstractions. Any new trusted directory must be added to `TCB_PATHS` in `scripts/progress.py`. Tool servers stay outside the containment TCB and are reached only via monitor-issued capabilities.
* **Preserve the `monitor.h` contract.** Operation labels (`AGENTIC_OP_*`), rights (`AGENTIC_RIGHT_*`), and status codes (`AGENTIC_OK` .. `AGENTIC_CLEANUP_FAILED`) must stay in sync with `sandbox/model/agentic_model`.

## CSpace, badges and operation mapping

* **Derivation tree:** the monitor holds the original capability to every agent-facing object and a CNode capability to each agent's CSpace. Issue every agent capability from a per-grant intermediate copy in the monitor's CSpace so revoking that intermediate removes the agent's copy and all its descendants (invariant `I2`).
* **Badge allocation:** assign every client of a tool endpoint a distinct badge (invariant `I3`); return `AGENTIC_BADGE_IN_USE` on collision.
* **Expected seL4 mapping** (confirm every call against `workspace/` sources):
  * `grant`: `seL4_CNode_Copy` from the monitor's intermediate copy with the rights mask; map the frame into the holder's VSpace for buffers; taint holder immediately on `read`.
  * `mint`: `seL4_CNode_Mint` on the tool endpoint with a unique badge; refuse if the holder's taint is not admitted.
  * `narrow`: produce a reduced copy from the intermediate, revoke/delete the old slot, move into place, and run clean-up for removed rights (see open question below).
  * `revoke`: run the six-step clean-up protocol below.
  * `taint`: bitwise-OR into the holder's `agentic_label_t`, then revoke every `write`/`call` capability to objects that no longer admit the taint.
  * `declassify`: `seL4_CNode_Mint` a badged `call` capability to the sanitiser endpoint.

## Six-step revocation clean-up order

Run this exact sequence on every `revoke`, `narrow`, and taint-triggered cut-off:

1. **Suspend** every thread in every affected domain (`seL4_TCB_Suspend`).
2. **Revoke and delete** the monitor's intermediate slot (deleting a mapped frame capability also unmaps it).
3. **Wipe buffers** once unmapped from all clients, zeroing contents and resetting labels.
4. **Drain queues** by instructing each affected tool server to drop queued messages for the revoked badge and waiting for acknowledgement.
5. **Abort in-flight calls** so affected servers abandon calls from the revoked badge without replying.
6. **Resume** the suspended threads.

**Failure handling:** if any step fails, **leave the affected agent suspended** and return `AGENTIC_CLEANUP_FAILED`. Never resume a domain in an unknown state.

## Unresolved design questions (do not guess)

Raise these with a human before committing to an implementation choice:

* Whether Microkit (or its roadmap) supports the dynamic capability management this design needs.
* How `narrow` maps cleanly to seL4 kernel calls (reduced copy, revoke/delete, move, and atomic replacement).
* How reply objects behave under the MCS kernel when aborting in-flight calls.

## Build and verify

* Confirm `monitor.h` compiles cleanly with C11 strict warnings and run the fast suite:

```sh
cc -std=c11 -Wall -Wextra -Werror -fsyntax-only -x c sandbox/monitor/include/agentic/monitor.h
make test
```

* Build and boot under QEMU (inside the `trustworthysystems/camkes` container unless `SEL4_NATIVE=1`), and drive the implementation with the same scenarios in `evaluation/scenarios/` as the reference model (`evaluation/evaluate.py --from-json <sel4.json> --target-backend sel4-qemu --check-gates`).
* When an operation or tool reaches `done` on `sel4-qemu`, update `project/plan.toml` and run `make progress`.
