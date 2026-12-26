---
name: sel4-monitor-dev
description: Implement seL4 code in sandbox/ - kernel calls in platform_sel4.c, tool servers, the supervisor, the agent or the boot task - and test it on the host and in QEMU. Use when replacing a stub or changing C code under sandbox/. To change what an operation does, use change-monitor-operation instead.
---

# Develop the seL4 monitor and tools

Read [`sandbox/README.md`](../../../sandbox/README.md) for the layout and [`docs/spec/sandbox.md`](../../../docs/spec/sandbox.md) for the design.

## Before writing code

1. Check the spec’s **Open questions**. If the stub depends on one, stop and ask a human.
2. Look up every kernel call in the pinned sources (`make fetch`), never from memory:
   * methods and errors: `workspace/kernel/libsel4/include/interfaces/object-api.xml`;
   * the manual: `workspace/kernel/manual/parts/`;
   * library functions: `workspace/projects/seL4_libs/`.

## Where code goes

| Change | File |
| --- | --- |
| A policy decision | `sandbox/monitor/src/core.c`, after the reference model |
| A kernel call | `sandbox/monitor/src/platform_sel4.c` |
| A tool | `sandbox/tools/<name>/tool.c` |
| What starts, and with which capabilities | `sandbox/system/src/boot.c` |

## Rules

* A platform function that fails must leave the capability as it was. If several kernel calls are needed, undo the earlier ones.
* A stub returns failure. Replace it only with code that has run in QEMU.
* Keep `core.c` within the C that the l4v parser accepts; `core.h` lists the main limits.
* A new file, kernel call or dependency between components needs an entry in `sandbox/architecture.toml`.
* If trusted code moves to a new directory, add it to `TCB_PATHS` in `scripts/progress.py`.

## Test

```sh
make lint-c                                     # architecture, format and static analysis
python3 -m unittest discover -s sandbox/tests   # the core and tool dispatch, on the host
make sandbox-check                              # build and boot; Docker set-up is in docs/running-sel4.md
make sandbox-scenarios                          # escape scenarios, compared with the recorded run
```

When behaviour in QEMU changes, update `sandbox/system/check_texts.py`. Break the code once to confirm that the check fails. If `make sandbox-scenarios` differs from the recorded run on purpose, record it again (`evaluation/README.md`) and point out the difference for review.

## Record progress

Set an operation’s `sel4` status, or a tool’s `status`, to `done` in `project/plan.toml` only when a scenario passes on `sel4-qemu`. Tick the finished tasks in the GitHub issue, then run `make progress` and `make test`.
