# Refinement to the C monitor

The start of `THM-11`: a proof that the monitor’s C code does what the abstract model says. It covers [`core.c`](../../sandbox/monitor/src/core.c), which makes every policy decision and contains no kernel calls.

**Nothing here has been checked by Isabelle.** No command builds this session, and `make audit-proofs` does not read it. `THM-11` stays `planned`.

| File | Contents |
| --- | --- |
| `Agentic_C_Monitor.thy` | Reads `core.c` with the l4v C parser and abstracts it with [AutoCorres](https://github.com/seL4/l4v/tree/master/tools/autocorres). Lists the steps that follow |
| `ROOT` | The session, built on AutoCorres |

## What a finished proof would say

The proof would assume that each function in [`platform.h`](../../sandbox/monitor/include/agentic/platform.h) does what its comment says. Those functions make the kernel calls and talk to tool servers, so they need a separate argument based on the seL4 proofs. The proof would also cover only the kernel configurations that l4v supports, and that choice is still open (issue #62).

## Next steps

1. Build AutoCorres from the pinned l4v sources in a container, and find out whether `core.c` parses. It avoids what the [C parser’s documentation](https://github.com/seL4/l4v/tree/master/tools/c-parser#supported-c-subset) rules out, but that has not been tried.
2. Decide how the [two abstract models](../theories/skeleton/README.md#known-gap) fit together. Until then, no implementation can meet both.
3. Prove the operations, starting with `taint`.

Work is tracked in issue #30.
