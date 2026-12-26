# Refinement to the C monitor

The start of `THM-11`: a proof that the monitor’s C code does what the abstract model says. It covers [`core.c`](../../sandbox/monitor/src/core.c), which makes every policy decision and contains no kernel calls.

`THM-11` stays `planned`. `make audit-proofs` and CI do not read these sessions, so nothing here counts as proved.

| Session | Contents |
| --- | --- |
| `Agentic_seL4_C_Core` | `Agentic_C_Plat.thy` describes the state behind [`platform.h`](../../sandbox/monitor/include/agentic/platform.h). `Agentic_C_Monitor.thy` reads `core.c` and abstracts it with [AutoCorres2](https://www.isa-afp.org/entries/AutoCorres2.html) |
| `Agentic_seL4_C_Base` (`base/`) | The abstracted code together with the model’s invariants, kept as a saved heap |
| `Agentic_seL4_Refinement` (`proof/`) | The state relation and the proofs about each C function |

`c-include/` has small versions of `stdint.h` and `stdbool.h`, because the C parser does not accept the GNU extensions in the system headers.

## Checking the proofs

```sh
ISABELLE_CACHE_DIR=$PWD/workspace/.isabelle make check-refinement
```

This needs Docker. The first run downloads the AFP release pinned in [`proofs/docker/Dockerfile`](../docker/Dockerfile) and builds AutoCorres2, which takes about ten minutes on four cores. The cache directory keeps the result. It must be writable by the container’s user.

## What a finished proof would say

The proof assumes that each function in `platform.h` does what `Agentic_C_Plat.thy` says. Those functions make the kernel calls and talk to tool servers, so they need a separate argument based on the seL4 proofs. It also assumes the sizes of C types on AArch64 as `c-include/stdint.h` gives them, with `L4V_ARCH=ARM64`. AutoCorres2 assumes 32-bit ARM if that is not set, and a build for the wrong size stops at `target_is_64_bit`.

Work is tracked in issue #30 and its sub-issues.
