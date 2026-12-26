# Refinement to the C monitor

The start of `THM-11`: a proof that the monitor’s C code does what the abstract model says. It covers [`core.c`](../../sandbox/monitor/src/core.c), which makes every policy decision and contains no kernel calls.

`THM-11` stays `planned`. CI builds these sessions, but `make audit-proofs` does not read them, so nothing here counts as proved.

| Session | Contents |
| --- | --- |
| `Agentic_seL4_C_Core` | `Agentic_C_Plat.thy` describes the state behind [`platform.h`](../../sandbox/monitor/include/agentic/platform.h). `Agentic_C_Monitor.thy` reads `core.c` and abstracts it with [AutoCorres2](https://www.isa-afp.org/entries/AutoCorres2.html) |
| `Agentic_seL4_C_Base` (`base/`) | The abstracted code together with the model’s invariants, kept as a saved heap |
| `Agentic_seL4_Refinement` (`proof/`) | The state relation and the proofs about each C function |

The theories in `proof/` build on each other in this order:

| Theory | Contents |
| --- | --- |
| `Agentic_C_Pointers.thy` | Where each domain, object and capability sits inside the monitor |
| `Agentic_C_Encoding.thy` | How C words stand for rights, labels and kinds |
| `Agentic_C_Relation.thy` | The relation between the C state and the abstract state |
| `Agentic_C_Frames.thy` | What a write to one field leaves unchanged |
| `Agentic_C_Helpers.thy` | Specifications of the platform calls and of `core.c`’s helpers up to `issue` |
| `Agentic_C_Cleanup.thy` | What `unmap`, `leave_server`, `clean_up` and the functions they call do to the C state when every platform call succeeds. The match with the abstract model is [not proved](#the-order-of-clean-up) |

`c-include/` has small versions of `stdint.h` and `stdbool.h`, because the C parser does not accept the GNU extensions in the system headers.

## Checking the proofs

```sh
mkdir -p workspace/.isabelle && chmod 0777 workspace/.isabelle
ISABELLE_CACHE_DIR=$PWD/workspace/.isabelle make check-refinement
```

This needs Docker. The first run downloads the AFP release pinned in [`proofs/docker/Dockerfile`](../docker/Dockerfile) and builds AutoCorres2, which takes about 20 minutes on eight cores. The cache directory keeps the result. The container’s user has a different ID from yours, so the directory must be writable by everyone.

CI runs this on every pull request that changes `core.c`, a header it includes, or a theory (`refinement` in `scripts/ci_plan.py`), and every night. A change to `core.c` that breaks a proof therefore blocks merging. Either the change is wrong, or the proof has to be updated in the same pull request.

## What a finished proof would say

The proof assumes that each function in `platform.h` does what `Agentic_C_Plat.thy` says. Those functions make the kernel calls and talk to tool servers, so they need a separate argument based on the seL4 proofs. The main assumptions are:

* **Capabilities.** The theory records the object, rights and badge that the kernel holds for each slot, and the state relation requires them to match the monitor’s own table.
* **Failure.** A failed call may leave less access than before, as `platform.h` allows, but never more.
* **Waiting for a server.** While the monitor waits in `agentic_plat_ask_server`, the server only drops messages with the given badge. On seL4 it can also serve other clients in that time, which the theory leaves out.

It also assumes the sizes of C types on AArch64 as `c-include/stdint.h` gives them, with `L4V_ARCH=ARM64`. AutoCorres2 assumes 32-bit ARM if that is not set, and a build for the wrong size stops at `target_is_64_bit`.

## The order of clean-up

When a domain loses a buffer, `unmap` in `core.c` cuts it off from the buffer’s server at once. The abstract model does this in `leave_servers`, after the whole request, and `cleanup_one` does not do it. So `clean_up` does not refine `cleanup_one` on its own if the domain holds an endpoint of that server. `c_unmap` is defined as the change to the mapping followed by `c_leave_server`, so that the first part can be compared with `cleanup_one` and the second with `leave_servers`.

Work is tracked in issue #30 and its sub-issues.
