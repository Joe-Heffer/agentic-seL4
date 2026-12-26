# Proposals for the open kernel questions (#62)

**Status: all questions were decided by 2026-12-25.** Questions 1 to 3, 5 and 6 were accepted, with options 2 and 1 for question 7. Questions 4, 8, 9 and 10 were settled as recommended, and question 13 with a limit on processor time until a timer is needed (#68). Questions 11, 12 and 14 were settled last, after more evidence was collected. Joe asked for these to be decided from existing practice, research literature and sensible assumptions. The board in question 2 changed on 2026-12-26 from ZynqMP to a Raspberry Pi 4, for the reasons in the [hardware proposal](performance-hardware.md). The design that resulted is in the [sandbox specification](../spec/sandbox.md), which also lists [what is still open](../spec/sandbox.md#open-questions). Question 10 is decided and not implemented. This document keeps the evidence for the answers to [#62](https://github.com/Joe-Heffer/agentic-seL4/issues/62).

The answers to questions 1 to 3 unblock the first end-to-end slice (grant a buffer, revoke it, show that access is gone and the buffer is wiped, as in RC-001).

## Decisions

| # | Question | Recommendation | Confidence |
| --- | --- | --- | --- |
| 1 | [Boot method](#1-boot-method) | Custom root task for the slice, with a CSpace that the loader leaves empty. capDL for the reference design | High for the slice, medium for capDL |
| 2 | [Kernel configuration](#2-kernel-configuration) | Slice on the current x86-64 debug kernel. Reference: AArch64, ZynqMP, without MCS | High for the slice, medium for the reference |
| 3 | [Buffer calls](#3-buffers-install-map-revoke-unmap-wipe) | The monitor keeps every frame capability. The agent gets a mapping and no capability | High |
| 4 | [Endpoint install and revoke](#4-endpoints-install-and-revoke) | Keep the intermediate copy, minted with the client’s badge | High |
| 5 | [Narrow and cut-off](#5-narrow-and-cut-off) | Endpoints: revoke or delete, then copy again, with the holder stopped. Buffers: map again with fewer rights | High |
| 6 | [Copies a domain makes](#6-copies-that-a-domain-makes) | Make them impossible: no CNode capability and no seL4 grant right outside the monitor | High that it works, medium that it suits the tools |
| 7 | [Stopping a domain and calls in flight](#7-stopping-a-domain-and-calls-in-flight) | Accept for the slice that suspension repeats a call. Decide before #66 | High on the behaviour, low on the remedy |
| 8 | [Draining an endpoint](#8-draining-an-endpoint) | Add `seL4_CNode_CancelBadgedSends` before asking the server | High |
| 9 | [Mapping the model’s rights to seL4](#9-mapping-the-models-rights-to-sel4) | Refuse write-only buffers. Refuse `read` on tools. Let `call` include `write` | High |
| 10 | [Labels on replies](#10-labels-on-replies) | Taint the client when the capability is minted, so that no server has to report | Medium |
| 11 | [Microkit](#11-microkit) | Keep the dedicated monitor | High |
| 12 | [Remote inference](#12-remote-inference-for-tainted-agents) | Refuse by default. A deployment may give a provider a clearance for named labels | High for the default |
| 13 | [Bounding drain and abort waits](#13-bounding-the-wait-for-drain-and-abort) | Do not block the monitor on `seL4_Call`; bind a timer notification before #66 | High on the kernel behaviour, medium on the mechanism |
| 14 | [Reply objects on MCS](#14-reply-objects-on-an-mcs-kernel) | Not used now. In a port, tool servers have their own scheduling contexts | High on the behaviour, medium on the choice |

## Evidence used

* **Manual**: the seL4 reference manual source in the pinned kernel (`workspace/kernel/manual/parts/`), kernel commit `6afa59fb`.
* **Source**: the pinned sources from `make fetch`. Paths below are relative to `workspace/`.
* **Experiment**: [`experiments/kernel-questions/`](../../experiments/kernel-questions/README.md), a small root task that plays the monitor against a hostile process. References such as `B6` are its output lines. All results were the same on x86-64, AArch64 (ZynqMP with hypervisor support) and RISC-V, each with and without MCS, in QEMU with debug kernels.
* **l4v**: commit `3f1683ca`, as pinned in `proofs/docker/Dockerfile`. I read its test configuration and did not run its proofs.
* **Outside the pinned sources**: Microkit, the seL4 website and the l4v `rt` branch, read on 2026-12-24 and marked where used.

## 1. Boot method

**Question.** Should a custom root task or a capDL specification start the system, so that the agent holds no capability to its own CNode, address space or thread?

**Evidence.**

* `sel4utils` inserts the unwanted capabilities only when it creates the CSpace itself (`create_cspace` and the last part of `sel4utils_configure_process_custom`, `projects/seL4_libs/libsel4utils/src/process.c`). `process_config_cnode` supplies a CNode instead, and then it inserts nothing.
* A process loaded that way held only what the experiment gave it (`L1`). It started, ran and printed without a capability to its thread. It could not copy a capability (`L2`) or receive one (`L3`). Both worked once it was given its CNode (`L4`, `L5`), so the test can tell the difference.
* Without MCS, the kernel looks up a thread’s fault endpoint in that thread’s own CSpace (`fault_ep` in `kernel/libsel4/include/interfaces/object-api.xml`; `sendFaultIPC` in `kernel/src/kernel/faulthandler.c`). The agent must then hold a send capability to its fault handler and can send it false faults. With MCS the capability is stored in the thread and the agent does not hold it.
* The pinned capDL loader gives out **copies** of capabilities and never moves the originals: `move_cap = false; //FIXME` in `init_cnode_slot` (`projects/capdl/capdl-loader-app/src/main.c`). It then suspends itself for good. The monitor would hold no original, which matters for frames (question 3) and does not matter for endpoints (`D5`).
* l4v proves an algorithm for a capDL initialiser correct (`sys-init/`). Its test script excludes that proof, or the capDL specification it builds on, on every architecture in the table under question 2 except 32-bit Arm. The loader’s README calls the C code an implementation of that algorithm. I found no proof about the C code.

**Recommendation.** Use the custom root task for the slice. Changes to `boot.c`:

1. Allocate the agent’s CNode and pass it with `process_config_cnode`, calling `process_config_create_cnode(config, bits)` first so that `sel4utils` sets the CSpace guard.
2. Put capabilities into it with `seL4_CNode_Mint`. The helper `sel4utils_mint_cap_to_process` relies on fields that are set only when `sel4utils` creates the CSpace.
3. Give the agent a fault endpoint with write and grant-reply rights only, separate from the control endpoint. `serve.c` ignores badges today, so a fault sent to the control endpoint would be read as a request.
4. Create the page tables for the buffer window at boot, and reserve that window. On x86-64 and AArch64, `Page_Map` replaces a page that is already mapped there without reporting an error. The first version of the experiment overwrote the agent’s stack this way. RISC-V returns `seL4_DeleteFirst` instead.
5. Remove the calls that use `SEL4UTILS_TCB_SLOT` from the agent.

Move to capDL for the reference design. The capability distribution is then a file that can be reviewed, and the monitor holds only what the file lists. A root task that becomes the monitor keeps all untyped memory and every initial capability, unless it deletes them. The proposal for question 3 works under both, so the change does not affect the monitor.

**Alternatives.**

* capDL now. It delays the slice, because the build needs a specification, the capDL tool and page tables described by hand or by script.
* Let `sel4utils` fill the CSpace, then delete slots 1, 3 and 5 before starting the agent. This works in principle and fails open if the library adds a slot.
* A loader written on libsel4 alone. It has the smallest trusted base, and the most new code to get wrong.

**Confidence.** High for the slice, which the experiment ran. Medium for capDL: I read the loader and did not build a capDL system.

**Effect on the model and theorems.** None. This supports I1 and the assumption that agents act only through capabilities they were given. Metric P3 should count the loader code that stays resident. `libsel4utils`, `libsel4allocman`, `libsel4vspace`, `libsel4vka` and `libsel4simple-default` total about 16,000 non-blank lines, of which the image links a part.

## 2. Kernel configuration

**Question.** Which architecture and kernel configuration, with or without MCS, and which seL4 proofs cover the choice?

**Evidence.** The table shows which proof sessions l4v’s `run_tests` runs for each architecture (its `EXCLUDE` lists), without MCS.

| Proof | AArch64 | RISC-V 64 | x86-64 | Arm 32 |
| --- | --- | --- | --- | --- |
| C code refines the specification (`CRefine`) | Yes | Yes | Yes | Yes |
| Integrity and authority confinement (`Access`) | Yes | Yes | No | Yes |
| Confidentiality, down to C (`InfoFlow`, `InfoFlowC`) | Yes | Yes | No | Yes |
| Isabelle part of the binary proof (`SimplExportAndRefine`) | No | Yes | No | Yes |
| AutoCorres, which `THM-11` uses | No | Yes | Yes | Yes |
| capDL initialiser (`SysInit`) | No | No | No | Yes |

* **x86-64 has no integrity or confidentiality proof**, so the current image cannot support this project’s main claim.
* With MCS, functional correctness to C is finished for 64-bit RISC-V and continuing for AArch64 (`kernel/CHANGES.md`, release 16.0.0). The seL4 roadmap page gives Q3 2027 for AArch64. The test script on l4v’s `rt` branch, where the MCS proofs are, excludes `Access` on every architecture. I therefore found no integrity or confidentiality proof for MCS.
* `kernel/configs/AARCH64_zynqmp_verified.cmake` is a verified configuration, and QEMU emulates its board. The kernel builds from the pinned sources with that file. The experiment boots on the same board and hypervisor setting. It needed `virtualization=on` in the QEMU machine options, which the pinned `simulate` script omits.
* The experiment’s AArch64 kernel differs from the verified one: debug and printing are on, SMC calls are off, and it has 1 domain instead of 16 and a larger root CNode.
* RISC-V needs OpenSBI, which `sel4/tutorials-manifest.xml` does not pin. The experiment ran on the `spike` platform with OpenSBI 0.9. l4v does not list `spike` among its verified boards.
* The seL4 proofs assume that devices with direct memory access are absent or behave (seL4 website, “What the Proofs Assume”). The verified AArch64 configuration turns the SMMU off. This will matter for the network domain (#68).

**What MCS would give the design.** The agent needs no fault endpoint in its CSpace (question 1). A server can hold a call without `SaveCaller`, and so without a CNode capability. A domain can be stopped without cancelling its calls (question 7). Microkit always uses MCS (its manual, release 2.4.0), so it also matters for adoption.

**Recommendation.**

* Slice: stay on the existing x86-64 debug kernel without MCS. The calls gave the same results on every kernel tested.
* Reference design: AArch64 on ZynqMP, without MCS, starting from `AARCH64_zynqmp_verified.cmake`. It has the integrity and confidentiality proofs, and the pinned tools can build and boot it.
* Keep `platform_sel4.c` buildable for both kernels, and look at MCS again when l4v has integrity and confidentiality proofs for it. `serve.c` does not build for MCS now, because `seL4_Recv` takes a reply object there.

**Effect on #30.** l4v’s test script leaves AutoCorres out on AArch64. The first step of #30 should be to find out whether the AutoCorres session builds there. `core.c` has no kernel calls or architecture-specific code, so the proof could be done with `L4V_ARCH=RISCV64`. The step from there to an AArch64 build would then be an assumption to state.

**Alternatives.**

* RISC-V 64 has the strongest proofs: every row above except capDL, and the only MCS proof that reaches C. It needs OpenSBI in the manifest, and a verified board that QEMU can boot was not found with the pinned tools. If proof strength matters more than hardware choice, this is the better answer.
* MCS now gives a cleaner design and gives up the integrity and confidentiality proofs for an unknown time.

**Confidence.** High for the slice. Medium for the reference, because it depends on which hardware Joe wants for #70.

**Effect on the model and theorems.** None on the statements. `THM-09` and `THM-11` can cite the kernel’s confidentiality theorem only for a configuration that l4v covers, and debug kernels are outside it.

## 3. Buffers: install, map, revoke, unmap, wipe

**Question.** Which exact calls install, map, revoke, unmap and wipe a buffer capability through the monitor’s intermediate copy?

**Evidence. The intermediate copy does not work for frames.**

* The manual says that an ordinary original capability has one level of derived capabilities, and that copies of those are **siblings** (`cspace.tex`, “Capability Derivation Tree”). Only untyped memory and badged endpoints or notifications add a level.
* In the source, only a capability marked revocable can be a parent (`isMDBParentOf`, `kernel/src/object/cnode.c`), and a copied frame capability is never marked so (`Arch_isCapRevocable`).
* In the experiment, the agent’s capability **survived** `seL4_CNode_Revoke` on the intermediate copy (`D1`). Revoking the original removed every copy, including the monitor’s and the server’s (`D2`).
* The same holds for a capability that arrives **over IPC**. A frame sent to the agent survived revoking the copy it was sent from (`T1`) and not revoking the original (`T2`). Revoking the original also removed a mapping that was in use (`T4`).
* A capability remembers its own mapping, a copy starts unmapped, and deleting a mapped capability unmaps the page (`Arch_deriveCap` and `Arch_finaliseCap`; `B8`). To read or write a page, a domain needs the mapping only.

**Recommendation.** The monitor holds one frame capability for each domain that may have the buffer, plus one for its own permanent mapping. It never puts a frame capability in another domain’s CSpace. The grant’s slot number is a name in the monitor’s table.

| Step | Platform function | Kernel calls |
| --- | --- | --- |
| Boot | | `Untyped_Retype` for the frame. `CNode_Copy` for each domain and for the monitor. Map the monitor’s copy. Create the page tables for the window in each domain |
| Grant: stop the holder | `suspend` | `seL4_TCB_Suspend(tcb)` |
| Grant: wipe | `wipe` | None. Write zeroes through the monitor’s mapping |
| Grant: install | `install` | None for a buffer |
| Grant: map | `map` | `Page_Map(client_frame, vspace, vaddr, rights, attributes)` |
| Grant: let it run | `resume` | `seL4_TCB_Resume(tcb)` |
| Revoke: stop | `suspend` | `seL4_TCB_Suspend(tcb)` |
| Revoke: remove access | `revoke`, `unmap` | `Page_Unmap(client_frame)` when no live memory rights remain for that `(domain, buffer)` pair, or `Page_Map` with the reduced union if another grant remains live. `Page_Unmap` succeeds if the page is already unmapped |
| Revoke: wipe | `wipe` | Write zeroes through the monitor’s mapping |
| Revoke: let it run | `resume` | `seL4_TCB_Resume(tcb)` |

`Page_Map` stands for `seL4_X86_Page_Map`, `seL4_ARM_Page_Map` or `seL4_RISCV_Page_Map`, and likewise for `Page_Unmap`.

The experiment ran this sequence. After the revocation, the agent’s read faulted at the buffer’s address (`B6`), and a new grant showed zeroes (`B7`). Leaving out the unmap or the wipe made the matching check fail.

**What the slice also needs.**

* **A fault handler.** A domain that touches a revoked buffer stops with a fault until something answers. RC-001 checks that the agent is running, so the slice should check that first and then have the agent touch the buffer.
* **A second buffer for the vault.** RC-001 begins by reading a `store`. How a store is reached on seL4 is not designed. The slice can use a second labelled buffer.
* **The rights of all live grants together.** `core.c` passes `map` the rights of the newest grant only. If a domain holds both a read and a read-write grant to one buffer, the last call decides its access. The symmetric gap applies to `revoke`, `narrow` and `cut_off`: unmapping straight away breaks another live grant, whereas skipping `unmap` when `holder_has` stays true leaves stale write access mapped (violating I4 and I5). The core should recompute the union of remaining live rights for `(domain, buffer)` on every buffer operation and either `Page_Map` with that union or `Page_Unmap` when it is empty.
* **Cacheable mappings in every domain.** The experiment mapped the buffer as cacheable memory everywhere. The capDL loader’s source describes how an uncached mapping can miss zeroes that are still in the cache.

**Alternatives.**

* Give the agent a copy, and revoke the original each time. This also removes the server’s mapping and the monitor’s, which must then be rebuilt.
* Give the agent a copy, and delete it by slot. This is safe only if the agent cannot copy it (question 6), and the agent gains nothing from holding it.

**Confidence.** High.

**Effect on the model and theorems.** I2 (`THM-02`) holds for buffers in a simpler way, because no domain holds a frame capability. `THM-01` to `THM-10` need no new statement. The model’s `copy` and `transfer` of a buffer capability have no counterpart on seL4 (question 6).

## 4. Endpoints: install and revoke

**Question.** Does the intermediate copy work for tools and sanitisers?

**Evidence.** Yes, if the intermediate is the capability that first carries the badge. The kernel then treats it as an original with one level of children (`cspace.tex`; `isCapRevocable`, `kernel/src/object/objecttype.c`). Revoking it removed the agent’s capability and the agent’s copy of it (`D3`), and left another client’s capability alone (`D4`). It worked when the monitor held only a copy of the unbadged endpoint (`D5`), and on a capability that was sent over IPC (`T3`).

**Recommendation.**

| Step | Kernel calls |
| --- | --- |
| Install | `CNode_Mint(monitor slot ← endpoint, all rights, badge)`, then `CNode_Copy(agent slot ← monitor slot, reduced rights)`. If the second fails, delete the first |
| Revoke | `CNode_Revoke(monitor slot)`, then the drain in question 8, then `CNode_Delete(monitor slot)` |

The intermediate needs **all** rights, because `CancelBadgedSends` refuses a capability without them (`hasCancelSendRights`, `kernel/src/object/objecttype.c`). It stays in the monitor’s CSpace. In `core.c`, `agentic_revoke` calls `agentic_plat_revoke` before `clean_up` calls `agentic_plat_drain`, so either `agentic_plat_revoke` must run `CancelBadgedSends` before `CNode_Delete` (with `agentic_plat_drain` still calling it for `narrow` and `cut_off`, where the intermediate stays live) or deletion of the intermediate slot must wait until after drain.

**Alternatives.** Copy the unbadged endpoint and badge it on the way to the agent. The intermediate would then be a child of the original and could not be a parent.

**Confidence.** High.

**Effect on the model and theorems.** None. This matches `THM-02` (every capability can be revoked) and `THM-03` (badges are unique).

## 5. Narrow and cut-off

**Questions.** Which calls implement `narrow`, and is there a point where the agent holds neither or both capabilities? How can a cut-off replace one capability and keep those derived from it?

**Evidence.**

* Copies that a domain makes of an endpoint capability are siblings of the one it was given. All are children of the intermediate. Deleting the domain’s own capability therefore leaves the copies, and a later revocation of the intermediate still removes them (`C2`, `C3`).
* `seL4_CNode_Mutate` cannot do this. Its call takes no rights (`object-api.xml`), although `cspace.tex` says that it can reduce them. `Mutate` and `Rotate` also refuse every endpoint capability (`updateCapData` with `preserve` set; `C0`). The kernel has no atomic exchange for an endpoint capability.
* `Page_Map` on a page that is already mapped at the same address replaces its rights in one call (`vspace.tex`, “Mapping Attributes”; `B3`, `B4`). The holder needs no capability for this and never loses the mapping.

**Recommendation.** The holder is stopped throughout.

| Operation | Endpoint | Buffer |
| --- | --- | --- |
| `narrow` | `CNode_Revoke(intermediate)`, then `CNode_Copy(agent slot ← intermediate, fewer rights)` | `Page_Map` again with the union of remaining live rights (question 3). `Page_Unmap` if neither read nor write is left |
| Cut-off | `CNode_Delete(agent slot)`, then `CNode_Copy(agent slot ← intermediate, fewer rights)` | The same |

* For an endpoint there is a moment when the agent holds **neither** capability. It never holds both. It cannot see the gap, because it is stopped.
* If no rights remain, leave the slot empty. Calls through an empty slot and through a capability without rights both return an error, and the agent goes on (`C1`, `C4`).
* The copy can fail only if the slot is full or the address is wrong. An agent without its CNode cannot fill the slot. If the copy does fail, the agent is left with less access and stays suspended. That is safe, and it differs from the promise in `platform.h` that a failure leaves the capability as it was. The comment should be relaxed for this case.

**Alternatives.** Put the reduced capability in a new slot and tell the agent. This changes the interface, where a slot number is stable.

**Confidence.** High.

**Effect on the model and theorems.** None on the statements. The derivation tree has a different shape: the model makes a domain’s copy a child of the capability it copied, and the kernel makes it a sibling. After `narrow` or `revoke` on the capability the monitor issued, the result is the same. The monitor cannot revoke one copy’s subtree by itself, and the model allows that. `THM-02` depends only on the subtree under the issued capability. The comment in `monitor.py` that suggests `Mutate` should be corrected.

## 6. Copies that a domain makes

**Questions.** How does the monitor learn about copies that a domain makes or passes on? Must a tool server ever accept a capability from a tainted agent?

**Evidence.**

* The kernel does not report copies. I found no call in `object-api.xml` that lists a capability’s descendants.
* A domain needs a capability to a CNode to copy (`L2`, `L4`) and to receive (`L3`, `L5`; `getReceiveSlots`, `kernel/src/object/cnode.c`). Sending one also needs the grant right on the endpoint (`cspace.tex`, table of rights).
* Without MCS, a server that keeps a call to answer later must use `seL4_CNode_SaveCaller`, which needs a CNode capability. It can be to a small separate CNode.
* seL4’s integrity theorem requires that untrusted components cannot grant or be granted capabilities (`0130-mcs-grant-reply.md`, “Motivation”, in the seL4 RFC repository).

**Recommendation.** Make copies impossible, so there is nothing to learn. No agent or tool server gets a capability to its own CNode, and the monitor never sets the seL4 grant right. `call` uses grant-reply, which passes only the reply. If a tool needs a capability from an agent, add a monitor request for it later. The monitor then does the copying and knows the holder. No tool in the register needs this now, so a tool server need not accept a capability from a tainted agent.

**Alternatives.**

* Allow copies and suspend every domain that could hold one. This stops unrelated domains and shows them that something happened, which the rules on hiding a taint forbid.
* Allow the grant right only towards servers without a CNode capability. The kernel then drops the capability, so the right has no use.

**Confidence.** High that this prevents copies. Medium that no planned tool needs them.

**Effect on the model and theorems.** The model’s `copy` and `transfer` allow more than the system would. That is safe for `THM-01` to `THM-10`, although `THM-08` to `THM-10` exclude runs in which two domains hold the capability behind a call in flight. `THM-11` is affected: `step_mon` in `Agentic_Refinement.thy` requires the implementation to do exactly what the model does, and copying is always available there. Either the model gets a setting that turns copying off, or the obligation is weakened to allow a refusal. PE-002, TM-001, TM-002, EXF-001, EXF-007 and EXF-008 use `copy` or `transfer`, so the `sel4-qemu` backend (#64) needs an expected result of “refused” for those steps.

## 7. Stopping a domain and calls in flight

**Question.** How do reply objects behave when a call in flight is aborted, and what does suspension do to calls?

**Evidence.**

* `seL4_TCB_Suspend` cancels whatever the thread was waiting for. The kernel destroys the reply capability of a suspended caller (`ipc.tex`, “Calling and Replying”). With MCS the reply object is unlinked and a later reply does nothing (`cancelIPC`, `kernel/src/object/endpoint.c`; `doReplyTransfer`, `kernel/src/kernel/thread.c`).
* On resuming, the thread **makes the call again**. The server received the same call twice, and the caller saw only the second reply (`M7`, `M8`). MCS made no difference.
* If the caller is not suspended, a revoked caller still gets its reply (`M9`).
* With MCS, taking away the thread’s scheduling context stops it without cancelling the call. The server saw the call once, and the caller got the reply after the context was given back (`S1` to `S3`).

**Consequences.**

* Every `grant`, `narrow`, `revoke` and cut-off that suspends an agent repeats a call it has in flight to an unrelated tool. For email, that could send a message twice.
* If a server reports a label before it replies, and the monitor suspends the caller to cut off its access, the reply is lost and the call runs again. I infer this from `M7` and did not test it.
* Step 5 of the clean-up is needed for the server’s own work. The kernel already ensures that a suspended caller gets no late reply.

**Recommendation.** Use `seL4_TCB_Suspend` in the slice, where no call is in flight. Before #66, choose one of these:

1. Have tools treat calls as repeatable, for example with a request number that the server checks. This works on either kernel. The agent is untrusted, so this protects against accidents only.
2. Suspend only when the monitor has to wait for a server. The scheduler always picks the highest-priority thread that can run (`threads.tex`, “Scheduling”), so a monitor at the top priority on one core is not interrupted by the agent while it makes kernel calls. Buffer operations would then need no suspension.
3. Use MCS and scheduling contexts, at the cost to the proofs described in question 2.

I would take the second and add the first for tools with outside effects.

**Alternatives.** None found that keeps a call alive across `seL4_TCB_Suspend`.

**Tested on 2026-12-25, after the decision.** At equal priority the timer let another domain run between the monitor’s calls (`W1`). At the top priority it took no step during five times as many calls (`W2`). A buffer could be revoked from a running domain, whose next access faulted (`W5`), and a call in flight to another tool was answered once and not repeated (`W6`, `W7`). A repeated call carried the same request number (`W8`). The lines `W1` to `W5` need timer pre-emption, which did not happen in QEMU on AArch64 with hypervisor support; they passed on the same board without it and on x86-64.

**Confidence.** High on the behaviour. The remedy was untried when this was written, and has now been tested as above. With MCS, tool servers should each have their own scheduling context, for the reason given in question 14.

**Effect on the model and theorems.** In the model, suspension leaves calls in flight alone. On seL4 they are cancelled and repeated. The model should gain this, or the specification should state that tools see a call at least once. `THM-07` and the call part of `THM-10` describe `inflight` and need the same choice.

## 8. Draining an endpoint

**Question.** Can step 4 of the clean-up use `seL4_CNode_CancelBadgedSends`?

**Evidence.**

* A seL4 endpoint holds no messages, only blocked senders. A blocked sender’s message **still arrives after its capability is revoked** (`M3`).
* `CancelBadgedSends` removes it (`M4`). The sender then tries again, fails, and goes on (`M5`).
* Suspending the sender removes it as well (`M6`).

**Recommendation.** After `CNode_Revoke` and before `CNode_Delete`, call `CancelBadgedSends` on the intermediate. Then ask the server to drop what it has already received. The first part needs no cooperation from the server. It is redundant while every holder is suspended, and cheap protection if question 7 removes some suspensions. Because `core.c` currently calls `agentic_plat_revoke` before `agentic_plat_drain`, either `agentic_plat_revoke` must run `CancelBadgedSends` before `CNode_Delete` (with `agentic_plat_drain` still calling it for `narrow` and `cut_off`, where the intermediate stays live) or deletion must wait until after drain (question 4).

**Alternatives.** Rely on suspension alone. This is correct if copies are impossible and the holder is always suspended.

**Confidence.** High.

**Effect on the model and theorems.** The model’s `queue` stands for two things, senders blocked in the kernel and messages held by the server. No statement changes. The refinement argument has to say which mechanism clears each.

## 9. Mapping the model’s rights to seL4

This was not on the list. The experiment showed that a direct mapping is unsafe, so it needs a decision.

**Evidence.**

* **`read` on a tool.** seL4’s read right on an endpoint allows receiving. A client with it took another client’s message (`M1`). Microkit fixed the same fault in release 2.3.1 (its `CHANGES.md`).
* **`write` without `read` on a buffer.** The hardware does not offer it, and the page becomes inaccessible (`vspace.tex`; `B5`). EXF-002 and EXF-006 grant such buffers. Mapping them read-write would let the domain read without being tainted.
* **`call` without `write` on a tool.** Both need the seL4 write right. A domain given only `call` can also send without waiting (`M2`). `core.c` drains messages only when `write` is removed, so it would skip the drain for that domain.

**Recommendation.**

| Model | Buffer | Tool or sanitiser |
| --- | --- | --- |
| `read` | Read | Refuse |
| `write` | Refuse unless `read` is also given | Write |
| `call` | Refuse, as now | Write and grant-reply |
| `grant` | Refuse | Refuse (question 6) |

Treat `call` on an endpoint as including `write`, so that clean-up always drains.

**Alternatives.** Treat a write-only grant as read-write and taint the holder. This keeps the scenarios working and taints a domain that asked only to write.

**Confidence.** High on the behaviour. Medium on refusing write-only buffers, since it changes two scenarios.

**Effect on the model and theorems.** The model, `core.c` and `Agentic_Semantics.thy` need the new refusals, and EXF-002 and EXF-006 need read-write grants or a store. `THM-04` and `THM-05` keep their statements. `Agentic_Flow_System.thy` needs the same refusals for `THM-11`.

## 10. Labels on replies

**Question.** Which tool servers report labels on replies, and how is their labelling checked?

**Evidence.** None from the kernel, which knows nothing about labels. In the model, a tool’s label is fixed, and every call taints the caller with it. No scenario needs a label that varies between replies. Reporting at reply time also meets the lost reply in question 7.

**Recommendation.** Do for tools what the design already does for memory: taint the client when the monitor mints a capability to a labelled tool. The monitor knows the label, so no server reports anything and there is no report to check. A tool with data at several labels gets one endpoint for each label. What remains trusted is that a server returns only data that its endpoint’s label covers.

**Alternatives.** Servers report a label before replying, as the specification says now. This is more precise. Every labelled server is then trusted to report, and the monitor has to accept messages from tool servers.

**Confidence.** Medium. It is simpler and safer, and an agent becomes tainted before it has read anything. Whether that is too strict for useful work is a design judgement.

**Effect on the model and theorems.** `mint` would taint the holder, as `grant` does. `Agentic_Semantics.thy` and `Agentic_Flow_System.thy` change to match. The statements of `THM-05`, `THM-06`, `THM-09` and `THM-12` stay the same, and their proofs would need checking.

## 11. Microkit

**Question.** Does a current release, or the roadmap, support the dynamic capability management the design needs?

**Evidence** (Microkit repository at release 2.4.0 and at commit `eb16d479` of 2026-11-19; roadmap page in the `seL4/docs` repository at commit `97021d2f`; both read on 2026-12-25).

* The system description can give a protection domain extra capabilities of three kinds: another domain’s thread, scheduling context and address space (manual, `cspace` element). It offers no CNode, endpoint or frame capabilities.
* A Microkit domain could therefore stop another domain. It could not install or revoke an endpoint capability, or map a buffer that it was not given a frame capability for.
* Microkit now starts systems with a capDL initialiser.
* The roadmap lists protection domain templates, which are loaded at run time and claim different resources. The resources that a domain might have are still “known at build-time”, and the page says that the feature is “unlikely to be available soon”. It does not mention creating, narrowing or revoking capabilities.
* The [Trustworthy Systems project page](https://trustworthy.systems/projects/microkit/) gives a longer-term aim of “dynamic connections and a degree of dynamic allocation of memory regions”, still with a fixed set of domains. It gives no date.
* The seL4 RFC repository (commit `fba6f8d9`) has no proposal for this, open or deferred.
* The same group treats dynamic policies as a separate project. Its [Secure Multiserver Operating System](https://trustworthy.systems/projects/smos/) has a security server, a connection server and a resource manager built on seL4, and its [2024 summit abstract](https://sel4.systems/Summit/2024/abstracts2024.html) says that static frameworks are unsuitable for moving privileges between components at run time.

**Decision.** Keep the dedicated monitor. Under question 3, buffers need only one addition to Microkit, frame capabilities in the `cspace` element. That is a smaller request than CNode access and could be the first step towards the extended Microkit in the specification. Look at the choice again if a release offers frame and endpoint capabilities.

**Alternatives.** Build on a modified Microkit now. It would add a tool to maintain, and MCS with it, which question 2 rules out.

**Confidence.** High for release 2.4.0 and for what the roadmap says. The roadmap page still shows dates that have passed, so it may be out of date.

**Effect on the model and theorems.** None.

## 12. Remote inference for tainted agents

**Question.** May a tainted agent use a remote inference service under any policy?

**Evidence.** This is a question of policy, so the evidence is prior work and not a kernel experiment.

* In the lattice model, data labelled L may flow to a receiver with clearance C only if L ⊆ C (Denning, [5] in [related work](../related-work.md)). A model provider is a receiver like any other.
* Systems that taint a process when it reads (Asbestos, HiStar and Flume, [6] to [8]) let it export labelled data only with a privilege for that category. Giving a provider a clearance is the equivalent here, fixed at configuration.
* CaMeL ([12], section 5.1) separates the model that plans from the model that reads tool outputs. It notes that the second can run locally, and that the provider of the first then “never sees the tool outputs”.
* The reference model and `core.c` already check a clearance for each tool. A unit test covers a remote model with an empty clearance, one with a clearance for one label, and a local model.

**Decision.** Refuse by default. A deployment can name the labels that a provider may receive, as the clearance of that provider’s endpoint. The label of the endpoint has to include them (`tight`). The full rules are in the [specification](../spec/sandbox.md#inference-is-a-sink).

**Alternatives.**

* Allow local inference only. This is simpler to explain, and too strict for agents that hold no labelled data.
* Leave it to the supervisor at run time. The supervisor can be fooled by the agent and is outside the trusted base for confidentiality.
* Send prompts through the sanitiser. It checks for known patterns and cannot judge free text.

**Confidence.** High that the default is right, since it follows from the threat model. Medium that clearances for each label are fine enough for real deployments.

**Effect on the model and theorems.** None. A clearance is already a parameter. The scenario suite’s leak check counts any registered secret that reaches an external tool, so a scenario with a cleared provider would be reported as a leak. A provider with a clearance also needs question 10 implemented first, because its endpoint has a label.

## 13. Bounding the wait for drain and abort

**Question.** How does the monitor bound its wait for a `drain` or `abort` acknowledgement from a tool server, so that a silent server cannot block it (issue #62, affects #66)?

**Evidence** (verified against pinned seL4 commit `6afa59fb`).

* `seL4_Call` blocks without a timeout until the server receives and replies (`ipc.tex`, “Calling and Replying”). A hung or silent server therefore blocks a direct caller indefinitely.
* `seL4_NBSend` does not block (`ipc.tex`, “Endpoints”), `seL4_Poll` checks a notification without blocking (`notifications.tex`, “Signalling, Polling and Waiting”), and `seL4_TCB_BindNotification` lets a thread wait on an endpoint and a notification together (`notifications.tex`, “Binding Notifications”).
* Without MCS, the kernel provides no built-in IPC timeout. With MCS, timeout exceptions (`threads.tex`, “Timeout Exceptions (MCS Only)”) fire when a thread exhausts its scheduling context budget and can be handled through `seL4_TCB_SetTimeoutEndpoint`, though MCS is outside the verified non-MCS configuration in question 2.

**Recommendation.** In the first slice (buffers only), no tool server is called. Before #66, do not let the monitor’s main thread issue an unbounded blocking `seL4_Call` to a tool server: bind a notification (`seL4_TCB_BindNotification`) to a monitor helper or wait path signalled by a timer deadline (or use an asynchronous request/reply pair with a timer notification). If the deadline expires before the server acknowledges, return `AGENTIC_CLEANUP_FAILED` and leave the affected agent suspended.

**Alternatives.**

* Issue a direct blocking `seL4_Call` and rely on tool-server liveness (plus fault-endpoint detection if the server faults). This is simpler, and a wedged server stalls the monitor.
* Use MCS timeout exceptions, at the cost to the proofs described in question 2.

**Confidence.** High on the kernel behaviour (no built-in `seL4_Call` timeout). Medium on the exact mechanism, because it depends on whether a timer driver is placed in the trusted base for #66.

**Effect on the model and theorems.** None on the model or `THM-01` to `THM-12`. A failed or timed-out acknowledgement already returns `AGENTIC_CLEANUP_FAILED` in `core.c` and leaves the holder suspended.

## 14. Reply objects on an MCS kernel

**Question.** If the system moves to MCS, how should reply objects be handled, above all when a call in flight is aborted?

**Evidence** (kernel `6afa59fb`; experiments on x86-64 and AArch64 with MCS).

* A server that has no scheduling context of its own (a passive server) runs on its caller’s (`threads.tex`, “Scheduling Context Donation”).
* Suspending the caller unlinks the reply object and **does not return the context** (`cancelIPC` calls `reply_remove_tcb`, `kernel/src/object/reply.c`). When resumed, the caller did not run (`R1`), because the server still had its context. The monitor could take it back and bind it again (`R2`).
* Deleting the last capability to the reply object does return the context (`finaliseCap` calls `reply_remove`). The caller is left stopped (`R3`). After a suspend and resume it made the call again and got the error for a missing capability (`R4`).
* Receiving with a reply object that already holds a call cancels that call (`receiveIPC`, `kernel/src/object/endpoint.c`). The reply went nowhere and the caller did not go on (`S4`).
* A server with its own context keeps none of its caller’s, and suspension has the same effect as without MCS (`M7`, `M8`).
* The paper that introduced scheduling contexts (Lyons et al., [55] in [related work](../related-work.md)) supports both kinds of server, and uses passive ones for shared servers so that a client pays for the time it uses. It handles a server that runs out of its caller’s budget with timeout exceptions, and leaves the policy to user level.

**Decision.** Stay without MCS, as in question 2. A port gives every tool server its own scheduling context and one reply object for each call it holds. The monitor may destroy a reply object to abort a call without the server’s help, and then has to create a new one. The rules are in the [specification](../spec/sandbox.md#moving-to-an-mcs-kernel).

**Alternatives.** Passive servers charge a server’s time to its client, which stops one client from using up a server’s time. The monitor would then have to delete the reply object, or rebind the context, before every resume. A missed case leaves an agent stopped for good. That fails safely, but it is one more thing to get right during clean-up.

**Confidence.** High on the behaviour. Medium on the choice of active servers, since the time that one client can take from another was not measured.

**Effect on the model and theorems.** None. The model has no scheduling contexts.

## Existing text that the evidence contradicts

The specification, notes and model comment below have been corrected to match the accepted decisions.

| Where | Earlier statement | Evidence |
| --- | --- | --- |
| [`sandbox.md`](../spec/sandbox.md#operations), `narrow` | Mint a reduced copy, revoke, delete the old slot, move the new one in | Corrected (question 5): revoke intermediate, cancel badged sends if needed, copy back reduced rights; remap buffers |
| [`capabilities-and-cdt.md`](../capabilities-and-cdt.md) | A copy is always derived from its source, and `Mutate` can change a badge | Corrected: copies are often siblings (`D1`), and `Mutate` takes no rights and refuses endpoint capabilities |
| [`monitor.py`](../../sandbox/model/agentic_model/monitor.py), comment in `narrow` | Revoke, then `Mutate` with reduced rights | Corrected: `Mutate` takes no rights |

## Not confirmed

* **Verified kernels.** Every run used a debug kernel. I built the verified ZynqMP kernel and did not boot a system on it, because the image prints through the debug interface.
* **The proofs.** I read which sessions l4v tests and did not run them. I did not read the verified-configurations page of the seL4 documentation.
* **AutoCorres on AArch64.** It may work. The test script only shows that it is not tested.
* **capDL.** I did not build a system with it.
* **Hardware.** QEMU does not model caches, so the wipe’s behaviour with caches is argued from the source only.
* **More than one core.** All kernels had one core. The second option in question 7 depends on that.
* **Remedies in question 7.** The one that was chosen has since been tested on AArch64 with hypervisor support, on the Raspberry Pi 4 in QEMU (2026-12-26). `W1` to `W5` gave the same results as on the other kernels.
* **Bounded waits in question 13.** Timer notifications were not tested. The code limits the wait by processor time, without a timer (`W3`, `W4`). It signals a notification bound to the server and reads the answer from a shared page, so the monitor makes no call that could block.
