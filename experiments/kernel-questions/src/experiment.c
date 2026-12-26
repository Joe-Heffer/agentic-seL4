/*
 * Kernel experiments for issue #62. The root task plays the monitor and the tool
 * server; probe.c plays a compromised agent. Each line of output that starts
 * with "result" is an observation that docs/proposals/ cites. run.sh compares
 * them with check_texts.py.
 *
 * Throwaway test code: any unexpected error stops the run.
 */

#include <stdio.h>

#include <allocman/bootstrap.h>
#include <allocman/vka.h>
#include <sel4platsupport/bootinfo.h>
#include <sel4utils/api.h>
#include <sel4utils/mapping.h>
#include <sel4utils/process.h>
#include <sel4utils/sel4_zf_logif.h>
#include <sel4utils/vspace.h>
#include <simple-default/simple-default.h>
#include <utils/util.h>
#include <vka/object.h>

#include "common.h"

#define POOL_SIZE (BIT(seL4_PageBits) * 20)
#define VIRTUAL_POOL_SIZE (BIT(seL4_PageBits) * 200)
#define PROBE_PRIORITY 100
#define BADGE_HARNESS 1
#define BADGE_FAULT 2
#define SECRET 0x5ec4e7ul
#define ROOT seL4_CapInitThreadCNode
#define DEPTH seL4_WordBits
#define OK(call) ZF_LOGF_IFERR((call), "unexpected error: " #call)

static char pool[POOL_SIZE];
static sel4utils_alloc_data_t vspace_data;
static simple_t simple;
static vka_t vka;
static vspace_t vspace;
static sel4utils_process_t probe;
static vka_object_t cnode, harness, reply_object;
static seL4_Word probe_entry, probe_sp;

struct event {
    bool fault;
    seL4_Word label;  /* the fault, if there is one */
    seL4_Word value;  /* the command's result, or the fault address */
};

static void result(const char *id, const char *what, seL4_Word value)
{
    printf("result %s %s: %lu\n", id, what, (unsigned long)value);
}

/* ---------------------------------------------------------------------------
 * Slots
 * ------------------------------------------------------------------------ */

static seL4_CPtr new_slot(void)
{
    seL4_CPtr slot;
    ZF_LOGF_IF(vka_cspace_alloc(&vka, &slot), "no slots left");
    return slot;
}

static bool full(seL4_CPtr root, seL4_Word index, seL4_Uint8 depth)
{
    static seL4_CPtr scratch;
    if (scratch == 0) {
        scratch = new_slot();
    }
    if (seL4_CNode_Copy(ROOT, scratch, DEPTH, root, index, depth, seL4_AllRights) != 0) {
        return false;
    }
    OK(seL4_CNode_Delete(ROOT, scratch, DEPTH));
    return true;
}

static bool have(seL4_CPtr slot) { return full(ROOT, slot, DEPTH); }
static bool probe_has(seL4_Word slot) { return full(cnode.cptr, slot, PROBE_CNODE_BITS); }

static seL4_CPtr copy(seL4_CPtr from, seL4_CapRights_t rights)
{
    seL4_CPtr slot = new_slot();
    OK(seL4_CNode_Copy(ROOT, slot, DEPTH, ROOT, from, DEPTH, rights));
    return slot;
}

static seL4_CPtr badged(seL4_CPtr from, seL4_CapRights_t rights, seL4_Word badge)
{
    seL4_CPtr slot = new_slot();
    OK(seL4_CNode_Mint(ROOT, slot, DEPTH, ROOT, from, DEPTH, rights, badge));
    return slot;
}

static void give(seL4_Word slot, seL4_CPtr from, seL4_CapRights_t rights)
{
    OK(seL4_CNode_Copy(cnode.cptr, slot, PROBE_CNODE_BITS, ROOT, from, DEPTH, rights));
}

static void take(seL4_Word slot) { OK(seL4_CNode_Delete(cnode.cptr, slot, PROBE_CNODE_BITS)); }
static void revoke(seL4_CPtr slot) { OK(seL4_CNode_Revoke(ROOT, slot, DEPTH)); }

/* ---------------------------------------------------------------------------
 * Driving the probe
 * ------------------------------------------------------------------------ */

static struct event wait_probe(void)
{
    struct event e = {0};
    seL4_Word badge;
    seL4_MessageInfo_t info = api_recv(harness.cptr, &badge, reply_object.cptr);

    if (badge == BADGE_FAULT) {
        e.fault = true;
        e.label = seL4_MessageInfo_get_label(info);
        e.value = seL4_GetMR(e.label == seL4_Fault_VMFault ? seL4_VMFault_Addr
                                                           : seL4_CapFault_Addr);
    } else {
        e.value = seL4_GetMR(0);
        if (probe_sp == 0) {
            probe_entry = seL4_GetMR(1);
            probe_sp = seL4_GetMR(2);
        }
    }
    return e;
}

static void start_with_cap(enum command command, seL4_Word a, seL4_Word b, seL4_CPtr cap)
{
    seL4_SetMR(0, command);
    seL4_SetMR(1, a);
    seL4_SetMR(2, b);
    if (cap != 0) {
        seL4_SetCap(0, cap);
    }
    api_reply(reply_object.cptr, seL4_MessageInfo_new(0, 0, cap != 0, 3));
}

static void start(enum command command, seL4_Word a, seL4_Word b)
{
    start_with_cap(command, a, b, 0);
}

/* Put the probe back at the start of its loop, whatever it was doing. */
static void restart_probe(void)
{
    seL4_UserContext context;
    size_t words = sizeof(context) / sizeof(seL4_Word);
    seL4_Word sp = ALIGN_DOWN(probe_sp - 512, 16);

    if (config_set(CONFIG_ARCH_X86_64)) {
        sp -= sizeof(seL4_Word);
    }
    OK(seL4_TCB_ReadRegisters(probe.thread.tcb.cptr, true, 0, words, &context));
    sel4utils_set_instruction_pointer(&context, probe_entry);
    sel4utils_set_stack_pointer(&context, sp);
    OK(seL4_TCB_WriteRegisters(probe.thread.tcb.cptr, true, 0, words, &context));
    struct event e = wait_probe();
    ZF_LOGF_IF(e.fault, "the probe faults on restart: %lu at 0x%lx, entry 0x%lx, stack 0x%lx",
               (unsigned long)e.label, (unsigned long)e.value, (unsigned long)probe_entry,
               (unsigned long)sp);
}

static struct event run(enum command command, seL4_Word a, seL4_Word b)
{
    start(command, a, b);
    struct event e = wait_probe();
    if (e.fault) {
        restart_probe();
    }
    return e;
}

/* Let the probe run until it blocks, without waiting for a message. */
static void let_run(void)
{
    OK(seL4_TCB_SetPriority(seL4_CapInitThreadTCB, seL4_CapInitThreadTCB, PROBE_PRIORITY));
    for (int i = 0; i < 10; i++) {
        seL4_Yield();
    }
    OK(seL4_TCB_SetPriority(seL4_CapInitThreadTCB, seL4_CapInitThreadTCB, seL4_MaxPrio));
}

static void suspend(void) { OK(seL4_TCB_Suspend(probe.thread.tcb.cptr)); }
static void resume(void) { OK(seL4_TCB_Resume(probe.thread.tcb.cptr)); }

/* Messages waiting on an endpoint, without blocking. Returns the badge, or 0. */
static seL4_Word poll(seL4_CPtr endpoint)
{
    seL4_Word badge = 0;
    seL4_SetMR(0, 0);
    api_nbrecv(endpoint, &badge, reply_object.cptr);
    return badge;
}

/* ---------------------------------------------------------------------------
 * Set-up. The loader: sel4utils, told not to create the CSpace.
 * ------------------------------------------------------------------------ */

static void set_up(void)
{
    seL4_BootInfo *info = platsupport_get_bootinfo();
    simple_default_init_bootinfo(&simple, info);
    allocman_t *allocman = bootstrap_use_current_simple(&simple, POOL_SIZE, pool);
    ZF_LOGF_IF(allocman == NULL, "no allocator");
    allocman_make_vka(&vka, allocman);
    OK(sel4utils_bootstrap_vspace_with_bootinfo_leaky(&vspace, &vspace_data, simple_get_pd(&simple),
                                                      &vka, info));
    void *vaddr;
    reservation_t r = vspace_reserve_range(&vspace, VIRTUAL_POOL_SIZE, seL4_AllRights, 1, &vaddr);
    ZF_LOGF_IF(r.res == NULL, "no address space");
    bootstrap_configure_virtual_pool(allocman, vaddr, VIRTUAL_POOL_SIZE, simple_get_pd(&simple));

    OK(vka_alloc_endpoint(&vka, &harness));
    OK(vka_alloc_cnode_object(&vka, PROBE_CNODE_BITS, &cnode));
    if (config_set(CONFIG_KERNEL_MCS)) {
        OK(vka_alloc_reply(&vka, &reply_object));
    }

    seL4_CPtr fault = badged(harness.cptr, seL4_CapRights_new(1, 0, 0, 1), BADGE_FAULT);
    sel4utils_process_config_t config =
        process_config_default_simple(&simple, "probe", PROBE_PRIORITY);
    config = process_config_create_cnode(config, PROBE_CNODE_BITS); /* for the guard */
    config = process_config_cnode(config, cnode);                   /* use ours, unfilled */
    config = process_config_fault_cptr(config, fault);
    OK(sel4utils_configure_process_custom(&probe, &vka, &vspace, config));

    give(SLOT_HARNESS, badged(harness.cptr, seL4_CapRights_new(1, 0, 0, 1), BADGE_HARNESS),
         seL4_AllRights);
    if (!config_set(CONFIG_KERNEL_MCS)) {
        /* Without MCS the kernel looks the handler up in the thread's own CSpace. */
        give(SLOT_FAULT, fault, seL4_AllRights);
    }
    OK(sel4utils_spawn_process_v(&probe, &vka, &vspace, 0, NULL, 1));
    ZF_LOGF_IF(wait_probe().fault, "the probe did not start");
}

/* ---------------------------------------------------------------------------
 * Experiments
 * ------------------------------------------------------------------------ */

/* L: a process whose CSpace holds only what the loader put there. */
static void loader(void)
{
    struct event e = run(CMD_COUNT_CAPS, 0, 0);
    result("L1", "capabilities besides the harness and fault endpoints",
           e.value - (config_set(CONFIG_KERNEL_MCS) ? 1 : 2));

    vka_object_t tool;
    OK(vka_alloc_endpoint(&vka, &tool));
    seL4_CPtr cap = badged(tool.cptr, seL4_AllRights, 7);

    /* Copying needs a CNode capability: slot 1 is where sel4utils puts it. */
    e = run(CMD_COPY, 1, SLOT_HARNESS);
    result("L2", "copy without a CNode capability fails as an invalid capability",
           !e.fault && e.value == seL4_InvalidCapability);
    start_with_cap(CMD_RECEIVE_CAP, 0, 0, cap);
    e = wait_probe();
    result("L3", "capabilities received without a CNode capability", e.value);

    /* Controls: the same two actions work once it has one. */
    give(1, cnode.cptr, seL4_AllRights);
    e = run(CMD_COPY, 1, SLOT_HARNESS);
    result("L4", "copy with a CNode capability works", !e.fault && e.value == 0);
    take(SLOT_RECEIVE);
    start_with_cap(CMD_RECEIVE_CAP, 0, 0, cap);
    e = wait_probe();
    result("L5", "capabilities received with a CNode capability", e.value);
    take(SLOT_RECEIVE);
    take(1);
}

/* D: which capabilities a revoke reaches. */
static void derivation(void)
{
    vka_object_t frame, tool;
    OK(vka_alloc_frame(&vka, seL4_PageBits, &frame));
    OK(vka_alloc_endpoint(&vka, &tool));

    seL4_CPtr middle = copy(frame.cptr, seL4_AllRights);
    give(SLOT_A, middle, seL4_AllRights);
    revoke(middle);
    result("D1", "frame: copy of the intermediate copy survives its revocation", probe_has(SLOT_A));
    revoke(frame.cptr);
    result("D2", "frame: revoking the original leaves copies", probe_has(SLOT_A) + have(middle));

    seL4_CPtr first = badged(tool.cptr, seL4_AllRights, 5);
    seL4_CPtr second = badged(tool.cptr, seL4_AllRights, 6);
    give(SLOT_A, first, seL4_AllRights);
    OK(seL4_CNode_Copy(cnode.cptr, SLOT_B, PROBE_CNODE_BITS, cnode.cptr, SLOT_A, PROBE_CNODE_BITS,
                       seL4_AllRights));
    give(SLOT_RECEIVE, second, seL4_AllRights);
    revoke(first);
    result("D3", "endpoint: copies left after revoking the badged intermediate",
           probe_has(SLOT_A) + probe_has(SLOT_B));
    result("D4", "endpoint: another client's capability survives", probe_has(SLOT_RECEIVE));

    /* As a capDL loader leaves it: the monitor holds a copy, not the original. */
    seL4_CPtr copied = copy(tool.cptr, seL4_AllRights);
    seL4_CPtr third = badged(copied, seL4_AllRights, 8);
    give(SLOT_A, third, seL4_AllRights);
    revoke(third);
    result("D5", "endpoint: intermediate minted from a copy still revokes", !probe_has(SLOT_A));
    revoke(second);
}

/* B: the buffer slice, RC-001. The probe holds no frame capability. */
static void buffer(void)
{
    vka_object_t frame;
    seL4_CPtr pd = probe.pd.cptr;
    seL4_ARCH_VMAttributes attributes = seL4_ARCH_Default_VMAttributes;
    OK(vka_alloc_frame(&vka, seL4_PageBits, &frame));

    /* At boot: page tables for the buffer's address, and the monitor's mapping. */
    seL4_CPtr own = copy(frame.cptr, seL4_AllRights);
    seL4_CPtr client = copy(frame.cptr, seL4_AllRights);
    volatile seL4_Word *view =
        vspace_map_pages(&vspace, &own, NULL, seL4_AllRights, 1, seL4_PageBits, 1);
    ZF_LOGF_IF(view == NULL, "cannot map the buffer");
    OK(sel4utils_map_page_leaky(&vka, pd, client, (void *)BUFFER_VADDR, seL4_AllRights, 1));
    OK(seL4_ARCH_Page_Unmap(client));

    /* Install. */
    OK(seL4_ARCH_Page_Map(client, pd, BUFFER_VADDR, seL4_ReadWrite, attributes));
    ZF_LOGF_IF(run(CMD_WRITE, BUFFER_VADDR, SECRET).fault, "the grant did not work");
    result("B1", "monitor sees what the agent wrote", view[0] == SECRET);
    result("B2", "agent holds a capability to the buffer", run(CMD_COUNT_CAPS, 0, 0).value
           != (config_set(CONFIG_KERNEL_MCS) ? 1u : 2u));

    /* Narrow in place, with no moment without a mapping. */
    OK(seL4_ARCH_Page_Map(client, pd, BUFFER_VADDR, seL4_CanRead, attributes));
    result("B3", "narrowed to read: read works", run(CMD_READ, BUFFER_VADDR, 0).value == SECRET);
    struct event e = run(CMD_WRITE, BUFFER_VADDR, 1);
    result("B4", "narrowed to read: write faults", e.fault && e.label == seL4_Fault_VMFault);

    /* Write without read is not a mapping that the hardware offers. */
    OK(seL4_ARCH_Page_Map(client, pd, BUFFER_VADDR, seL4_CapRights_new(0, 0, 0, 1), attributes));
    result("B5", "mapped write-only: write faults", run(CMD_WRITE, BUFFER_VADDR, 1).fault);
    OK(seL4_ARCH_Page_Map(client, pd, BUFFER_VADDR, seL4_ReadWrite, attributes));

    /* Revoke: suspend, unmap, wipe, resume. The probe was waiting for a reply,
     * which the suspension cancels, so it asks again. */
    suspend();
    OK(seL4_ARCH_Page_Unmap(client));
    for (size_t i = 0; i < BIT(seL4_PageBits) / sizeof(seL4_Word); i++) {
        view[i] = 0;
    }
    resume();
    ZF_LOGF_IF(wait_probe().fault, "the probe did not resume");
    e = run(CMD_READ, BUFFER_VADDR, 0);
    result("B6", "after revoke: agent's read faults at the buffer",
           e.fault && e.label == seL4_Fault_VMFault && e.value == BUFFER_VADDR);
    OK(seL4_ARCH_Page_Map(client, pd, BUFFER_VADDR, seL4_CanRead, attributes));
    result("B7", "granted again: contents", run(CMD_READ, BUFFER_VADDR, 0).value);

    /* Deleting the mapped capability unmaps too. */
    OK(seL4_CNode_Delete(ROOT, client, DEPTH));
    result("B8", "after deleting the monitor's capability: read faults",
           run(CMD_READ, BUFFER_VADDR, 0).fault);
}

/* T: capabilities that reach the probe over IPC, and a mapping that is in use.
 * The probe has its CNode here, which the design never gives to an agent. */
static void transfer(seL4_CPtr cap)
{
    start_with_cap(CMD_RECEIVE_CAP, 0, 0, cap);
    ZF_LOGF_IF(wait_probe().value != 1 || !probe_has(SLOT_RECEIVE), "nothing was transferred");
}

static void transferred(void)
{
    vka_object_t frame, tool;
    OK(vka_alloc_frame(&vka, seL4_PageBits, &frame));
    OK(vka_alloc_endpoint(&vka, &tool));
    give(1, cnode.cptr, seL4_AllRights);

    seL4_CPtr middle = copy(frame.cptr, seL4_AllRights);
    transfer(middle);
    revoke(middle);
    result("T1", "frame sent over IPC survives revoking the copy it came from",
           probe_has(SLOT_RECEIVE));
    revoke(frame.cptr);
    result("T2", "frame sent over IPC survives revoking the original", probe_has(SLOT_RECEIVE));

    seL4_CPtr client = badged(tool.cptr, seL4_AllRights, 5);
    transfer(client);
    revoke(client);
    result("T3", "badged endpoint sent over IPC survives revoking the intermediate",
           probe_has(SLOT_RECEIVE));
    take(1);

    /* buffer() has made the page tables for this address. */
    seL4_CPtr mapped = copy(frame.cptr, seL4_AllRights);
    OK(seL4_ARCH_Page_Map(mapped, probe.pd.cptr, BUFFER_VADDR, seL4_ReadWrite,
                          seL4_ARCH_Default_VMAttributes));
    ZF_LOGF_IF(run(CMD_READ, BUFFER_VADDR, 0).fault, "the mapping does not work");
    revoke(frame.cptr);
    struct event e = run(CMD_READ, BUFFER_VADDR, 0);
    result("T4", "revoking the original removes a mapping in use",
           e.fault && e.label == seL4_Fault_VMFault && e.value == BUFFER_VADDR);
}

/* C: replacing one endpoint capability. */
static void cut_off(void)
{
    vka_object_t tool;
    OK(vka_alloc_endpoint(&vka, &tool));
    seL4_CapRights_t call = seL4_CapRights_new(1, 0, 0, 1); /* grant-reply and write */
    seL4_CPtr middle = badged(tool.cptr, call, 5);
    seL4_CPtr old = new_slot();

    give(SLOT_A, middle, seL4_AllRights);
    OK(seL4_CNode_Copy(cnode.cptr, SLOT_B, PROBE_CNODE_BITS, cnode.cptr, SLOT_A, PROBE_CNODE_BITS,
                       seL4_AllRights));

    /* The kernel has no atomic exchange for an endpoint capability. */
    seL4_CPtr reduced = copy(middle, seL4_NoRights);
    result("C0", "Rotate refuses an endpoint capability",
           seL4_CNode_Rotate(ROOT, old, DEPTH, seL4_NilData, cnode.cptr, SLOT_A, PROBE_CNODE_BITS,
                             seL4_NilData, ROOT, reduced, DEPTH) == seL4_IllegalOperation);

    /* So delete and copy, while the holder is suspended. */
    suspend();
    take(SLOT_A);
    give(SLOT_A, middle, seL4_NoRights);
    resume();
    ZF_LOGF_IF(wait_probe().fault, "the probe did not resume");

    struct event e = run(CMD_CALL, SLOT_A, 1);
    result("C1", "call through a capability without rights returns an error",
           !e.fault && e.value == 1000 + seL4_InvalidCapability);
    start(CMD_SEND, SLOT_B, 42);
    let_run();
    result("C2", "the copy made earlier still sends", poll(tool.cptr) == 5);
    wait_probe();
    revoke(middle);
    result("C3", "left after revoking the intermediate", probe_has(SLOT_A) + probe_has(SLOT_B));
    e = run(CMD_CALL, SLOT_A, 1);
    result("C4", "call through an empty slot returns the same error",
           !e.fault && e.value == 1000 + seL4_InvalidCapability);
}

/* M: messages, queues and calls. */
static void messages(void)
{
    vka_object_t tool;
    OK(vka_alloc_endpoint(&vka, &tool));
    seL4_CPtr middle = badged(tool.cptr, seL4_AllRights, 5);
    seL4_CPtr other = badged(tool.cptr, seL4_AllRights, 6);
    seL4_CapRights_t call = seL4_CapRights_new(1, 0, 0, 1);

    /* A client with read on the endpoint takes another client's message. */
    give(SLOT_A, middle, seL4_CanRead);
    start(CMD_RECV, SLOT_A, 0);
    let_run();
    seL4_SetMR(0, SECRET);
    seL4_NBSend(other, seL4_MessageInfo_new(0, 0, 0, 1));
    result("M1", "client with read receives another client's message", wait_probe().value == SECRET);
    revoke(middle);

    /* A capability for calls alone can also send without waiting. */
    give(SLOT_A, middle, call);
    start(CMD_SEND, SLOT_A, 1);
    let_run();
    result("M2", "capability issued for call also allows send", poll(tool.cptr) == 5);
    wait_probe();

    /* A blocked sender outlives its capability, unless something removes it. */
    start(CMD_SEND, SLOT_A, 1);
    let_run();
    revoke(middle);
    result("M3", "message from a blocked sender arrives after revocation", poll(tool.cptr) == 5);
    wait_probe();

    give(SLOT_A, middle, call);
    start(CMD_SEND, SLOT_A, 1);
    let_run();
    revoke(middle);
    OK(seL4_CNode_CancelBadgedSends(ROOT, middle, DEPTH));
    result("M4", "the same after CancelBadgedSends", poll(tool.cptr) == 5);
    result("M5", "the cancelled sender tries again, fails and goes on", !wait_probe().fault);

    give(SLOT_A, middle, call);
    start(CMD_SEND, SLOT_A, 1);
    let_run();
    suspend();
    revoke(middle);
    result("M6", "the same after suspending the sender", poll(tool.cptr) == 5);
    restart_probe();

    /* Suspending a caller cancels a call that had nothing to do with the
     * clean-up, and resuming it makes the call again. */
    give(SLOT_A, middle, call);
    start(CMD_CALL, SLOT_A, 1);
    let_run();
    ZF_LOGF_IF(poll(tool.cptr) != 5, "the call did not arrive");
    suspend();
    seL4_SetMR(0, 77);
    api_reply(reply_object.cptr, seL4_MessageInfo_new(0, 0, 0, 1)); /* goes nowhere */
    resume();
    let_run();
    result("M7", "the server gets the same call twice", poll(tool.cptr) == 5);
    seL4_SetMR(0, 88);
    api_reply(reply_object.cptr, seL4_MessageInfo_new(0, 0, 0, 1));
    result("M8", "the caller sees only the second reply", wait_probe().value == 88);
    revoke(middle);

    /* An untrusted server's reply after its caller has lost the capability. */
    give(SLOT_A, middle, call);
    start(CMD_CALL, SLOT_A, 1);
    let_run();
    ZF_LOGF_IF(poll(tool.cptr) != 5, "the call did not arrive");
    revoke(middle);
    seL4_SetMR(0, 99);
    api_reply(reply_object.cptr, seL4_MessageInfo_new(0, 0, 0, 1));
    result("M9", "without suspension a revoked caller still gets its reply",
           wait_probe().value == 99);
}

static UNUSED void set_priority(seL4_Word priority)
{
    OK(seL4_TCB_SetPriority(seL4_CapInitThreadTCB, seL4_CapInitThreadTCB, priority));
}

/* The kernel calls of a grant and a revocation, on objects the probe does not use. */
static void grant_and_revoke(seL4_CPtr endpoint, seL4_CPtr frame, seL4_CPtr middle)
{
    OK(seL4_CNode_Mint(ROOT, middle, DEPTH, ROOT, endpoint, DEPTH, seL4_AllRights, 9));
    give(SLOT_B, middle, seL4_CapRights_new(1, 0, 0, 1));
    OK(seL4_ARCH_Page_Map(frame, probe.pd.cptr, BUFFER_VADDR + BIT(seL4_PageBits), seL4_ReadWrite,
                          seL4_ARCH_Default_VMAttributes));
    OK(seL4_ARCH_Page_Unmap(frame));
    revoke(middle);
    OK(seL4_CNode_CancelBadgedSends(ROOT, middle, DEPTH));
    OK(seL4_CNode_Delete(ROOT, middle, DEPTH));
}

/* W: the remedy in question 7. The monitor does not suspend a domain, and relies
 * on its priority, unless it has to wait for a server. This half needs a timer
 * that takes the processor from a thread that never blocks. */
static void against_a_running_domain(seL4_CPtr endpoint, seL4_CPtr spare, seL4_CPtr middle)
{
#if defined(CONFIG_ARM_HYPERVISOR_SUPPORT) && !defined(CONFIG_PLAT_BCM2711)
    /* run.sh gives QEMU's Raspberry Pi 4 an interrupt controller that works. */
    (void)endpoint, (void)spare, (void)middle;
    for (int i = 1; i <= 5; i++) {
        printf("result W%d not tested: the timer does not preempt here\n", i);
    }
#else
    vka_object_t shared;
    seL4_CPtr pd = probe.pd.cptr;
    OK(vka_alloc_frame(&vka, seL4_PageBits, &shared));
    seL4_CPtr client = copy(shared.cptr, seL4_AllRights);
    volatile seL4_Word *view =
        vspace_map_pages(&vspace, &shared.cptr, NULL, seL4_AllRights, 1, seL4_PageBits, 1);
    ZF_LOGF_IF(view == NULL, "cannot map the buffer");
    OK(seL4_ARCH_Page_Map(client, pd, BUFFER_VADDR, seL4_ReadWrite,
                          seL4_ARCH_Default_VMAttributes));

    /* The probe counts in the buffer for as long as it runs. First the control:
     * at equal priority the timer lets it in between the monitor's calls. */
    start(CMD_SPIN, BUFFER_VADDR, 0);
    let_run();
    ZF_LOGF_IF(view[0] == 0, "the probe is not running");
    set_priority(PROBE_PRIORITY);
    seL4_Yield();
    seL4_Word before = view[0];
    seL4_Word rounds = 0;
    while (view[0] == before && rounds < 200000) {
        grant_and_revoke(endpoint, spare, middle);
        rounds++;
    }
    result("W1", "at equal priority a domain runs between the monitor's calls", view[0] != before);
    set_priority(seL4_MaxPrio);
    before = view[0];
    for (seL4_Word i = 0; i < 5 * rounds; i++) {
        grant_and_revoke(endpoint, spare, middle);
    }
    result("W2", "steps it takes during five times as many calls at the top priority",
           view[0] - before);

    /* Waiting for a server without blocking: yield at the server's priority. */
    set_priority(PROBE_PRIORITY + 1);
    before = view[0];
    for (int i = 0; i < 1000; i++) {
        seL4_Yield();
    }
    result("W3", "steps it takes while the monitor yields one priority above it", view[0] - before);
    set_priority(PROBE_PRIORITY);
    before = view[0];
    for (int i = 0; i < 5; i++) {
        seL4_Yield();
    }
    set_priority(seL4_MaxPrio);
    result("W4", "yielding to a thread that never blocks gives the processor back",
           view[0] != before);

    /* RC-001 against a running domain. */
    OK(seL4_ARCH_Page_Unmap(client));
    view[0] = 0;
    let_run();
    struct event e = wait_probe();
    result("W5", "buffer revoked without suspension: next access faults, the wipe holds",
           e.fault && e.label == seL4_Fault_VMFault && (e.value & ~0xful) == BUFFER_VADDR
           && view[0] == 0);
    restart_probe();
#endif
}

static void without_suspending(void)
{
    vka_object_t tool, spare;
    seL4_CPtr middle = new_slot();
    OK(vka_alloc_endpoint(&vka, &tool));
    OK(vka_alloc_frame(&vka, seL4_PageBits, &spare));
    against_a_running_domain(tool.cptr, spare.cptr, middle);

    /* A call in flight to one tool while access to another is taken away. */
    seL4_CPtr caller = badged(tool.cptr, seL4_AllRights, 5);
    give(SLOT_A, caller, seL4_CapRights_new(1, 0, 0, 1));
    start(CMD_CALL, SLOT_A, 1234);
    let_run();
    ZF_LOGF_IF(poll(tool.cptr) != 5, "the call did not arrive");
    grant_and_revoke(tool.cptr, spare.cptr, middle);
    let_run();
    seL4_SetMR(0, 77);
    api_reply(reply_object.cptr, seL4_MessageInfo_new(0, 0, 0, 1));
    let_run();
    /* Before the next wait_probe, because poll discards the reply it would need. */
    bool again = poll(tool.cptr) == 5;
    result("W6", "without suspension the caller gets the first reply", wait_probe().value == 77);
    result("W7", "and the server gets the call again", again);

    /* With suspension the call is repeated (M7). A request number survives it. */
    start(CMD_CALL, SLOT_A, 1234);
    let_run();
    ZF_LOGF_IF(poll(tool.cptr) != 5, "the call did not arrive");
    suspend();
    resume();
    let_run();
    result("W8", "a repeated call carries the same request number",
           poll(tool.cptr) == 5 && seL4_GetMR(0) == 1234);
    api_reply(reply_object.cptr, seL4_MessageInfo_new(0, 0, 0, 1));
    wait_probe();
    revoke(caller);
}

/* N: a server that holds calls needs a CNode to save them in. */
static void separate_cnode(void)
{
    vka_object_t replies;
    OK(vka_alloc_cnode_object(&vka, PROBE_CNODE_BITS, &replies));
    give(1, replies.cptr, seL4_AllRights);
    struct event e = run(CMD_COPY, 1, SLOT_HARNESS);
    result("N1", "with only a separate CNode, copying its own capability fails",
           !e.fault && e.value != 0);
    start_with_cap(CMD_RECEIVE_CAP, 0, 0, harness.cptr);
    e = wait_probe();
    result("N2", "control: it can receive one there if the sender has the grant right", e.value);
    take(1);
}

/* S, MCS only: stop a thread by taking its scheduling context away. */
static void stop_without_suspending(void)
{
#ifdef CONFIG_KERNEL_MCS
    vka_object_t tool;
    seL4_CPtr tcb = probe.thread.tcb.cptr;
    seL4_CPtr context = probe.thread.sched_context.cptr;
    OK(vka_alloc_endpoint(&vka, &tool));
    give(SLOT_A, badged(tool.cptr, seL4_CapRights_new(1, 0, 0, 1), 5), seL4_AllRights);

    start(CMD_CALL, SLOT_A, 1);
    let_run();
    ZF_LOGF_IF(poll(tool.cptr) != 5, "the call did not arrive");
    OK(seL4_SchedContext_UnbindObject(context, tcb));
    seL4_SetMR(0, 77);
    api_reply(reply_object.cptr, seL4_MessageInfo_new(0, 0, 0, 1));
    let_run();
    result("S1", "stopped caller runs after the reply", poll(harness.cptr) != 0);
    OK(seL4_SchedContext_Bind(context, tcb));
    result("S2", "once restored it gets the first reply", wait_probe().value == 77);
    result("S3", "the server gets the same call twice", poll(tool.cptr) == 5);
    take(SLOT_A);
    /* That poll used the reply object that held the probe's request. */
    start(CMD_NOTHING, 0, 0);
    let_run();
    result("S4", "a held call can be answered after its reply object is used to receive",
           poll(harness.cptr) != 0);
    restart_probe();
#else
    for (int i = 1; i <= 4; i++) {
        printf("result S%d not MCS\n", i);
    }
#endif
}

/* R, MCS only: a passive server, which runs on its caller's scheduling context. */
#ifdef CONFIG_KERNEL_MCS
struct server {
    sel4utils_thread_t thread;
    vka_object_t endpoint, hold, reply;
    volatile int stage; /* 1 before it waits for a call, 2 once it holds one */
};

static void serve_one_call(void *arg0, UNUSED void *arg1, UNUSED void *ipc_buffer)
{
    struct server *s = arg0;
    s->stage = 1;
    seL4_Recv(s->endpoint.cptr, NULL, s->reply.cptr);
    s->stage = 2;
    seL4_Wait(s->hold.cptr, NULL); /* holds the call, and the caller's context */
    seL4_TCB_Suspend(s->thread.tcb.cptr);
}

/* Start a server, make it passive, and let the probe's call reach it. */
static void hold_a_call(struct server *s)
{
    OK(vka_alloc_endpoint(&vka, &s->endpoint));
    OK(vka_alloc_notification(&vka, &s->hold));
    OK(vka_alloc_reply(&vka, &s->reply));
    sel4utils_thread_config_t config = thread_config_priority(thread_config_new(&simple),
                                                              PROBE_PRIORITY);
    config.sched_params = sched_params_round_robin(config.sched_params, &simple, 0,
                                                   CONFIG_BOOT_THREAD_TIME_SLICE * US_IN_MS);
    OK(sel4utils_configure_thread_config(&vka, &vspace, &vspace, config, &s->thread));
    OK(sel4utils_start_thread(&s->thread, serve_one_call, s, NULL, 1));
    let_run();
    ZF_LOGF_IF(s->stage != 1, "the server did not start");
    OK(seL4_SchedContext_UnbindObject(s->thread.sched_context.cptr, s->thread.tcb.cptr));

    give(SLOT_A, badged(s->endpoint.cptr, seL4_CapRights_new(1, 0, 0, 1), 5), seL4_AllRights);
    start(CMD_CALL, SLOT_A, 1);
    let_run();
    take(SLOT_A); /* so that a repeated call fails and the probe reports it */
    ZF_LOGF_IF(s->stage != 2 || poll(harness.cptr) != 0, "the call was not held");
}
#endif

static void passive_server(void)
{
#ifdef CONFIG_KERNEL_MCS
    static struct server first, second;
    seL4_CPtr context = probe.thread.sched_context.cptr;

    hold_a_call(&first);
    suspend();
    resume();
    let_run();
    result("R1", "caller of a passive server runs after suspend and resume",
           poll(harness.cptr) != 0);
    OK(seL4_SchedContext_UnbindObject(context, first.thread.tcb.cptr));
    OK(seL4_SchedContext_Bind(context, probe.thread.tcb.cptr));
    result("R2", "the server had its scheduling context; given back, the caller goes on",
           wait_probe().value == 1000 + seL4_InvalidCapability);

    hold_a_call(&second);
    OK(seL4_CNode_Delete(ROOT, second.reply.cptr, DEPTH));
    let_run();
    result("R3", "deleting the reply object lets the caller run at once", poll(harness.cptr) != 0);
    suspend();
    resume();
    result("R4", "but its context is back, so after suspend and resume it goes on",
           wait_probe().value == 1000 + seL4_InvalidCapability);
#else
    for (int i = 1; i <= 4; i++) {
        printf("result R%d not MCS\n", i);
    }
#endif
}

int main(void)
{
    set_up();
    printf("experiment: %s, %s\n", STRINGIFY(CONFIG_SEL4_ARCH),
           config_set(CONFIG_KERNEL_MCS) ? "MCS" : "not MCS");
    loader();
    derivation();
    buffer();
    transferred();
    cut_off();
    messages();
    without_suspending();
    separate_cnode();
    stop_without_suspending();
    passive_server();
    printf("experiment: done\n");
    seL4_TCB_Suspend(seL4_CapInitThreadTCB);
    return 0;
}
