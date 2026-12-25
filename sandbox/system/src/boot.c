/*
 * Root task: creates the protection domains, then becomes the monitor.
 *
 * SKELETON. The first implementation uses a custom root task; the reference
 * design moves to capDL (docs/spec/sandbox.md). Each domain's CSpace holds only
 * what this file puts there. Still missing: stores, tools and sanitisers. The
 * sel4utils loader is too large for the trusted base, and the monitor keeps the
 * root task's authority over all memory.
 */

#include <stdio.h>

#include <allocman/bootstrap.h>
#include <allocman/vka.h>
#include <sel4/sel4.h>
#include <sel4platsupport/bootinfo.h>
#include <sel4utils/mapping.h>
#include <sel4utils/process.h>
#include <sel4utils/sel4_zf_logif.h>
#include <sel4utils/vspace.h>
#include <simple-default/simple-default.h>
#include <simple/simple.h>
#include <utils/zf_log.h>
#include <vka/object.h>
#include <vspace/vspace.h>

#include <agentic/platform.h>
#include <agentic/serve.h>
#include <agentic/system.h>

#define POOL_SIZE (BIT(seL4_PageBits) * 20)
#define VIRTUAL_POOL_SIZE (BIT(seL4_PageBits) * 200)

static char pool[POOL_SIZE];
static sel4utils_alloc_data_t vspace_data;
static simple_t simple;
static vka_t vka;
static vspace_t vspace;
static struct agentic_monitor monitor;
static sel4utils_process_t processes[PD_COUNT];
static vka_object_t cnodes[PD_COUNT];

static void set_up_allocators(void)
{
    seL4_BootInfo *info = platsupport_get_bootinfo();
    ZF_LOGF_IF(info == NULL, "no boot info");
    simple_default_init_bootinfo(&simple, info);

    allocman_t *allocman = bootstrap_use_current_simple(&simple, POOL_SIZE, pool);
    ZF_LOGF_IF(allocman == NULL, "cannot create the allocator");
    allocman_make_vka(&vka, allocman);

    int error = sel4utils_bootstrap_vspace_with_bootinfo_leaky(
        &vspace, &vspace_data, simple_get_pd(&simple), &vka, info);
    ZF_LOGF_IFERR(error, "cannot set up the address space");

    void *vaddr;
    reservation_t r = vspace_reserve_range(&vspace, VIRTUAL_POOL_SIZE, seL4_AllRights, 1, &vaddr);
    ZF_LOGF_IF(r.res == NULL, "cannot reserve memory for the allocator");
    bootstrap_configure_virtual_pool(allocman, vaddr, VIRTUAL_POOL_SIZE, simple_get_pd(&simple));
}

static seL4_CPtr new_slot(void)
{
    seL4_CPtr slot;
    ZF_LOGF_IFERR(vka_cspace_alloc(&vka, &slot), "no slots left");
    return slot;
}

/* The only function that puts a capability in a domain's CSpace. */
static void give(agentic_pd_id_t pd, seL4_Word slot, seL4_CPtr endpoint, seL4_CapRights_t rights,
                 seL4_Word badge)
{
    int error = seL4_CNode_Mint(cnodes[pd].cptr, slot, CSPACE_BITS, seL4_CapInitThreadCNode,
                                endpoint, seL4_WordBits, rights, badge);
    ZF_LOGF_IFERR(error, "cannot give domain %u a capability", pd);
}

static void create(agentic_pd_id_t pd, const char *name, const char *image, uint8_t priority,
                   seL4_CPtr fault)
{
    int error = vka_alloc_cnode_object(&vka, CSPACE_BITS, &cnodes[pd]);
    ZF_LOGF_IFERR(error, "cannot create a CSpace for %s", name);

    /* sel4utils adds capabilities to a CSpace only if it creates it, so give it
     * ours. The size has to be set first, for the guard. */
    sel4utils_process_config_t config = process_config_default_simple(&simple, image, priority);
    config = process_config_create_cnode(config, CSPACE_BITS);
    config = process_config_cnode(config, cnodes[pd]);
    config = process_config_fault_cptr(config, fault);
    error = sel4utils_configure_process_custom(&processes[pd], &vka, &vspace, config);
    ZF_LOGF_IFERR(error, "cannot create %s", name);
    NAME_THREAD(processes[pd].thread.tcb.cptr, name);
    agentic_plat_set_tcb(pd, processes[pd].thread.tcb.cptr);
}

/* Let a domain have the buffer, without giving it access yet. */
static void add_frame(agentic_object_id_t object, seL4_CPtr original, agentic_pd_id_t pd)
{
    seL4_CPtr vspace_root = processes[pd].pd.cptr;
    seL4_CPtr frame = new_slot();
    int error = seL4_CNode_Copy(seL4_CapInitThreadCNode, frame, seL4_WordBits,
                                seL4_CapInitThreadCNode, original, seL4_WordBits, seL4_AllRights);
    ZF_LOGF_IFERR(error, "cannot copy a frame capability");

    /* Page_Map replaces whatever is mapped at the address without an error, so
     * keep the library away from it. */
    reservation_t r = vspace_reserve_range_at(&processes[pd].vspace, (void *)BUFFER_VADDR,
                                              BIT(seL4_PageBits), seL4_AllRights, 1);
    ZF_LOGF_IF(r.res == NULL, "the buffer's address is in use");

    /* Mapping it once creates the page tables, which stay. */
    error = sel4utils_map_page_leaky(&vka, vspace_root, frame, (void *)BUFFER_VADDR, seL4_CanRead,
                                     1);
    ZF_LOGF_IFERR(error, "cannot create page tables for a buffer");
    error = seL4_X86_Page_Unmap(frame);
    ZF_LOGF_IFERR(error, "cannot unmap a buffer");
    agentic_plat_set_frame(object, pd, frame, vspace_root, BUFFER_VADDR);
}

static void create_buffer(agentic_object_id_t object, agentic_pd_id_t server)
{
    vka_object_t frame;
    int error = vka_alloc_frame(&vka, seL4_PageBits, &frame);
    ZF_LOGF_IFERR(error, "cannot create a buffer");

    for (agentic_pd_id_t pd = 0; pd < PD_COUNT; pd++) {
        if (pd != PD_SUPERVISOR) {
            add_frame(object, frame.cptr, pd);
        }
    }
    void *view = vspace_map_pages(&vspace, &frame.cptr, NULL, seL4_AllRights, 1, seL4_PageBits, 1);
    ZF_LOGF_IF(view == NULL, "cannot map a buffer for the monitor");
    agentic_plat_set_buffer(object, view);

    /* The core takes the server's mapping as given (agentic_add_object). */
    bool ok = agentic_plat_map(server, object, AGENTIC_RIGHT_READ | AGENTIC_RIGHT_WRITE);
    ZF_LOGF_IF(!ok, "cannot map a buffer for its server");
}

int main(void)
{
    static const char *const names[PD_COUNT] = {"supervisor", "agent", "next client", "fs"};
    const seL4_CapRights_t receive = seL4_CanRead;
    const seL4_CapRights_t send = seL4_CanWrite;
    /* Calling needs write, and grant-reply for the other side to answer. */
    const seL4_CapRights_t call = seL4_CapRights_new(1, 0, 0, 1);
    vka_object_t control = {0};
    vka_object_t reports = {0};
    int error;

    set_up_allocators();

    agentic_init(&monitor);
    bool ok = true;
    for (int pd = 0; pd < PD_COUNT; pd++) {
        ok = ok && agentic_add_pd(&monitor);
    }
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_BUFFER, LABEL_CREDENTIALS,
                                  AGENTIC_LABEL_ALL, PD_FS);
    ZF_LOGF_IF(!ok, "the system description does not fit the monitor");

    error = vka_alloc_endpoint(&vka, &control);
    ZF_LOGF_IFERR(error, "cannot create the control endpoint");
    error = vka_alloc_endpoint(&vka, &reports);
    ZF_LOGF_IFERR(error, "cannot create the reports endpoint");

    /* Only the supervisor gets the control endpoint. A fault in the supervisor
     * goes to the kernel's debug output. */
    create(PD_SUPERVISOR, names[PD_SUPERVISOR], "supervisor", seL4_MaxPrio - 1, seL4_CapNull);
    give(PD_SUPERVISOR, SLOT_CONTROL, control.cptr, call, 1);
    give(PD_SUPERVISOR, SLOT_REPORTS, reports.cptr, receive, 0);

    for (agentic_pd_id_t pd = 0; pd < PD_COUNT; pd++) {
        if (pd != PD_SUPERVISOR) {
            vka_object_t commands;
            error = vka_alloc_endpoint(&vka, &commands);
            ZF_LOGF_IFERR(error, "cannot create a commands endpoint");
            create(pd, names[pd], "agent", seL4_MaxPrio - 2, reports.cptr);
            /* Without MCS the kernel looks for the fault handler here. */
            give(pd, SLOT_FAULT, reports.cptr, call, BADGE_FAULT(pd));
            give(pd, SLOT_REPORTS, reports.cptr, send, BADGE_REPORT(pd));
            give(pd, SLOT_COMMANDS, commands.cptr, receive, 0);
            give(PD_SUPERVISOR, SLOT_COMMANDS_TO(pd), commands.cptr, send, 0);
        }
    }
    create_buffer(OBJECT_SHM, PD_FS);

    printf("monitor: ready\n");
    for (int pd = PD_COUNT - 1; pd >= 0; pd--) {
        error = sel4utils_spawn_process_v(&processes[pd], &vka, &vspace, 0, NULL, 1);
        ZF_LOGF_IFERR(error, "cannot start %s", names[pd]);
    }
    agentic_serve(&monitor, control.cptr);
    return 0;
}
