/*
 * Root task: creates the protection domains, then becomes the monitor.
 *
 * SKELETON. The first implementation uses a custom root task; the reference
 * design moves to capDL (docs/spec/sandbox.md). It uses sel4utils to load processes, which is too large
 * for the trusted base, and which gives every process capabilities to its own
 * CNode, VSpace and TCB. An agent must not have those: with them it can copy
 * capabilities and resume itself. The real loader has to leave them out.
 */

#include <stdio.h>

#include <allocman/bootstrap.h>
#include <allocman/vka.h>
#include <sel4/sel4.h>
#include <sel4platsupport/bootinfo.h>
#include <sel4utils/process.h>
#include <sel4utils/sel4_zf_logif.h>
#include <sel4utils/vspace.h>
#include <simple-default/simple-default.h>
#include <simple/simple.h>
#include <utils/zf_log.h>
#include <vka/object.h>
#include <vspace/vspace.h>

#include <agentic/serve.h>

/* The system description. supervisor/src/main.c uses the same identifiers. */
enum { PD_SUPERVISOR = 0, PD_AGENT = 1 };
#define LABEL_CREDENTIALS ((agentic_label_t)1)

#define POOL_SIZE (BIT(seL4_PageBits) * 10)
#define VIRTUAL_POOL_SIZE (BIT(seL4_PageBits) * 100)

static char pool[POOL_SIZE];
static sel4utils_alloc_data_t vspace_data;
static simple_t simple;
static vka_t vka;
static vspace_t vspace;
static struct agentic_monitor monitor;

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

static void create(sel4utils_process_t *process, agentic_pd_id_t pd, const char *image,
                   uint8_t priority)
{
    sel4utils_process_config_t config = process_config_default_simple(&simple, image, priority);
    int error = sel4utils_configure_process_custom(process, &vka, &vspace, config);
    ZF_LOGF_IFERR(error, "cannot create %s", image);
    NAME_THREAD(process->thread.tcb.cptr, image);
    agentic_plat_set_tcb(pd, process->thread.tcb.cptr);
}

/* `endpoint` is a slot in the process's own CSpace, or 0 for no argument. */
static void start(sel4utils_process_t *process, seL4_CPtr endpoint)
{
    char strings[1][WORD_STRING_SIZE];
    char *argv[1];
    int argc = endpoint == 0 ? 0 : 1;

    sel4utils_create_word_args(strings, argv, argc, endpoint);
    int error = sel4utils_spawn_process_v(process, &vka, &vspace, argc, argv, 1);
    ZF_LOGF_IFERR(error, "cannot start a process");
}

int main(void)
{
    static sel4utils_process_t supervisor;
    static sel4utils_process_t agent;
    vka_object_t control = {0};
    cspacepath_t control_path;

    set_up_allocators();

    agentic_init(&monitor);
    bool ok = agentic_add_pd(&monitor) && agentic_add_pd(&monitor)
              && agentic_add_object(&monitor, AGENTIC_KIND_STORE, LABEL_CREDENTIALS,
                                    AGENTIC_LABEL_ALL, AGENTIC_NO_SERVER);
    ZF_LOGF_IF(!ok, "the system description does not fit the monitor");

    int error = vka_alloc_endpoint(&vka, &control);
    ZF_LOGF_IFERR(error, "cannot create the control endpoint");
    vka_cspace_make_path(&vka, control.cptr, &control_path);

    create(&supervisor, PD_SUPERVISOR, "supervisor", seL4_MaxPrio - 1);
    create(&agent, PD_AGENT, "agent", seL4_MaxPrio - 2);

    /* Only the supervisor gets the control endpoint. Calling needs write, and
     * grant-reply for the monitor to answer. */
    seL4_CPtr slot = sel4utils_mint_cap_to_process(&supervisor, control_path,
                                                   seL4_CapRights_new(1, 0, 0, 1), 1);
    ZF_LOGF_IF(slot == 0, "cannot give the supervisor its endpoint");

    printf("monitor: ready\n");
    start(&agent, 0);
    start(&supervisor, slot);
    agentic_serve(&monitor, control.cptr);
    return 0;
}
