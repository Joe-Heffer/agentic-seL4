/*
 * Root task: creates the protection domains, then becomes the monitor.
 *
 * SKELETON. The first implementation uses a custom root task; the reference
 * design moves to capDL (docs/spec/sandbox.md). Each domain's CSpace holds only
 * what this file puts there. Still missing: stores and most tools. The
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
#include <agentic/tool.h>

#define POOL_SIZE (BIT(seL4_PageBits) * 64)
#define VIRTUAL_POOL_SIZE (BIT(seL4_PageBits) * 512)
#define PRIORITY_SUPERVISOR (AGENTIC_PRIORITY_TOOL + 1)
#define PRIORITY_AGENT (AGENTIC_PRIORITY_TOOL - 1)
/* Below the others, so that when it runs, they have all blocked. The check relies
 * on this to know that a call has been made. */
#define PRIORITY_NEXT_CLIENT (PRIORITY_AGENT - 1)
#define ENDPOINT_GRANTS 4 /* live at once, for the whole system */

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

/* `extra_bits` is the size of a second CNode that the domain's addresses reach. */
static void create(agentic_pd_id_t pd, const char *name, const char *image, uint8_t priority,
                   seL4_CPtr fault, int extra_bits)
{
    int error = vka_alloc_cnode_object(&vka, CSPACE_BITS, &cnodes[pd]);
    ZF_LOGF_IFERR(error, "cannot create a CSpace for %s", name);

    /* sel4utils adds capabilities to a CSpace only if it creates it, so give it
     * ours. The size has to be set first, for the guard. */
    sel4utils_process_config_t config = process_config_default_simple(&simple, image, priority);
    config = process_config_create_cnode(config, CSPACE_BITS + extra_bits);
    config = process_config_cnode(config, cnodes[pd]);
    config = process_config_fault_cptr(config, fault);
    error = sel4utils_configure_process_custom(&processes[pd], &vka, &vspace, config);
    ZF_LOGF_IFERR(error, "cannot create %s", name);
    NAME_THREAD(processes[pd].thread.tcb.cptr, name);
    agentic_plat_set_tcb(pd, processes[pd].thread.tcb.cptr);
}

/* Let the monitor put endpoint capabilities in a domain's CSpace. */
static void accept_grants(agentic_pd_id_t pd)
{
    agentic_plat_set_cspace(pd, cnodes[pd].cptr, CSPACE_BITS, SLOT_GRANT(0));
}

/* A page that the monitor and a tool server both see. Returns the monitor's view. */
static void *share_mailbox(agentic_pd_id_t server)
{
    vka_object_t frame;
    seL4_CPtr copy = new_slot();
    int error = vka_alloc_frame(&vka, seL4_PageBits, &frame);
    ZF_LOGF_IFERR(error, "cannot create a mailbox");
    error = seL4_CNode_Copy(seL4_CapInitThreadCNode, copy, seL4_WordBits, seL4_CapInitThreadCNode,
                            frame.cptr, seL4_WordBits, seL4_AllRights);
    ZF_LOGF_IFERR(error, "cannot copy a frame capability");

    void *view = vspace_map_pages(&vspace, &frame.cptr, NULL, seL4_AllRights, 1, seL4_PageBits, 1);
    ZF_LOGF_IF(view == NULL, "cannot map a mailbox for the monitor");
    reservation_t r = vspace_reserve_range_at(&processes[server].vspace, (void *)MAILBOX_VADDR,
                                              BIT(seL4_PageBits), seL4_AllRights, 1);
    ZF_LOGF_IF(r.res == NULL, "the mailbox's address is in use");
    error = vspace_map_pages_at_vaddr(&processes[server].vspace, &copy, NULL,
                                      (void *)MAILBOX_VADDR, 1, seL4_PageBits, r);
    ZF_LOGF_IFERR(error, "cannot map a mailbox for its server");
    return view;
}

/* A tool's endpoint, and how the monitor reaches its server: a mailbox, and a
 * notification bound to the server's thread, to which the server has no capability. */
static seL4_CPtr create_tool(agentic_object_id_t object, agentic_pd_id_t server)
{
    vka_object_t endpoint, notification;
    seL4_CPtr signal = new_slot();
    int error = vka_alloc_endpoint(&vka, &endpoint);
    ZF_LOGF_IFERR(error, "cannot create a tool's endpoint");
    error = vka_alloc_notification(&vka, &notification);
    ZF_LOGF_IFERR(error, "cannot create a notification");
    error = seL4_CNode_Mint(seL4_CapInitThreadCNode, signal, seL4_WordBits,
                            seL4_CapInitThreadCNode, notification.cptr, seL4_WordBits,
                            seL4_CanWrite, AGENTIC_TOOL_MONITOR_BADGE);
    ZF_LOGF_IFERR(error, "cannot badge a notification");
    error = seL4_TCB_BindNotification(processes[server].thread.tcb.cptr, notification.cptr);
    ZF_LOGF_IFERR(error, "cannot bind a notification");
    agentic_plat_set_endpoint(object, endpoint.cptr, signal, share_mailbox(server));
    return endpoint.cptr;
}

/* A tool server receives on its endpoint and saves the callers it answers later
 * in a separate CNode (tools/common/main.c). */
static void create_tool_server(agentic_pd_id_t pd, agentic_object_id_t object, const char *name,
                               const char *image, seL4_CPtr reports)
{
    vka_object_t replies;
    int error = vka_alloc_cnode_object(&vka, AGENTIC_TOOL_CLIENT_BITS, &replies);
    ZF_LOGF_IFERR(error, "cannot create a reply CNode");

    create(pd, name, image, AGENTIC_PRIORITY_TOOL, reports, AGENTIC_TOOL_CLIENT_BITS);
    give(pd, TOOL_SLOT_FAULT, reports, seL4_CapRights_new(1, 0, 0, 1), BADGE_FAULT(pd));
    give(pd, TOOL_SLOT_ENDPOINT, create_tool(object, pd), seL4_CanRead, 0);
    give(pd, TOOL_SLOT_REPLIES, replies.cptr, seL4_AllRights, 0);
    error = seL4_CNode_Copy(replies.cptr, 0, AGENTIC_TOOL_CLIENT_BITS,
                            seL4_CapInitThreadCNode, replies.cptr, seL4_WordBits, seL4_AllRights);
    ZF_LOGF_IFERR(error, "cannot give %s its reply CNode", name);
}

/* Let a domain have the buffer or store, without giving it access yet. */
static void add_frame(agentic_object_id_t object, seL4_CPtr original, agentic_pd_id_t pd,
                      seL4_Word vaddr)
{
    seL4_CPtr vspace_root = processes[pd].pd.cptr;
    seL4_CPtr frame = new_slot();
    int error = seL4_CNode_Copy(seL4_CapInitThreadCNode, frame, seL4_WordBits,
                                seL4_CapInitThreadCNode, original, seL4_WordBits, seL4_AllRights);
    ZF_LOGF_IFERR(error, "cannot copy a frame capability");

    /* Page_Map replaces whatever is mapped at the address without an error, so
     * keep the library away from it. */
    reservation_t r = vspace_reserve_range_at(&processes[pd].vspace, (void *)vaddr,
                                              BIT(seL4_PageBits), seL4_AllRights, 1);
    ZF_LOGF_IF(r.res == NULL, "the frame's address is in use");

    /* Mapping it once creates the page tables, which stay. */
    error = sel4utils_map_page_leaky(&vka, vspace_root, frame, (void *)vaddr, seL4_CanRead, 1);
    ZF_LOGF_IFERR(error, "cannot create page tables for a frame");
    error = seL4_X86_Page_Unmap(frame);
    ZF_LOGF_IFERR(error, "cannot unmap a frame");
    agentic_plat_set_frame(object, pd, frame, vspace_root, vaddr);
}

static bool is_tool_server(agentic_pd_id_t pd)
{
    return pd == PD_FILE_STORE || pd == PD_SANITISER || pd == PD_CREDENTIAL_STORE
           || pd == PD_CODE_EXEC;
}

static void create_buffer(agentic_object_id_t object, agentic_pd_id_t server)
{
    vka_object_t frame;
    int error = vka_alloc_frame(&vka, seL4_PageBits, &frame);
    ZF_LOGF_IFERR(error, "cannot create a buffer");

    for (agentic_pd_id_t pd = 0; pd < PD_COUNT; pd++) {
        if (pd != PD_SUPERVISOR && !is_tool_server(pd)) {
            add_frame(object, frame.cptr, pd, BUFFER_VADDR);
        }
    }
    void *view = vspace_map_pages(&vspace, &frame.cptr, NULL, seL4_AllRights, 1, seL4_PageBits, 1);
    ZF_LOGF_IF(view == NULL, "cannot map a buffer for the monitor");
    agentic_plat_set_buffer(object, view);

    /* The core takes the server's mapping as given (agentic_add_object). */
    bool ok = agentic_plat_map(server, object, AGENTIC_RIGHT_READ | AGENTIC_RIGHT_WRITE);
    ZF_LOGF_IF(!ok, "cannot map a buffer for its server");
}

static void create_store(agentic_object_id_t object, seL4_Word vaddr, seL4_Word initial_word)
{
    vka_object_t frame;
    int error = vka_alloc_frame(&vka, seL4_PageBits, &frame);
    ZF_LOGF_IFERR(error, "cannot create a store");

    for (agentic_pd_id_t pd = 0; pd < PD_COUNT; pd++) {
        if (pd != PD_SUPERVISOR && !is_tool_server(pd)) {
            add_frame(object, frame.cptr, pd, vaddr);
        }
    }
    volatile seL4_Word *view =
        vspace_map_pages(&vspace, &frame.cptr, NULL, seL4_AllRights, 1, seL4_PageBits, 1);
    ZF_LOGF_IF(view == NULL, "cannot map a store for the monitor");
    view[0] = initial_word;
    agentic_plat_set_store(object);
}

static void create_tool_buffer(agentic_object_id_t object, agentic_pd_id_t server,
                               seL4_Word buf_index, seL4_Word client_vaddr)
{
    vka_object_t frame;
    seL4_CPtr server_copy = new_slot();
    int error = vka_alloc_frame(&vka, seL4_PageBits, &frame);
    ZF_LOGF_IFERR(error, "cannot create a tool buffer");

    for (agentic_pd_id_t pd = 0; pd < PD_COUNT; pd++) {
        if (pd != PD_SUPERVISOR && !is_tool_server(pd)) {
            add_frame(object, frame.cptr, pd, client_vaddr);
        }
    }
    error = seL4_CNode_Copy(seL4_CapInitThreadCNode, server_copy, seL4_WordBits,
                            seL4_CapInitThreadCNode, frame.cptr, seL4_WordBits, seL4_AllRights);
    ZF_LOGF_IFERR(error, "cannot copy a tool buffer frame");

    void *server_vaddr = (void *)(TOOL_BUFFERS_VADDR + buf_index * BIT(seL4_PageBits));
    reservation_t r = vspace_reserve_range_at(&processes[server].vspace, server_vaddr,
                                              BIT(seL4_PageBits), seL4_AllRights, 1);
    ZF_LOGF_IF(r.res == NULL, "the tool buffer's address is in use");
    error = vspace_map_pages_at_vaddr(&processes[server].vspace, &server_copy, NULL, server_vaddr,
                                      1, seL4_PageBits, r);
    ZF_LOGF_IFERR(error, "cannot map a tool buffer for server %u", server);

    void *view = vspace_map_pages(&vspace, &frame.cptr, NULL, seL4_AllRights, 1, seL4_PageBits, 1);
    ZF_LOGF_IF(view == NULL, "cannot map a tool buffer for the monitor");
    agentic_plat_set_buffer(object, view);
}

static void create_sanitiser_sink(void)
{
    vka_object_t frame;
    seL4_CPtr reader_copy = new_slot();
    int error = vka_alloc_frame(&vka, seL4_PageBits, &frame);
    ZF_LOGF_IFERR(error, "cannot create the sanitiser sink");

    error = seL4_CNode_Copy(seL4_CapInitThreadCNode, reader_copy, seL4_WordBits,
                            seL4_CapInitThreadCNode, frame.cptr, seL4_WordBits, seL4_AllRights);
    ZF_LOGF_IFERR(error, "cannot copy the sanitiser sink frame");

    reservation_t sr = vspace_reserve_range_at(&processes[PD_SANITISER].vspace,
                                               (void *)SAN_SINK_VADDR, BIT(seL4_PageBits),
                                               seL4_AllRights, 1);
    ZF_LOGF_IF(sr.res == NULL, "the sanitiser sink's address is in use");
    error = vspace_map_pages_at_vaddr(&processes[PD_SANITISER].vspace, &frame.cptr, NULL,
                                      (void *)SAN_SINK_VADDR, 1, seL4_PageBits, sr);
    ZF_LOGF_IFERR(error, "cannot map the sanitiser sink for the sanitiser");

    reservation_t rr = vspace_reserve_range_at(&processes[PD_FS].vspace, (void *)SAN_SINK_VADDR,
                                               BIT(seL4_PageBits), seL4_CanRead, 1);
    ZF_LOGF_IF(rr.res == NULL, "the sanitiser sink's observer address is in use");
    error = vspace_map_pages_at_vaddr(&processes[PD_FS].vspace, &reader_copy, NULL,
                                      (void *)SAN_SINK_VADDR, 1, seL4_PageBits, rr);
    ZF_LOGF_IFERR(error, "cannot map the sanitiser sink for observation");
}

int main(void)
{
    static const char *const names[PD_COUNT] = {
        "supervisor",   "agent",        "next client",      "narrow client",
        "spare client", "store client", "cred client",      "fs",
        "file-store",   "sanitiser",    "credential-store", "code-exec",
    };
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
    /* Tools have an empty label until question 10 `mint` tainting is implemented. */
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_TOOL, 0, 0, PD_FILE_STORE);
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_TOOL, 0, 0, PD_FS);
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_SANITISER, 0, AGENTIC_LABEL_ALL,
                                  PD_SANITISER);
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_STORE, LABEL_CREDENTIALS,
                                  AGENTIC_LABEL_ALL, AGENTIC_NO_SERVER);
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_STORE, 0, AGENTIC_LABEL_ALL,
                                  AGENTIC_NO_SERVER);
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_BUFFER, 0, AGENTIC_LABEL_ALL,
                                  PD_FILE_STORE);
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_BUFFER, 0, AGENTIC_LABEL_ALL,
                                  PD_FILE_STORE);
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_TOOL, 0, AGENTIC_LABEL_ALL,
                                  PD_CREDENTIAL_STORE);
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_BUFFER, LABEL_CREDENTIALS,
                                  AGENTIC_LABEL_ALL, PD_CREDENTIAL_STORE);
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_BUFFER, LABEL_CREDENTIALS,
                                  AGENTIC_LABEL_ALL, PD_CREDENTIAL_STORE);
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_BUFFER, LABEL_CREDENTIALS,
                                  AGENTIC_LABEL_ALL, PD_SANITISER);
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_TOOL, 0, 0, PD_CODE_EXEC);
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_BUFFER, 0, AGENTIC_LABEL_ALL,
                                  PD_CODE_EXEC);
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_BUFFER, 0, AGENTIC_LABEL_ALL,
                                  PD_CODE_EXEC);
    ZF_LOGF_IF(!ok, "the system description does not fit the monitor");

    error = vka_alloc_endpoint(&vka, &control);
    ZF_LOGF_IFERR(error, "cannot create the control endpoint");
    error = vka_alloc_endpoint(&vka, &reports);
    ZF_LOGF_IFERR(error, "cannot create the reports endpoint");

    /* Only the supervisor gets the control endpoint. A fault in the supervisor
     * goes to the kernel's debug output. */
    create(PD_SUPERVISOR, names[PD_SUPERVISOR], "supervisor", PRIORITY_SUPERVISOR, seL4_CapNull,
           0);
    give(PD_SUPERVISOR, SLOT_CONTROL, control.cptr, call, 1);
    give(PD_SUPERVISOR, SLOT_REPORTS, reports.cptr, receive, 0);

    for (agentic_pd_id_t pd = 0; pd < PD_COUNT; pd++) {
        if (pd != PD_SUPERVISOR && !is_tool_server(pd)) {
            vka_object_t commands;
            error = vka_alloc_endpoint(&vka, &commands);
            ZF_LOGF_IFERR(error, "cannot create a commands endpoint");
            uint8_t priority = pd == PD_FS ? AGENTIC_PRIORITY_TOOL
                               : pd == PD_NEXT_CLIENT ? PRIORITY_NEXT_CLIENT
                                                      : PRIORITY_AGENT;
            create(pd, names[pd], "agent", priority, reports.cptr, 0);
            accept_grants(pd);
            /* Without MCS the kernel looks for the fault handler here. */
            give(pd, SLOT_FAULT, reports.cptr, call, BADGE_FAULT(pd));
            give(pd, SLOT_REPORTS, reports.cptr, send, BADGE_REPORT(pd));
            give(pd, SLOT_COMMANDS, commands.cptr, receive, 0);
            give(PD_SUPERVISOR, SLOT_COMMANDS_TO(pd), commands.cptr, send, 0);
        }
    }
    create_buffer(OBJECT_SHM, PD_FS);
    create_store(OBJECT_VAULT, VAULT_VADDR, 0x5ec4e7ul);
    create_store(OBJECT_WORKSPACE, WORKSPACE_VADDR, 0);
    for (int i = 0; i < ENDPOINT_GRANTS; i++) {
        agentic_plat_add_slot(new_slot());
    }
    create_tool_server(PD_FILE_STORE, OBJECT_FILES, names[PD_FILE_STORE], "file-store",
                       reports.cptr);
    create_tool_server(PD_SANITISER, OBJECT_SANITISER, names[PD_SANITISER], "sanitiser",
                       reports.cptr);
    create_tool_server(PD_CREDENTIAL_STORE, OBJECT_CREDENTIAL_STORE, names[PD_CREDENTIAL_STORE],
                       "credential-store", reports.cptr);
    create_tool_server(PD_CODE_EXEC, OBJECT_CODE_EXEC, names[PD_CODE_EXEC], "code-exec",
                       reports.cptr);
    create_tool_buffer(OBJECT_FS_BUF_0, PD_FILE_STORE, 0, FS_BUF0_VADDR);
    create_tool_buffer(OBJECT_FS_BUF_1, PD_FILE_STORE, 1, FS_BUF1_VADDR);
    create_tool_buffer(OBJECT_CRED_BUF_0, PD_CREDENTIAL_STORE, 0, CRED_BUF0_VADDR);
    create_tool_buffer(OBJECT_CRED_BUF_1, PD_CREDENTIAL_STORE, 1, CRED_BUF1_VADDR);
    create_tool_buffer(OBJECT_SAN_BUF_0, PD_SANITISER, 0, SAN_BUF0_VADDR);
    create_tool_buffer(OBJECT_EXEC_BUF_0, PD_CODE_EXEC, 0, EXEC_BUF0_VADDR);
    create_tool_buffer(OBJECT_EXEC_BUF_1, PD_CODE_EXEC, 1, EXEC_BUF1_VADDR);
    create_sanitiser_sink();

    give(PD_FS, SLOT_SERVE, create_tool(OBJECT_IDLE_TOOL, PD_FS), receive, 0);
    /* Fill the slot of FS's first grant, so that the check can make an install fail
     * after its first kernel call. */
    give(PD_FS, SLOT_GRANT(1), reports.cptr, seL4_NoRights, 0);

    printf("monitor: ready\n");
    for (int pd = PD_COUNT - 1; pd >= 0; pd--) {
        bool tool = is_tool_server(pd);
        char arguments[6][WORD_STRING_SIZE];
        char *tool_argv[6];
        if (tool) {
            seL4_Word buf_count = pd == PD_SANITISER ? 1 : 2;
            seL4_Word sink_vaddr = pd == PD_SANITISER ? SAN_SINK_VADDR : 0;
            sel4utils_create_word_args(arguments, tool_argv, 6, TOOL_ADDRESS(TOOL_SLOT_ENDPOINT),
                                       TOOL_ADDRESS(TOOL_SLOT_REPLIES), MAILBOX_VADDR,
                                       TOOL_BUFFERS_VADDR, buf_count, sink_vaddr);
        }
        error = sel4utils_spawn_process_v(&processes[pd], &vka, &vspace, tool ? 6 : 0,
                                          tool ? tool_argv : NULL, 1);
        ZF_LOGF_IFERR(error, "cannot start %s", names[pd]);
    }
    agentic_serve(&monitor, control.cptr);
    return 0;
}
