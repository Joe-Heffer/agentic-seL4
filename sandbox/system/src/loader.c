/*
 * Loader: creates protection domains, tool endpoints, buffers and stores for a root task.
 * The sandbox image (boot.c) and the scenario image (evaluation/sel4/boot.c) share
 * it. Each domain's CSpace holds only what agentic_load_give puts there.
 */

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

#include <agentic/arch.h>
#include <agentic/loader.h>
#include <agentic/platform.h>
#include <agentic/serve.h>
#include <agentic/system.h>
#include <agentic/tool.h>
#include <agentic/uart.h>

#define POOL_SIZE (BIT(seL4_PageBits) * 64)
#define VIRTUAL_POOL_SIZE (BIT(seL4_PageBits) * 512)

#define TOOL_ARGUMENTS 8 /* as tools/common/main.c reads them */

static char pool[POOL_SIZE];
static sel4utils_alloc_data_t vspace_data;
static simple_t simple;
static vka_t vka;
static vspace_t vspace;
static sel4utils_process_t processes[AGENTIC_MAX_PDS];
static vka_object_t cnodes[AGENTIC_MAX_PDS];

/* What a tool server is told about at its start, besides its endpoint. */
static struct {
    seL4_Word buffers; /* at TOOL_BUFFERS_VADDR, without gaps */
    bool sink;         /* at SINK_VADDR */
    bool link;         /* at LINK_VADDR */
} tool_pages[AGENTIC_MAX_PDS];

/* What wakes a tool server or the network domain. */
static seL4_CPtr notifications[AGENTIC_MAX_PDS];

void agentic_load_init(void)
{
    seL4_BootInfo *info = platsupport_get_bootinfo();
    ZF_LOGF_IF(info == NULL, "no boot info");
    simple_default_init_bootinfo(&simple, info);

    allocman_t *allocman = bootstrap_use_current_simple(&simple, POOL_SIZE, pool);
    ZF_LOGF_IF(allocman == NULL, "cannot create the allocator");
    allocman_make_vka(&vka, allocman);

    int error = sel4utils_bootstrap_vspace_with_bootinfo_leaky(&vspace, &vspace_data,
                                                               simple_get_pd(&simple), &vka, info);
    ZF_LOGF_IFERR(error, "cannot set up the address space");

    void *vaddr;
    reservation_t r = vspace_reserve_range(&vspace, VIRTUAL_POOL_SIZE, seL4_AllRights, 1, &vaddr);
    ZF_LOGF_IF(r.res == NULL, "cannot reserve memory for the allocator");
    bootstrap_configure_virtual_pool(allocman, vaddr, VIRTUAL_POOL_SIZE, simple_get_pd(&simple));
}

seL4_CPtr agentic_load_slot(void)
{
    seL4_CPtr slot;
    ZF_LOGF_IFERR(vka_cspace_alloc(&vka, &slot), "no slots left");
    return slot;
}

/* The only function that puts a capability in a domain's CSpace. */
void agentic_load_give(agentic_pd_id_t pd, seL4_Word slot, seL4_CPtr cap, seL4_CapRights_t rights,
                       seL4_Word badge)
{
    int error = seL4_CNode_Mint(cnodes[pd].cptr, slot, CSPACE_BITS, seL4_CapInitThreadCNode, cap,
                                seL4_WordBits, rights, badge);
    ZF_LOGF_IFERR(error, "cannot give domain %u a capability", pd);
}

/* `extra_bits` is the size of a second CNode that the domain's addresses reach. */
void agentic_load_domain(agentic_pd_id_t pd, const char *name, const char *image, uint8_t priority,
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
void agentic_load_accept_grants(agentic_pd_id_t pd)
{
    agentic_plat_set_cspace(pd, cnodes[pd].cptr, CSPACE_BITS, SLOT_GRANT(0));
}

static seL4_CPtr new_frame(void)
{
    vka_object_t frame;
    int error = vka_alloc_frame(&vka, seL4_PageBits, &frame);
    ZF_LOGF_IFERR(error, "cannot create a frame");
    return frame.cptr;
}

seL4_CPtr agentic_load_memory_at(seL4_Word paddr)
{
    vka_object_t frame;
    int error = vka_alloc_frame_at(&vka, seL4_PageBits, paddr, &frame);
    ZF_LOGF_IFERR(error, "cannot get the page at 0x%lx", (unsigned long)paddr);
    return frame.cptr;
}

static seL4_CPtr copy_frame(seL4_CPtr original)
{
    seL4_CPtr copy = agentic_load_slot();
    int error = seL4_CNode_Copy(seL4_CapInitThreadCNode, copy, seL4_WordBits,
                                seL4_CapInitThreadCNode, original, seL4_WordBits, seL4_AllRights);
    ZF_LOGF_IFERR(error, "cannot copy a frame capability");
    return copy;
}

static void *map_for_monitor(seL4_CPtr frame)
{
    void *view = vspace_map_pages(&vspace, &frame, NULL, seL4_AllRights, 1, seL4_PageBits, 1);
    ZF_LOGF_IF(view == NULL, "cannot map a frame for the monitor");
    return view;
}

static void map_page(agentic_pd_id_t pd, seL4_CPtr original, seL4_Word vaddr,
                     seL4_CapRights_t rights, bool cacheable)
{
    seL4_CPtr copy = copy_frame(original);
    reservation_t r = vspace_reserve_range_at(&processes[pd].vspace, (void *)vaddr,
                                              BIT(seL4_PageBits), rights, cacheable);
    ZF_LOGF_IF(r.res == NULL, "address 0x%lx of domain %u is in use", vaddr, pd);
    int error = vspace_map_pages_at_vaddr(&processes[pd].vspace, &copy, NULL, (void *)vaddr, 1,
                                          seL4_PageBits, r);
    ZF_LOGF_IFERR(error, "cannot map a page for domain %u", pd);
}

/* Give a domain a page for good. The monitor cannot take it away. */
static void map_for_good(agentic_pd_id_t pd, seL4_CPtr original, seL4_Word vaddr,
                         seL4_CapRights_t rights)
{
    map_page(pd, original, vaddr, rights, true);
}

void agentic_load_give_memory(agentic_pd_id_t pd, seL4_CPtr frame, seL4_Word vaddr)
{
    map_for_good(pd, frame, vaddr, seL4_AllRights);
}

/* A page that the monitor and a tool server both see. Returns the monitor's view. */
static void *share_mailbox(agentic_pd_id_t server)
{
    seL4_CPtr frame = new_frame();
    map_for_good(server, frame, MAILBOX_VADDR, seL4_AllRights);
    return map_for_monitor(frame);
}

/* A tool's endpoint, and how the monitor reaches its server: a mailbox, and a
 * notification bound to the server's thread, to which the server has no capability. */
seL4_CPtr agentic_load_tool(agentic_object_id_t object, agentic_pd_id_t server)
{
    vka_object_t endpoint, notification;
    seL4_CPtr signal = agentic_load_slot();
    int error = vka_alloc_endpoint(&vka, &endpoint);
    ZF_LOGF_IFERR(error, "cannot create a tool's endpoint");
    error = vka_alloc_notification(&vka, &notification);
    ZF_LOGF_IFERR(error, "cannot create a notification");
    error = seL4_CNode_Mint(seL4_CapInitThreadCNode, signal, seL4_WordBits, seL4_CapInitThreadCNode,
                            notification.cptr, seL4_WordBits, seL4_CanWrite,
                            AGENTIC_TOOL_MONITOR_BADGE);
    ZF_LOGF_IFERR(error, "cannot badge a notification");
    error = seL4_TCB_BindNotification(processes[server].thread.tcb.cptr, notification.cptr);
    ZF_LOGF_IFERR(error, "cannot bind a notification");
    notifications[server] = notification.cptr;
    agentic_plat_set_endpoint(object, endpoint.cptr, signal, share_mailbox(server));
    return endpoint.cptr;
}

/* A tool server receives on its endpoint and saves the callers it answers later
 * in a separate CNode (tools/common/main.c). */
seL4_CPtr agentic_load_tool_server(agentic_pd_id_t pd, agentic_object_id_t object, const char *name,
                                   const char *image, seL4_CPtr reports)
{
    vka_object_t replies;
    int error = vka_alloc_cnode_object(&vka, AGENTIC_TOOL_CLIENT_BITS, &replies);
    ZF_LOGF_IFERR(error, "cannot create a reply CNode");

    agentic_load_domain(pd, name, image, AGENTIC_PRIORITY_TOOL, reports, AGENTIC_TOOL_CLIENT_BITS);
    agentic_load_give(pd, TOOL_SLOT_FAULT, reports, seL4_CapRights_new(1, 0, 0, 1),
                      BADGE_FAULT(pd));
    seL4_CPtr endpoint = agentic_load_tool(object, pd);
    agentic_load_give(pd, TOOL_SLOT_ENDPOINT, endpoint, seL4_CanRead, 0);
    agentic_load_give(pd, TOOL_SLOT_REPLIES, replies.cptr, seL4_AllRights, 0);
    error = seL4_CNode_Copy(replies.cptr, 0, AGENTIC_TOOL_CLIENT_BITS, seL4_CapInitThreadCNode,
                            replies.cptr, seL4_WordBits, seL4_AllRights);
    ZF_LOGF_IFERR(error, "cannot give %s its reply CNode", name);
    return endpoint;
}

/* Let a domain have the buffer or store, without giving it access yet. */
static void add_frame(agentic_object_id_t object, seL4_CPtr original, agentic_pd_id_t pd,
                      seL4_Word vaddr)
{
    seL4_CPtr vspace_root = processes[pd].pd.cptr;
    seL4_CPtr frame = copy_frame(original);

    /* Page_Map replaces whatever is mapped at the address without an error, so
     * keep the library away from it. */
    reservation_t r = vspace_reserve_range_at(&processes[pd].vspace, (void *)vaddr,
                                              BIT(seL4_PageBits), seL4_AllRights, 1);
    ZF_LOGF_IF(r.res == NULL, "the frame's address is in use");

    /* Mapping it once creates the page tables, which stay. */
    int error = sel4utils_map_page_leaky(&vka, vspace_root, frame, (void *)vaddr, seL4_CanRead, 1);
    ZF_LOGF_IFERR(error, "cannot create page tables for a frame");
    error = agentic_arch_unmap(frame);
    ZF_LOGF_IFERR(error, "cannot unmap a frame");
    agentic_plat_set_frame(object, pd, frame, vspace_root, vaddr);
}

static seL4_CPtr shared_frame(agentic_object_id_t object, uint32_t domains, seL4_Word vaddr)
{
    seL4_CPtr frame = new_frame();
    for (agentic_pd_id_t pd = 0; pd < AGENTIC_MAX_PDS; pd++) {
        if ((domains & BIT(pd)) != 0) {
            add_frame(object, frame, pd, vaddr);
        }
    }
    return frame;
}

void agentic_load_buffer(agentic_object_id_t object, agentic_pd_id_t server, uint32_t domains,
                         seL4_Word vaddr)
{
    seL4_CPtr frame = shared_frame(object, domains, vaddr);
    agentic_plat_set_buffer(object, map_for_monitor(frame));

    /* The core takes the server's mapping as given (agentic_add_object). */
    bool ok = agentic_plat_map(server, object, AGENTIC_RIGHT_READ | AGENTIC_RIGHT_WRITE);
    ZF_LOGF_IF(!ok, "cannot map a buffer for its server");
}

void agentic_load_tool_buffer(agentic_object_id_t object, agentic_pd_id_t server, uint32_t domains,
                              seL4_Word vaddr)
{
    seL4_CPtr frame = shared_frame(object, domains, vaddr);
    seL4_Word index = tool_pages[server].buffers++;
    ZF_LOGF_IF(index >= AGENTIC_TOOL_BUFFERS, "too many buffers for domain %u", server);
    map_for_good(server, frame, TOOL_BUFFERS_VADDR + index * AGENTIC_TOOL_BUF_SIZE, seL4_AllRights);
    agentic_plat_set_buffer(object, map_for_monitor(frame));
}

void *agentic_load_store(agentic_object_id_t object, uint32_t domains, seL4_Word vaddr,
                         seL4_Word first_word)
{
    void *view = map_for_monitor(shared_frame(object, domains, vaddr));
    *(volatile seL4_Word *)view = first_word;
    agentic_plat_set_store(object);
    return view;
}

void agentic_load_sink(agentic_pd_id_t server, agentic_pd_id_t reader)
{
    seL4_CPtr frame = new_frame();
    map_for_good(server, frame, SINK_VADDR, seL4_AllRights);
    map_for_good(reader, frame, SINK_VADDR, seL4_CanRead);
    tool_pages[server].sink = true;
}

/* On pc99 the port is a capability to I/O ports, and on Arm a page of device memory. */
seL4_CPtr agentic_load_uart(void)
{
#ifdef CONFIG_ARCH_ARM
    return agentic_load_memory_at(UART_PADDR);
#else
    seL4_CPtr port = agentic_load_slot();
    int error =
        seL4_X86_IOPortControl_Issue(seL4_CapIOPortControl, UART_FIRST_PORT, UART_FIRST_PORT + 7,
                                     seL4_CapInitThreadCNode, port, seL4_WordBits);
    ZF_LOGF_IFERR(error, "cannot get the serial port");
    return port;
#endif
}

void agentic_load_give_uart(agentic_pd_id_t pd, seL4_Word slot, seL4_CPtr port)
{
#ifdef CONFIG_ARCH_ARM
    (void)slot;
    map_page(pd, port, UART_VADDR, seL4_AllRights, false);
#else
    agentic_load_give(pd, slot, port, seL4_AllRights, 0);
#endif
}

seL4_Word agentic_load_view_uart(seL4_CPtr port)
{
#ifdef CONFIG_ARCH_ARM
    seL4_CPtr copy = copy_frame(port);
    void *view = vspace_map_pages(&vspace, &copy, NULL, seL4_AllRights, 1, seL4_PageBits, 0);
    ZF_LOGF_IF(view == NULL, "cannot map the serial port for the root task");
    return (seL4_Word)view;
#else
    return port;
#endif
}

static seL4_CPtr uart_interrupt(void)
{
    seL4_CPtr irq = agentic_load_slot();
#ifdef CONFIG_ARCH_ARM
    int error = seL4_IRQControl_GetTrigger(seL4_CapIRQControl, UART_IRQ, 0 /* level */,
                                           seL4_CapInitThreadCNode, irq, seL4_WordBits);
#else
    /* An ISA interrupt: edge triggered and active high. Any free vector will do. */
    int error = seL4_IRQControl_GetIOAPIC(seL4_CapIRQControl, seL4_CapInitThreadCNode, irq,
                                          seL4_WordBits, 0, UART_IRQ_PIN, 0, 0, 0);
#endif
    ZF_LOGF_IFERR(error, "cannot get the serial port's interrupt");
    return irq;
}

seL4_CPtr agentic_load_events(agentic_pd_id_t pd)
{
    vka_object_t events;
    int error = vka_alloc_notification(&vka, &events);
    ZF_LOGF_IFERR(error, "cannot create a notification");
    notifications[pd] = events.cptr;
    return events.cptr;
}

void agentic_load_network(agentic_pd_id_t pd, const char *name, const char *image,
                          seL4_CPtr reports)
{
    seL4_CPtr events = agentic_load_events(pd);
    seL4_CPtr irq = uart_interrupt(), signal = agentic_load_slot();
    int error =
        seL4_CNode_Mint(seL4_CapInitThreadCNode, signal, seL4_WordBits, seL4_CapInitThreadCNode,
                        events, seL4_WordBits, seL4_CanWrite, NETWORK_EVENT_IRQ);
    ZF_LOGF_IFERR(error, "cannot badge a notification");
    error = seL4_IRQHandler_SetNotification(irq, signal);
    ZF_LOGF_IFERR(error, "cannot direct the interrupt");

    agentic_load_domain(pd, name, image, AGENTIC_PRIORITY_TOOL, reports, 0);
    agentic_load_give(pd, SLOT_FAULT, reports, seL4_CapRights_new(1, 0, 0, 1), BADGE_FAULT(pd));
    agentic_load_give_uart(pd, NETWORK_SLOT_UART, agentic_load_uart());
    agentic_load_give(pd, NETWORK_SLOT_IRQ, irq, seL4_AllRights, 0);
    agentic_load_give(pd, NETWORK_SLOT_EVENTS, events, seL4_CanRead, 0);
}

/* Each side can write one page and signal the other. Neither can block the other, and
 * the page a request comes from tells the network domain which service it is for. */
void agentic_load_link(agentic_pd_id_t server, agentic_pd_id_t network,
                       enum agentic_link_service service)
{
    seL4_CPtr request = new_frame(), answer = new_frame();
    seL4_Word far = NETWORK_LINK_VADDR(service);

    map_for_good(server, request, LINK_VADDR, seL4_AllRights);
    map_for_good(network, request, far, seL4_CanRead);
    map_for_good(server, answer, LINK_VADDR + BIT(seL4_PageBits), seL4_CanRead);
    map_for_good(network, answer, far + BIT(seL4_PageBits), seL4_AllRights);
    agentic_load_give(server, TOOL_SLOT_NETWORK, notifications[network], seL4_CanWrite,
                      NETWORK_EVENT_LINK(service));
    agentic_load_give(network, NETWORK_SLOT_WAKE(service), notifications[server], seL4_CanWrite,
                      AGENTIC_TOOL_LINK_BADGE);
    tool_pages[server].link = true;
}

seL4_CPtr agentic_load_tcb(agentic_pd_id_t pd)
{
    return processes[pd].thread.tcb.cptr;
}

seL4_CPtr agentic_load_endpoint(void)
{
    vka_object_t endpoint;
    int error = vka_alloc_endpoint(&vka, &endpoint);
    ZF_LOGF_IFERR(error, "cannot create an endpoint");
    return endpoint.cptr;
}

void agentic_load_start(agentic_pd_id_t pd, bool tool)
{
    char arguments[TOOL_ARGUMENTS][WORD_STRING_SIZE];
    char *argv[TOOL_ARGUMENTS];

    sel4utils_create_word_args(arguments, argv, TOOL_ARGUMENTS, TOOL_ADDRESS(TOOL_SLOT_ENDPOINT),
                               TOOL_ADDRESS(TOOL_SLOT_REPLIES), MAILBOX_VADDR, TOOL_BUFFERS_VADDR,
                               tool_pages[pd].buffers, tool_pages[pd].sink ? SINK_VADDR : 0ul,
                               tool_pages[pd].link ? LINK_VADDR : 0ul,
                               tool_pages[pd].link ? TOOL_ADDRESS(TOOL_SLOT_NETWORK) : 0ul);
    int error = sel4utils_spawn_process_v(&processes[pd], &vka, &vspace, tool ? TOOL_ARGUMENTS : 0,
                                          tool ? argv : NULL, 1);
    ZF_LOGF_IFERR(error, "cannot start domain %u", pd);
}
