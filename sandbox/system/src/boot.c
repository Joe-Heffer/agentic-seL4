/*
 * Root task: creates the protection domains, then becomes the monitor.
 *
 * SKELETON. The first implementation uses a custom root task; the reference
 * design moves to capDL (docs/spec/sandbox.md). Each domain's CSpace holds only
 * what this file and loader.c put there. Still missing: stores and most tools. The
 * sel4utils loader is too large for the trusted base, and the monitor keeps the
 * root task's authority over all memory.
 */

#include <stdio.h>

#include <sel4/sel4.h>
#include <utils/util.h>
#include <utils/zf_log.h>
#include <utils/zf_log_if.h>

#include <agentic/loader.h>
#include <agentic/platform.h>
#include <agentic/serve.h>
#include <agentic/system.h>

/* Below the others, so that when it runs, they have all blocked. The check relies
 * on this to know that a call has been made. */
#define PRIORITY_NEXT_CLIENT (PRIORITY_AGENT - 1)
#define ENDPOINT_GRANTS 4 /* live at once, for the whole system */

static struct agentic_monitor monitor;

static bool is_tool_server(agentic_pd_id_t pd)
{
    return pd == PD_FILE_STORE || pd == PD_SANITISER;
}

int main(void)
{
    static const char *const names[PD_COUNT] = {"supervisor",    "agent",       "next client",
                                                "narrow client", "spare client", "fs",
                                                "file-store",    "sanitiser"};
    const seL4_CapRights_t receive = seL4_CanRead;
    const seL4_CapRights_t send = seL4_CanWrite;
    /* Calling needs write, and grant-reply for the other side to answer. */
    const seL4_CapRights_t call = seL4_CapRights_new(1, 0, 0, 1);

    agentic_load_init();

    agentic_init(&monitor);
    bool ok = true;
    for (int pd = 0; pd < PD_COUNT; pd++) {
        ok = ok && agentic_add_pd(&monitor);
    }
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_BUFFER, LABEL_CREDENTIALS,
                                  AGENTIC_LABEL_ALL, PD_FS);
    /* Tools have an empty label, and an empty clearance to match it. */
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_TOOL, 0, 0, PD_FILE_STORE);
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_TOOL, 0, 0, PD_FS);
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_SANITISER, 0, AGENTIC_LABEL_ALL,
                                  PD_SANITISER);
    ZF_LOGF_IF(!ok, "the system description does not fit the monitor");

    seL4_CPtr control = agentic_load_endpoint();
    seL4_CPtr reports = agentic_load_endpoint();

    /* Only the supervisor gets the control endpoint. A fault in the supervisor
     * goes to the kernel's debug output. */
    agentic_load_domain(PD_SUPERVISOR, names[PD_SUPERVISOR], "supervisor", PRIORITY_SUPERVISOR,
                        seL4_CapNull, 0);
    agentic_load_give(PD_SUPERVISOR, SLOT_CONTROL, control, call, 1);
    agentic_load_give(PD_SUPERVISOR, SLOT_REPORTS, reports, receive, 0);

    uint32_t scripted = 0;
    for (agentic_pd_id_t pd = 0; pd < PD_COUNT; pd++) {
        if (pd != PD_SUPERVISOR && !is_tool_server(pd)) {
            seL4_CPtr commands = agentic_load_endpoint();
            uint8_t priority = pd == PD_FS ? AGENTIC_PRIORITY_TOOL
                               : pd == PD_NEXT_CLIENT ? PRIORITY_NEXT_CLIENT
                                                      : PRIORITY_AGENT;
            agentic_load_domain(pd, names[pd], "agent", priority, reports, 0);
            agentic_load_accept_grants(pd);
            scripted |= BIT(pd);
            /* Without MCS the kernel looks for the fault handler here. */
            agentic_load_give(pd, SLOT_FAULT, reports, call, BADGE_FAULT(pd));
            agentic_load_give(pd, SLOT_REPORTS, reports, send, BADGE_REPORT(pd));
            agentic_load_give(pd, SLOT_COMMANDS, commands, receive, 0);
            agentic_load_give(PD_SUPERVISOR, SLOT_COMMANDS_TO(pd), commands, send, 0);
        }
    }
    agentic_load_buffer(OBJECT_SHM, PD_FS, scripted, BUFFER_VADDR);
    for (int i = 0; i < ENDPOINT_GRANTS; i++) {
        agentic_plat_add_slot(agentic_load_slot());
    }
    agentic_load_tool_server(PD_FILE_STORE, OBJECT_FILES, names[PD_FILE_STORE], "file-store",
                             reports);
    agentic_load_tool_server(PD_SANITISER, OBJECT_SANITISER, names[PD_SANITISER], "sanitiser",
                             reports);
    agentic_load_give(PD_FS, SLOT_SERVE, agentic_load_tool(OBJECT_IDLE_TOOL, PD_FS), receive, 0);
    /* Fill the slot of FS's first grant, so that the check can make an install fail
     * after its first kernel call. */
    agentic_load_give(PD_FS, SLOT_GRANT(1), reports, seL4_NoRights, 0);

    printf("monitor: ready\n");
    for (int pd = PD_COUNT - 1; pd >= 0; pd--) {
        agentic_load_start(pd, is_tool_server(pd));
    }
    agentic_serve(&monitor, control);
    return 0;
}
