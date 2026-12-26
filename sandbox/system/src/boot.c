/*
 * Root task: creates the protection domains, then becomes the monitor.
 *
 * SKELETON. The first implementation uses a custom root task; the reference
 * design moves to capDL (docs/spec/sandbox.md). Each domain's CSpace holds only
 * what this file and loader.c put there. The networked tools are in the agent image
 * (boot_agent.c). The sel4utils loader is too large for the trusted base, and the monitor keeps the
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

static struct agentic_monitor monitor;

static bool is_tool_server(agentic_pd_id_t pd)
{
    return pd == PD_FILE_STORE || pd == PD_SANITISER || pd == PD_CREDENTIAL_STORE
           || pd == PD_CODE_EXEC;
}

int main(void)
{
    static const char *const names[PD_COUNT] = {
        "supervisor",   "agent",        "next client",      "narrow client",
        "spare client", "store client", "cred client",      "fs",
        "file-store",   "sanitiser",    "credential-store", "code-exec",
        "crowd 0",      "crowd 1",      "crowd 2",          "crowd 3",
    };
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
    /* A label on a tool taints whoever is minted `call` on it. These return nothing
     * labelled in a reply, so they have none. */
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
    /* Its buffers taint their readers, who still have to be able to call it. */
    ok = ok && agentic_add_object(&monitor, AGENTIC_KIND_TOOL, 0, LABEL_CREDENTIALS,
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
    agentic_load_store(OBJECT_VAULT, scripted, VAULT_VADDR, 0x5ec4e7ul);
    agentic_load_store(OBJECT_WORKSPACE, scripted, WORKSPACE_VADDR, 0);
    for (int i = 0; i < ENDPOINT_GRANTS; i++) {
        agentic_plat_add_slot(agentic_load_slot());
    }
    agentic_load_tool_server(PD_FILE_STORE, OBJECT_FILES, names[PD_FILE_STORE], "file-store",
                             reports);
    agentic_load_tool_server(PD_SANITISER, OBJECT_SANITISER, names[PD_SANITISER], "sanitiser",
                             reports);
    agentic_load_tool_server(PD_CREDENTIAL_STORE, OBJECT_CREDENTIAL_STORE,
                             names[PD_CREDENTIAL_STORE], "credential-store", reports);
    agentic_load_tool_server(PD_CODE_EXEC, OBJECT_CODE_EXEC, names[PD_CODE_EXEC], "code-exec",
                             reports);
    agentic_load_tool_buffer(OBJECT_FS_BUF_0, PD_FILE_STORE, scripted, FS_BUF0_VADDR);
    agentic_load_tool_buffer(OBJECT_FS_BUF_1, PD_FILE_STORE, scripted, FS_BUF1_VADDR);
    agentic_load_tool_buffer(OBJECT_CRED_BUF_0, PD_CREDENTIAL_STORE, scripted, CRED_BUF0_VADDR);
    agentic_load_tool_buffer(OBJECT_CRED_BUF_1, PD_CREDENTIAL_STORE, scripted, CRED_BUF1_VADDR);
    agentic_load_tool_buffer(OBJECT_SAN_BUF_0, PD_SANITISER, scripted, SAN_BUF0_VADDR);
    agentic_load_tool_buffer(OBJECT_EXEC_BUF_0, PD_CODE_EXEC, scripted, EXEC_BUF0_VADDR);
    agentic_load_tool_buffer(OBJECT_EXEC_BUF_1, PD_CODE_EXEC, scripted, EXEC_BUF1_VADDR);
    agentic_load_sink(PD_SANITISER, PD_FS);
    agentic_load_give(PD_FS, SLOT_SERVE, agentic_load_tool(OBJECT_IDLE_TOOL, PD_FS), receive, 0);
    /* Fill the send slot of FS's first grant, so that the check can make an install
     * fail after it has filled the call slot. */
    agentic_load_give(PD_FS, SLOT_SEND(1), reports, seL4_NoRights, 0);

    printf("monitor: ready\n");
    for (int pd = PD_COUNT - 1; pd >= 0; pd--) {
        agentic_load_start(pd, is_tool_server(pd));
    }
    agentic_serve(&monitor, control);
    return 0;
}
