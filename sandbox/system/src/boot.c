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

static const char *const names[PD_COUNT] = {
    [PD_SUPERVISOR] = "supervisor",
    [PD_AGENT] = "agent",
    [PD_NEXT_CLIENT] = "next client",
    [PD_NARROW_CLIENT] = "narrow client",
    [PD_SPARE_CLIENT] = "spare client",
    [PD_STORE_CLIENT] = "store client",
    [PD_CRED_CLIENT] = "cred client",
    [PD_FS] = "fs",
    [PD_FILE_STORE] = "file-store",
    [PD_SANITISER] = "sanitiser",
    [PD_CREDENTIAL_STORE] = "credential-store",
    [PD_CODE_EXEC] = "code-exec",
    [PD_CROWD] = "crowd 0",
    [PD_CROWD + 1] = "crowd 1",
    [PD_CROWD + 2] = "crowd 2",
    [PD_CROWD + 3] = "crowd 3",
};

/* A label on a tool taints whoever is minted `call` on it. These return nothing
 * labelled in a reply, so they have none. */
static const struct {
    agentic_kind_t kind;
    agentic_label_t label;
    agentic_label_t clearance;
    agentic_pd_id_t server;
} objects[OBJECT_COUNT] = {
    [OBJECT_SHM] = {AGENTIC_KIND_BUFFER, LABEL_CREDENTIALS, AGENTIC_LABEL_ALL, PD_FS},
    [OBJECT_FILES] = {AGENTIC_KIND_TOOL, 0, 0, PD_FILE_STORE},
    [OBJECT_IDLE_TOOL] = {AGENTIC_KIND_TOOL, 0, 0, PD_FS},
    [OBJECT_SANITISER] = {AGENTIC_KIND_SANITISER, 0, AGENTIC_LABEL_ALL, PD_SANITISER},
    [OBJECT_VAULT] = {AGENTIC_KIND_STORE, LABEL_CREDENTIALS, AGENTIC_LABEL_ALL, AGENTIC_NO_SERVER},
    [OBJECT_WORKSPACE] = {AGENTIC_KIND_STORE, 0, AGENTIC_LABEL_ALL, AGENTIC_NO_SERVER},
    [OBJECT_FS_BUF_0] = {AGENTIC_KIND_BUFFER, 0, AGENTIC_LABEL_ALL, PD_FILE_STORE},
    [OBJECT_FS_BUF_1] = {AGENTIC_KIND_BUFFER, 0, AGENTIC_LABEL_ALL, PD_FILE_STORE},
    /* Its buffers taint their readers, who still have to be able to call it. */
    [OBJECT_CREDENTIAL_STORE] = {AGENTIC_KIND_TOOL, 0, LABEL_CREDENTIALS, PD_CREDENTIAL_STORE},
    [OBJECT_CRED_BUF_0] = {AGENTIC_KIND_BUFFER, LABEL_CREDENTIALS, AGENTIC_LABEL_ALL,
                           PD_CREDENTIAL_STORE},
    [OBJECT_CRED_BUF_1] = {AGENTIC_KIND_BUFFER, LABEL_CREDENTIALS, AGENTIC_LABEL_ALL,
                           PD_CREDENTIAL_STORE},
    [OBJECT_SAN_BUF_0] = {AGENTIC_KIND_BUFFER, LABEL_CREDENTIALS, AGENTIC_LABEL_ALL, PD_SANITISER},
    [OBJECT_CODE_EXEC] = {AGENTIC_KIND_TOOL, 0, 0, PD_CODE_EXEC},
    [OBJECT_EXEC_BUF_0] = {AGENTIC_KIND_BUFFER, 0, AGENTIC_LABEL_ALL, PD_CODE_EXEC},
    [OBJECT_EXEC_BUF_1] = {AGENTIC_KIND_BUFFER, 0, AGENTIC_LABEL_ALL, PD_CODE_EXEC},
};

/* Each server's program has the domain's name. */
static const agentic_object_id_t tools[] = {
    OBJECT_FILES,
    OBJECT_SANITISER,
    OBJECT_CREDENTIAL_STORE,
    OBJECT_CODE_EXEC,
};

/* What tool servers share with their clients. A server's buffers are in the order
 * that badges select them. */
static const struct {
    agentic_object_id_t object;
    seL4_Word vaddr;
} tool_buffers[] = {
    {OBJECT_FS_BUF_0, FS_BUF0_VADDR},     {OBJECT_FS_BUF_1, FS_BUF1_VADDR},
    {OBJECT_CRED_BUF_0, CRED_BUF0_VADDR}, {OBJECT_CRED_BUF_1, CRED_BUF1_VADDR},
    {OBJECT_SAN_BUF_0, SAN_BUF0_VADDR},   {OBJECT_EXEC_BUF_0, EXEC_BUF0_VADDR},
    {OBJECT_EXEC_BUF_1, EXEC_BUF1_VADDR},
};

static bool is_tool_server(agentic_pd_id_t pd)
{
    for (size_t i = 0; i < ARRAY_SIZE(tools); i++) {
        if (objects[tools[i]].server == pd) {
            return true;
        }
    }
    return false;
}

static void describe_system(void)
{
    bool ok = true;

    agentic_init(&monitor);
    for (agentic_pd_id_t pd = 0; pd < PD_COUNT; pd++) {
        if (!agentic_add_pd(&monitor)) {
            ok = false;
        }
    }
    for (agentic_object_id_t o = 0; o < OBJECT_COUNT; o++) {
        if (!agentic_add_object(&monitor, objects[o].kind, objects[o].label, objects[o].clearance,
                                objects[o].server)) {
            ok = false;
        }
    }
    ZF_LOGF_IF(!ok, "the system description does not fit the monitor");
}

/* Calling needs write, and grant-reply for the other side to answer. */
static seL4_CapRights_t call_rights(void)
{
    return seL4_CapRights_new(1, 0, 0, 1);
}

/* Only the supervisor gets the control endpoint. A fault in the supervisor goes to
 * the kernel's debug output. */
static void load_supervisor(seL4_CPtr control, seL4_CPtr reports)
{
    agentic_load_domain(PD_SUPERVISOR, names[PD_SUPERVISOR], "supervisor", PRIORITY_SUPERVISOR,
                        seL4_CapNull, 0);
    agentic_load_give(PD_SUPERVISOR, SLOT_CONTROL, control, call_rights(), 1);
    agentic_load_give(PD_SUPERVISOR, SLOT_REPORTS, reports, seL4_CanRead, 0);
}

static uint8_t scripted_priority(agentic_pd_id_t pd)
{
    if (pd == PD_FS) {
        return AGENTIC_PRIORITY_TOOL;
    }
    return pd == PD_NEXT_CLIENT ? PRIORITY_NEXT_CLIENT : PRIORITY_AGENT;
}

/* Every other domain that is not a tool server runs the scripted agent. Returns them
 * as a bit mask. */
static uint32_t load_scripted(seL4_CPtr reports)
{
    uint32_t scripted = 0;

    for (agentic_pd_id_t pd = 0; pd < PD_COUNT; pd++) {
        if (pd == PD_SUPERVISOR || is_tool_server(pd)) {
            continue;
        }
        seL4_CPtr commands = agentic_load_endpoint();
        agentic_load_domain(pd, names[pd], "agent", scripted_priority(pd), reports, 0);
        agentic_load_accept_grants(pd);
        scripted |= BIT(pd);
        /* Without MCS the kernel looks for the fault handler here. */
        agentic_load_give(pd, SLOT_FAULT, reports, call_rights(), BADGE_FAULT(pd));
        agentic_load_give(pd, SLOT_REPORTS, reports, seL4_CanWrite, BADGE_REPORT(pd));
        agentic_load_give(pd, SLOT_COMMANDS, commands, seL4_CanRead, 0);
        agentic_load_give(PD_SUPERVISOR, SLOT_COMMANDS_TO(pd), commands, seL4_CanWrite, 0);
    }
    return scripted;
}

static void load_tools(uint32_t scripted, seL4_CPtr reports)
{
    for (size_t i = 0; i < ARRAY_SIZE(tools); i++) {
        agentic_pd_id_t server = objects[tools[i]].server;
        (void)agentic_load_tool_server(server, tools[i], names[server], names[server], reports);
    }
    for (size_t i = 0; i < ARRAY_SIZE(tool_buffers); i++) {
        agentic_object_id_t object = tool_buffers[i].object;
        agentic_load_tool_buffer(object, objects[object].server, scripted, tool_buffers[i].vaddr);
    }
    agentic_load_sink(PD_SANITISER, PD_FS);
    agentic_load_give(PD_FS, SLOT_SERVE, agentic_load_tool(OBJECT_IDLE_TOOL, PD_FS), seL4_CanRead,
                      0);
    /* Fill the send slot of FS's first grant, so that the check can make an install
     * fail after it has filled the call slot. */
    agentic_load_give(PD_FS, SLOT_SEND(1), reports, seL4_NoRights, 0);
}

int main(void)
{
    agentic_load_init();
    describe_system();

    seL4_CPtr control = agentic_load_endpoint();
    seL4_CPtr reports = agentic_load_endpoint();
    load_supervisor(control, reports);
    uint32_t scripted = load_scripted(reports);
    agentic_load_buffer(OBJECT_SHM, PD_FS, scripted, BUFFER_VADDR);
    (void)agentic_load_store(OBJECT_VAULT, scripted, VAULT_VADDR, 0x5ec4e7ul);
    (void)agentic_load_store(OBJECT_WORKSPACE, scripted, WORKSPACE_VADDR, 0);
    for (int i = 0; i < ENDPOINT_GRANTS; i++) {
        agentic_plat_add_slot(agentic_load_slot());
    }
    load_tools(scripted, reports);

    printf("monitor: ready\n");
    for (agentic_pd_id_t pd = PD_COUNT; pd > 0; pd--) {
        agentic_load_start(pd - 1, is_tool_server(pd - 1));
    }
    agentic_serve(&monitor, control);
    return 0;
}
