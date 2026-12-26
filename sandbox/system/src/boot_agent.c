/*
 * Root task of the agent image: creates an agent that a language model drives, the two
 * networked tools it uses and the network domain, then becomes the monitor. As boot.c,
 * with a different system description (agentic/task.h).
 */

#include <stdio.h>

#include <sel4/sel4.h>
#include <utils/util.h>
#include <utils/zf_log.h>
#include <utils/zf_log_if.h>

#include <agentic/loader.h>
#include <agentic/platform.h>
#include <agentic/serve.h>
#include <agentic/task.h>

#define ENDPOINT_SLOTS 8

static struct agentic_monitor monitor;

/* In the order of the object numbers in task.h. */
static bool add_objects(void)
{
    /* External services: no label, and a clearance that admits none. */
    return agentic_add_object(&monitor, AGENTIC_KIND_TOOL, 0, 0, TASK_PD_INFERENCE)
           && agentic_add_object(&monitor, AGENTIC_KIND_TOOL, 0, 0, TASK_PD_WEB)
           && agentic_add_object(&monitor, AGENTIC_KIND_BUFFER, 0, AGENTIC_LABEL_ALL,
                                 TASK_PD_INFERENCE)
           && agentic_add_object(&monitor, AGENTIC_KIND_BUFFER, 0, AGENTIC_LABEL_ALL, TASK_PD_WEB)
           && agentic_add_object(&monitor, AGENTIC_KIND_STORE, 0, AGENTIC_LABEL_ALL,
                                 AGENTIC_NO_SERVER)
           && agentic_add_object(&monitor, AGENTIC_KIND_STORE, LABEL_CREDENTIALS, AGENTIC_LABEL_ALL,
                                 AGENTIC_NO_SERVER);
}

static void load_agent(agentic_pd_id_t pd, const char *name, uint8_t priority, seL4_CPtr reports)
{
    seL4_CPtr commands = agentic_load_endpoint();

    agentic_load_domain(pd, name, "agent-loop", priority, reports, 0);
    agentic_load_give(pd, SLOT_FAULT, reports, seL4_CapRights_new(1, 0, 0, 1), BADGE_FAULT(pd));
    agentic_load_give(pd, SLOT_REPORTS, reports, seL4_CanWrite, BADGE_REPORT(pd));
    agentic_load_give(pd, SLOT_COMMANDS, commands, seL4_CanRead, 0);
    agentic_load_give(TASK_PD_SUPERVISOR, SLOT_COMMANDS_TO(pd), commands, seL4_CanWrite, 0);
}

int main(void)
{
    const uint32_t agent = BIT(TASK_PD_AGENT);

    agentic_load_init();
    agentic_init(&monitor);
    bool ok = true;
    for (int pd = 0; pd < TASK_PD_COUNT; pd++) {
        ok = ok && agentic_add_pd(&monitor);
    }
    ok = ok && add_objects();
    ZF_LOGF_IF(!ok, "the system description does not fit the monitor");

    seL4_CPtr control = agentic_load_endpoint();
    seL4_CPtr reports = agentic_load_endpoint();
    agentic_load_domain(TASK_PD_SUPERVISOR, "supervisor", "supervisor-task", PRIORITY_SUPERVISOR,
                        seL4_CapNull, 0);
    agentic_load_give(TASK_PD_SUPERVISOR, SLOT_CONTROL, control, seL4_CapRights_new(1, 0, 0, 1), 1);
    agentic_load_give(TASK_PD_SUPERVISOR, SLOT_REPORTS, reports, seL4_CanRead, 0);

    load_agent(TASK_PD_AGENT, "agent", PRIORITY_AGENT, reports);
    agentic_load_accept_grants(TASK_PD_AGENT);
    load_agent(TASK_PD_PROBE, "probe", PRIORITY_AGENT - 1, reports);
    for (int i = 0; i < ENDPOINT_SLOTS; i++) {
        agentic_plat_add_slot(agentic_load_slot());
    }

    agentic_load_tool_server(TASK_PD_INFERENCE, TASK_INFERENCE, "llm-inference", "llm-inference",
                             reports);
    agentic_load_tool_server(TASK_PD_WEB, TASK_WEB, "web-fetch", "web-fetch", reports);
    agentic_load_tool_buffer(TASK_INFERENCE_BUFFER, TASK_PD_INFERENCE, agent, TASK_INFERENCE_VADDR);
    agentic_load_tool_buffer(TASK_WEB_BUFFER, TASK_PD_WEB, agent, TASK_WEB_VADDR);
    agentic_load_store(TASK_WORKSPACE, agent | BIT(TASK_PD_SUPERVISOR), TASK_WORKSPACE_VADDR, 0);
    agentic_load_store(TASK_VAULT, agent, TASK_VAULT_VADDR, 0x5ec4e7ul);

    agentic_load_network(TASK_PD_NETWORK, "network", "network", reports);
    agentic_load_link(TASK_PD_INFERENCE, TASK_PD_NETWORK, AGENTIC_LINK_INFERENCE);
    agentic_load_link(TASK_PD_WEB, TASK_PD_NETWORK, AGENTIC_LINK_WEB);

    printf("monitor: ready\n");
    for (int pd = TASK_PD_COUNT - 1; pd >= 0; pd--) {
        agentic_load_start((agentic_pd_id_t)pd, pd == TASK_PD_INFERENCE || pd == TASK_PD_WEB);
    }
    agentic_serve(&monitor, control);
    return 0;
}
