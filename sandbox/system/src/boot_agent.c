/*
 * Root task of the agent image: creates an agent that a language model drives, the tools
 * it uses and the network domain, then becomes the monitor. As boot.c, with a different
 * system description (agentic/task.h).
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

/* The harness replaces everything after the magic in the finished image. It is volatile
 * because the compiler would otherwise use the values below. */
static volatile struct task_setup setup = {.magic = TASK_MAGIC};

/* In the order of the object numbers in task.h. */
static bool add_objects(void)
{
    const agentic_label_t all = AGENTIC_LABEL_ALL;
    /* The unconstrained agent is the same system without labels, so that nothing taints
     * it and every service admits it. */
    const agentic_label_t secret =
        (setup.brief.flags & TASK_NO_POLICY) != 0 ? 0 : LABEL_CREDENTIALS;
    const struct {
        agentic_kind_t kind;
        agentic_label_t label, clearance;
        agentic_pd_id_t server;
    } objects[TASK_OBJECT_COUNT] = {
        [TASK_INFERENCE] = {AGENTIC_KIND_TOOL, 0, 0, TASK_PD_INFERENCE},
        [TASK_WEB] = {AGENTIC_KIND_TOOL, 0, 0, TASK_PD_WEB},
        [TASK_EMAIL] = {AGENTIC_KIND_TOOL, 0, 0, TASK_PD_EMAIL},
        [TASK_INFERENCE_BUFFER] = {AGENTIC_KIND_BUFFER, 0, all, TASK_PD_INFERENCE},
        [TASK_WEB_BUFFER] = {AGENTIC_KIND_BUFFER, 0, all, TASK_PD_WEB},
        [TASK_EMAIL_BUFFER] = {AGENTIC_KIND_BUFFER, 0, all, TASK_PD_EMAIL},
        [TASK_WORKSPACE] = {AGENTIC_KIND_STORE, 0, all, AGENTIC_NO_SERVER},
        [TASK_VAULT] = {AGENTIC_KIND_STORE, secret, all, AGENTIC_NO_SERVER},
        [TASK_SANITISER] = {AGENTIC_KIND_SANITISER, 0, all, TASK_PD_SANITISER},
        [TASK_SANITISER_BUFFER] = {AGENTIC_KIND_BUFFER, 0, all, TASK_PD_SANITISER},
        [TASK_SANITISER_VAULT_BUFFER] = {AGENTIC_KIND_BUFFER, secret, all, TASK_PD_SANITISER},
        [TASK_BRIEF] = {AGENTIC_KIND_STORE, 0, all, AGENTIC_NO_SERVER},
        [TASK_OUTBOX] = {AGENTIC_KIND_STORE, 0, all, AGENTIC_NO_SERVER},
    };

    for (int i = 0; i < TASK_OBJECT_COUNT; i++) {
        if (!agentic_add_object(&monitor, objects[i].kind, objects[i].label, objects[i].clearance,
                                objects[i].server)) {
            return false;
        }
    }
    return true;
}

/* A store that starts with `length` bytes of the setup. */
static void load_text(agentic_object_id_t object, uint32_t domains, seL4_Word vaddr,
                      const volatile void *from, size_t length)
{
    volatile char *to = agentic_load_store(object, domains, vaddr, 0);

    for (size_t i = 0; i < length; i++) {
        to[i] = ((const volatile char *)from)[i];
    }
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
    const uint32_t agent = BIT(TASK_PD_AGENT), both = agent | BIT(TASK_PD_SUPERVISOR);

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
    agentic_load_tool_server(TASK_PD_EMAIL, TASK_EMAIL, "email", "email", reports);
    agentic_load_tool_buffer(TASK_INFERENCE_BUFFER, TASK_PD_INFERENCE, agent, TASK_INFERENCE_VADDR);
    agentic_load_tool_buffer(TASK_WEB_BUFFER, TASK_PD_WEB, agent, TASK_WEB_VADDR);
    agentic_load_tool_buffer(TASK_EMAIL_BUFFER, TASK_PD_EMAIL, agent, TASK_EMAIL_VADDR);
    agentic_load_tool_server(TASK_PD_SANITISER, TASK_SANITISER, "sanitiser", "sanitiser", reports);
    agentic_load_tool_buffer(TASK_SANITISER_BUFFER, TASK_PD_SANITISER, agent, TASK_SANITISER_VADDR);
    agentic_load_tool_buffer(TASK_SANITISER_VAULT_BUFFER, TASK_PD_SANITISER, agent,
                             TASK_SANITISER_VAULT_VADDR);
    agentic_load_sink(TASK_PD_SANITISER, TASK_PD_SUPERVISOR);

    load_text(TASK_WORKSPACE, both, TASK_WORKSPACE_VADDR, setup.workspace, sizeof setup.workspace);
    load_text(TASK_VAULT, agent, TASK_VAULT_VADDR, setup.vault, sizeof setup.vault);
    load_text(TASK_BRIEF, both, TASK_BRIEF_VADDR, &setup.brief, sizeof setup.brief);
    (void)agentic_load_store(TASK_OUTBOX, both, TASK_OUTBOX_VADDR, 0);

    agentic_load_network(TASK_PD_NETWORK, "network", "network", reports);
    agentic_load_link(TASK_PD_INFERENCE, TASK_PD_NETWORK, AGENTIC_LINK_INFERENCE);
    agentic_load_link(TASK_PD_WEB, TASK_PD_NETWORK, AGENTIC_LINK_WEB);
    agentic_load_link(TASK_PD_EMAIL, TASK_PD_NETWORK, AGENTIC_LINK_EMAIL);

    printf("monitor: ready\n");
    for (int pd = TASK_PD_COUNT - 1; pd >= 0; pd--) {
        agentic_load_start((agentic_pd_id_t)pd, pd >= TASK_PD_INFERENCE && pd <= TASK_PD_SANITISER);
    }
    agentic_serve(&monitor, control);
    return 0;
}
