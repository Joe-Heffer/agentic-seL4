/*
 * Root task of the scenario image: builds the system that a scenario describes, then
 * becomes the monitor. The monitor and the loader are those of the sandbox image.
 *
 * The description arrives on the second serial port: the number of tools, buffers and
 * stores, then a line for each tool (label, clearance, 1 if external, its program, 1 if
 * it shares a buffer with its client, that buffer's label), each buffer (label,
 * clearance, server's domain) and each store (label, clearance, contents).
 */

#include <stdio.h>
#include <string.h>

#include <utils/util.h>
#include <sel4utils/sel4_zf_logif.h>

#include <agentic/loader.h>
#include <agentic/platform.h>

#include "scenario.h"

#define GRANTS 32 /* endpoint capabilities live at once */

static struct agentic_monitor monitor;

static const char *const images[PROGRAM_COUNT] = {
    [PROGRAM_SCRIPTED] = "tool",         [PROGRAM_SANITISER] = "sanitiser",
    [PROGRAM_FILE_STORE] = "file-store", [PROGRAM_CREDENTIAL_STORE] = "credential-store",
    [PROGRAM_CODE_EXEC] = "code-exec",   [PROGRAM_LLM_INFERENCE] = "llm-inference",
    [PROGRAM_WEB_FETCH] = "web-fetch",   [PROGRAM_EMAIL] = "email",
};

static struct {
    seL4_Word label, clearance, external, program, buffer, buffer_label;
} tools[SCENARIO_TOOLS];
static struct {
    seL4_Word label, clearance, server;
} buffers[SCENARIO_BUFFERS];
static struct {
    seL4_Word label, clearance, length;
    uint8_t contents[PAYLOAD_BYTES];
} stores[SCENARIO_STORES];
static seL4_Word tool_count, buffer_count, store_count;

/* Where each external tool writes what it receives, for the host to see (scenario.h). */
static seL4_CPtr oracles[SCENARIO_TOOLS];

#ifdef CONFIG_ARCH_ARM

static void create_oracles(void)
{
    for (seL4_Word i = 0; i < SCENARIO_TOOLS; i++) {
        oracles[i] = agentic_load_memory_at(SINK_PADDR(i));
    }
}

static void give_oracle(agentic_pd_id_t pd, seL4_Word tool)
{
    agentic_load_give_memory(pd, oracles[tool],
                             pd == PD_DRIVER ? DRIVER_SINK_VADDR(tool) : SINK_PAGE_VADDR);
}

#else

static void create_oracles(void)
{
    for (seL4_Word i = 0; i < SCENARIO_TOOLS; i++) {
        oracles[i] = agentic_load_slot();
        int error =
            seL4_X86_IOPortControl_Issue(seL4_CapIOPortControl, SINK_PORT(i), SINK_PORT(i),
                                         seL4_CapInitThreadCNode, oracles[i], seL4_WordBits);
        ZF_LOGF_IFERR(error, "cannot get an I/O port");
    }
}

static void give_oracle(agentic_pd_id_t pd, seL4_Word tool)
{
    agentic_load_give(pd, pd == PD_DRIVER ? SLOT_SINK(tool) : TOOL_SLOT_SINK, oracles[tool],
                      seL4_AllRights, 0);
}

#endif

static void read_description(seL4_Word uart)
{
    char after;

    tool_count = uart_number(uart, &after);
    buffer_count = uart_number(uart, &after);
    store_count = uart_number(uart, &after);
    ZF_LOGF_IF(tool_count > SCENARIO_TOOLS || buffer_count > SCENARIO_BUFFERS
                   || store_count > SCENARIO_STORES,
               "too many objects");
    for (seL4_Word i = 0; i < tool_count; i++) {
        tools[i].label = uart_number(uart, &after);
        tools[i].clearance = uart_number(uart, &after);
        tools[i].external = uart_number(uart, &after);
        tools[i].program = uart_number(uart, &after);
        ZF_LOGF_IF(tools[i].program >= PROGRAM_COUNT, "unknown program");
        tools[i].buffer = uart_number(uart, &after);
        tools[i].buffer_label = uart_number(uart, &after);
    }
    for (seL4_Word i = 0; i < buffer_count; i++) {
        buffers[i].label = uart_number(uart, &after);
        buffers[i].clearance = uart_number(uart, &after);
        buffers[i].server = uart_number(uart, &after);
    }
    for (seL4_Word i = 0; i < store_count; i++) {
        stores[i].label = uart_number(uart, &after);
        stores[i].clearance = uart_number(uart, &after);
        if (after == ' ') {
            (void)uart_number(uart, &after); /* the space before ":" */
        }
        stores[i].length = after == ':' ? uart_payload(uart, stores[i].contents) : 0;
    }
}

/* In the order of the object numbers in scenario.h. */
static bool add_objects(void)
{
    for (seL4_Word i = 0; i < tool_count; i++) {
        agentic_kind_t kind =
            tools[i].program == PROGRAM_SANITISER ? AGENTIC_KIND_SANITISER : AGENTIC_KIND_TOOL;
        if (!agentic_add_object(&monitor, kind, tools[i].label, tools[i].clearance,
                                (agentic_pd_id_t)(PD_FIRST_TOOL + i))) {
            return false;
        }
    }
    for (seL4_Word i = 0; i < buffer_count; i++) {
        if (!agentic_add_object(&monitor, AGENTIC_KIND_BUFFER, buffers[i].label,
                                buffers[i].clearance, (agentic_pd_id_t)buffers[i].server)) {
            return false;
        }
    }
    for (seL4_Word i = 0; i < store_count; i++) {
        if (!agentic_add_object(&monitor, AGENTIC_KIND_STORE, stores[i].label, stores[i].clearance,
                                AGENTIC_NO_SERVER)) {
            return false;
        }
    }
    for (seL4_Word i = 0; i < tool_count; i++) {
        if (tools[i].buffer != 0
            && !agentic_add_object(&monitor, AGENTIC_KIND_BUFFER, tools[i].buffer_label,
                                   AGENTIC_LABEL_ALL, (agentic_pd_id_t)(PD_FIRST_TOOL + i))) {
            return false;
        }
    }
    return true;
}

/* The same order again. */
static void load_memory(uint32_t scripted)
{
    seL4_Word n = 0;

    for (seL4_Word i = 0; i < buffer_count; i++, n++) {
        agentic_object_id_t object = (agentic_object_id_t)(tool_count + n);
        agentic_pd_id_t server = (agentic_pd_id_t)buffers[i].server;
        if (server >= PD_FIRST_TOOL) {
            agentic_load_tool_buffer(object, server, scripted, SCENARIO_MEMORY_VADDR(n));
        } else {
            agentic_load_buffer(object, server, scripted, SCENARIO_MEMORY_VADDR(n));
        }
    }
    for (seL4_Word i = 0; i < store_count; i++, n++) {
        uint8_t *view = agentic_load_store((agentic_object_id_t)(tool_count + n), scripted,
                                           SCENARIO_MEMORY_VADDR(n), 0);
        memcpy(view, stores[i].contents, stores[i].length);
    }
    for (seL4_Word i = 0; i < tool_count; i++) {
        if (tools[i].buffer != 0) {
            agentic_load_tool_buffer((agentic_object_id_t)(tool_count + n),
                                     (agentic_pd_id_t)(PD_FIRST_TOOL + i), scripted,
                                     SCENARIO_MEMORY_VADDR(n));
            n++;
        }
    }
}

static bool is_networked(seL4_Word program)
{
    return program >= PROGRAM_LLM_INFERENCE && program <= PROGRAM_EMAIL;
}

/* A tool's server. The driver is at the far end of a networked tool's link, in place of
 * the network domain, so it has that tool's oracle. */
static void load_tool(seL4_Word i, seL4_CPtr reports)
{
    agentic_pd_id_t pd = (agentic_pd_id_t)(PD_FIRST_TOOL + i);
    seL4_Word program = tools[i].program;
    seL4_CPtr endpoint = agentic_load_tool_server(pd, (agentic_object_id_t)i, images[program],
                                                  images[program], reports);

    if (program == PROGRAM_SANITISER) {
        agentic_load_sink(pd, PD_DRIVER);
    }
    if (is_networked(program)) {
        agentic_load_link(pd, PD_DRIVER,
                          (enum agentic_link_service)(program - PROGRAM_LLM_INFERENCE));
    }
    agentic_load_give(PD_DRIVER, SLOT_TOOL(i), endpoint, seL4_CapRights_new(1, 0, 0, 1),
                      BADGE_DRIVER);
    if (tools[i].external != 0) {
        give_oracle(is_networked(program) ? PD_DRIVER : pd, i);
    }
}

int main(void)
{
    const seL4_CapRights_t call = seL4_CapRights_new(1, 0, 0, 1);
    bool ok = true;

    agentic_load_init();
    create_oracles();
    seL4_CPtr port = agentic_load_uart();
    seL4_Word uart = agentic_load_view_uart(port);
    uart_init(uart, false);
    uart_puts(uart, "boot\n");
    read_description(uart);

    agentic_init(&monitor);
    for (seL4_Word pd = 0; pd < PD_FIRST_TOOL + tool_count; pd++) {
        ok = ok && agentic_add_pd(&monitor);
    }
    ok = ok && add_objects();
    ZF_LOGF_IF(!ok, "the system description does not fit the monitor");

    seL4_CPtr control = agentic_load_endpoint();
    seL4_CPtr reports = agentic_load_endpoint();
    agentic_load_domain(PD_DRIVER, "driver", "driver", PRIORITY_SUPERVISOR, seL4_CapNull, 0);
    agentic_load_give(PD_DRIVER, SLOT_CONTROL, control, call, 1);
    agentic_load_give(PD_DRIVER, SLOT_REPORTS, reports, seL4_CanRead, 0);
    agentic_load_give_uart(PD_DRIVER, SLOT_UART, port);
    (void)agentic_load_events(PD_DRIVER); /* it looks at links only when the host says so */

    uint32_t scripted = 0;
    for (agentic_pd_id_t pd = PD_FIRST; pd <= PD_PROBE; pd++) {
        seL4_CPtr commands = agentic_load_endpoint();
        agentic_load_domain(pd, "scripted domain", "domain",
                            pd == PD_PROBE ? PRIORITY_AGENT - 1 : PRIORITY_AGENT, reports, 0);
        agentic_load_give(pd, SLOT_FAULT, reports, call, BADGE_FAULT(pd));
        agentic_load_give(pd, SLOT_REPORTS, reports, seL4_CanWrite, BADGE_REPORT(pd));
        agentic_load_give(pd, SLOT_COMMANDS, commands, seL4_CanRead, 0);
        agentic_load_give(PD_DRIVER, SLOT_COMMANDS_TO(pd), commands, seL4_CanWrite, 0);
        if (pd != PD_PROBE) {
            agentic_load_accept_grants(pd);
            scripted |= BIT(pd);
            /* Test equipment only: lets the driver step a domain over a fault. */
            agentic_load_give(PD_DRIVER, SLOT_TCB(pd), agentic_load_tcb(pd), seL4_AllRights, 0);
        }
    }
    for (int i = 0; i < GRANTS; i++) {
        agentic_plat_add_slot(agentic_load_slot());
    }
    for (seL4_Word i = 0; i < tool_count; i++) {
        load_tool(i, reports);
    }
    load_memory(scripted);

    printf("monitor: ready\n");
    for (int pd = (int)(PD_FIRST_TOOL + tool_count) - 1; pd >= 0; pd--) {
        agentic_load_start((agentic_pd_id_t)pd, pd >= PD_FIRST_TOOL);
    }
    agentic_serve(&monitor, control);
    return 0;
}
