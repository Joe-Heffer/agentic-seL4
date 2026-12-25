/*
 * Root task of the scenario image: builds the system that a scenario describes, then
 * becomes the monitor. The monitor and the loader are those of the sandbox image.
 *
 * The description arrives on the second serial port: the number of tools and of
 * buffers, then a line for each tool (clearance, 1 if external) and each buffer
 * (label, clearance, server's domain).
 */

#include <stdio.h>

#include <utils/util.h>
#include <sel4utils/sel4_zf_logif.h>

#include <agentic/loader.h>
#include <agentic/platform.h>

#include "scenario.h"

#define GRANTS 32 /* endpoint capabilities live at once */

static struct agentic_monitor monitor;

static seL4_CPtr io_ports(seL4_Word first, seL4_Word last)
{
    seL4_CPtr slot = agentic_load_slot();
    int error = seL4_X86_IOPortControl_Issue(seL4_CapIOPortControl, first, last,
                                             seL4_CapInitThreadCNode, slot, seL4_WordBits);
    ZF_LOGF_IFERR(error, "cannot get I/O ports");
    return slot;
}

int main(void)
{
    const seL4_CapRights_t call = seL4_CapRights_new(1, 0, 0, 1);
    struct {
        seL4_Word label, clearance, extra;
    } objects[SCENARIO_TOOLS + SCENARIO_BUFFERS];
    char after;
    bool ok = true;

    agentic_load_init();
    seL4_CPtr uart = io_ports(UART_PORT, UART_PORT + 7);
    uart_puts(uart, "boot\n");
    seL4_Word tools = uart_number(uart, &after);
    seL4_Word buffers = uart_number(uart, &after);
    ZF_LOGF_IF(tools > SCENARIO_TOOLS || buffers > SCENARIO_BUFFERS, "too many objects");
    for (seL4_Word i = 0; i < tools + buffers; i++) {
        objects[i].label = i < tools ? 0 : uart_number(uart, &after);
        objects[i].clearance = uart_number(uart, &after);
        objects[i].extra = uart_number(uart, &after);
    }

    agentic_init(&monitor);
    for (seL4_Word pd = 0; pd < PD_FIRST_TOOL + tools; pd++) {
        ok = ok && agentic_add_pd(&monitor);
    }
    for (seL4_Word i = 0; i < tools + buffers; i++) {
        bool tool = i < tools;
        ok = ok && agentic_add_object(&monitor, tool ? AGENTIC_KIND_TOOL : AGENTIC_KIND_BUFFER,
                                      objects[i].label, objects[i].clearance,
                                      (agentic_pd_id_t)(tool ? PD_FIRST_TOOL + i
                                                             : objects[i].extra));
    }
    ZF_LOGF_IF(!ok, "the system description does not fit the monitor");

    seL4_CPtr control = agentic_load_endpoint();
    seL4_CPtr reports = agentic_load_endpoint();
    agentic_load_domain(PD_DRIVER, "driver", "driver", PRIORITY_SUPERVISOR, seL4_CapNull, 0);
    agentic_load_give(PD_DRIVER, SLOT_CONTROL, control, call, 1);
    agentic_load_give(PD_DRIVER, SLOT_REPORTS, reports, seL4_CanRead, 0);
    agentic_load_give(PD_DRIVER, SLOT_UART, uart, seL4_AllRights, 0);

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
    for (seL4_Word i = 0; i < tools; i++) {
        agentic_pd_id_t pd = (agentic_pd_id_t)(PD_FIRST_TOOL + i);
        seL4_CPtr endpoint = agentic_load_tool_server(pd, (agentic_object_id_t)i, "tool", "tool",
                                                      reports);
        agentic_load_give(PD_DRIVER, SLOT_TOOL(i), endpoint, call, BADGE_DRIVER);
        if (objects[i].extra != 0) {
            agentic_load_give(pd, TOOL_SLOT_SINK, io_ports(SINK_PORT(i), SINK_PORT(i)),
                              seL4_AllRights, 0);
        }
    }
    for (seL4_Word i = 0; i < buffers; i++) {
        agentic_load_buffer((agentic_object_id_t)(tools + i),
                            (agentic_pd_id_t)objects[tools + i].extra, scripted,
                            SCENARIO_BUFFER_VADDR(i));
    }

    printf("monitor: ready\n");
    for (int pd = (int)(PD_FIRST_TOOL + tools) - 1; pd >= 0; pd--) {
        agentic_load_start((agentic_pd_id_t)pd, pd >= PD_FIRST_TOOL);
    }
    agentic_serve(&monitor, control);
    return 0;
}
