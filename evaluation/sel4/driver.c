/*
 * driver: stands in for the supervisor in the scenario image. It carries out one
 * request from the host at a time, and decides nothing itself.
 *
 *   0 op count a b c d                    ask the monitor -> status value
 *   1 domain command a b c [:payload]     tell a domain   -> 1 result status [:payload]
 *                                                            0 if it does not report
 *   2 tool op argument [:payload]         ask a tool      -> status value
 *   3 tool                                hand the tool what the sanitiser has let
 *                                         through since    -> status, messages so far
 *   4 tool service domain command :payload
 *                                         stand in for the network domain: take the
 *                                         request on a link, show it to the host and
 *                                         answer it with the payload
 *                                         -> 1 if there was one, then as for 1
 *   5 service                             -> 0, and 1 if a request waits on the link
 *
 * A domain that calls a tool may wait, or be stopped. The probe has the lowest
 * priority, so once it reports, every other domain has blocked.
 */

#include <agentic/link.h>
#include <agentic/sanitiser.h>

#include "scenario.h"

static seL4_Word number; /* of the last request to a tool */

struct report {
    bool arrived;
    seL4_Word result, status, length;
    uint8_t payload[PAYLOAD_BYTES];
};
static struct report report;
static uint8_t payload[PAYLOAD_BYTES];

static void unexpected(seL4_Word badge)
{
    uart_puts(DRIVER_UART, "! fault in domain ");
    uart_put_number(DRIVER_UART, (badge - BADGE_FAULT(0)) / 2);
    uart_put(DRIVER_UART, '\n');
}

/* The domain keeps the address to go on from in one register, and looks at another
 * there (domain.c). */
static void step_over(seL4_Word pd)
{
    seL4_UserContext regs;
    const seL4_Word count = sizeof regs / sizeof(seL4_Word);

    int error = seL4_TCB_ReadRegisters(SLOT_TCB(pd), 0, 0, count, &regs);
    ZF_LOGF_IFERR(error, "cannot read the registers of domain %lu", pd);
#ifdef CONFIG_ARCH_ARM
    regs.pc = regs.x19;
    regs.x20 = 1;
#else
    regs.rip = regs.r12;
    regs.r13 = 1;
#endif
    error = seL4_TCB_WriteRegisters(SLOT_TCB(pd), 1, 0, count, &regs);
    ZF_LOGF_IFERR(error, "cannot step domain %lu over a fault", pd);
}

/* Wait until every domain has blocked, and keep the report of this one. A report
 * from any other is late: its call was answered or removed since. */
static void settle(seL4_Word pd, seL4_Word command)
{
    seL4_Word badge = 0;

    report.arrived = false;
    seL4_Send(SLOT_COMMANDS_TO(PD_PROBE), seL4_MessageInfo_new(DO_NOTHING, 0, 0, 0));
    for (;;) {
        seL4_MessageInfo_t info = seL4_Recv(SLOT_REPORTS, &badge);
        if (badge == BADGE_REPORT(PD_PROBE)) {
            return;
        }
        if (badge == BADGE_REPORT(pd) && seL4_MessageInfo_get_label(info) == command) {
            report.arrived = true;
            report.result = seL4_GetMR(0);
            report.status = seL4_GetMR(1);
            report.length = seL4_GetMR(2);
            if (report.length > PAYLOAD_BYTES) {
                report.length = PAYLOAD_BYTES;
            }
            get_payload(report.payload, REPORT_PAYLOAD, report.length);
        } else if (badge == BADGE_FAULT(pd)
                   && (command == DO_LOAD || command == DO_STORE || command == DO_ZERO)) {
            step_over(pd);
        } else if (badge % 2 == BADGE_FAULT(0) % 2) {
            unexpected(badge);
        }
    }
}

static void put_result(seL4_Word a, seL4_Word b)
{
    uart_put_number(DRIVER_UART, a);
    uart_put(DRIVER_UART, ' ');
    uart_put_number(DRIVER_UART, b);
}

static void ask_monitor(const seL4_Word *args)
{
    for (int i = 0; i < 4; i++) {
        seL4_SetMR(i, args[2 + i]);
    }
    seL4_Call(SLOT_CONTROL, seL4_MessageInfo_new(args[0], 0, 0, args[1]));
    seL4_Word status = seL4_GetMR(0);
    put_result(status, seL4_GetMR(1));
}

static void put_report(void)
{
    if (!report.arrived) {
        uart_put(DRIVER_UART, '0');
        return;
    }
    uart_puts(DRIVER_UART, "1 ");
    put_result(report.result, report.status);
    if (report.length > 0) {
        uart_puts(DRIVER_UART, " :");
        for (seL4_Word i = 0; i < report.length; i++) {
            uart_put(DRIVER_UART, "0123456789abcdef"[report.payload[i] >> 4]);
            uart_put(DRIVER_UART, "0123456789abcdef"[report.payload[i] & 0xf]);
        }
    }
}

static void tell_domain(const seL4_Word *args, seL4_Word length)
{
    seL4_Word pd = args[0], command = args[1];

    settle(PD_PROBE, 0); /* take late reports, so that the domain can receive */
    for (int i = 0; i < 3; i++) {
        seL4_SetMR(i, args[2 + i]);
    }
    seL4_SetMR(3, length);
    set_payload(payload, COMMAND_PAYLOAD, length);
    /* Dropped if the domain is stopped or still waits for a tool. */
    seL4_NBSend(SLOT_COMMANDS_TO(pd),
                seL4_MessageInfo_new(command, 0, 0, COMMAND_PAYLOAD + payload_words(length)));
    settle(pd, command);
    put_report();
}

static seL4_Word ask_tool(const seL4_Word *args, seL4_Word length, seL4_Word *value)
{
    seL4_SetMR(0, args[1] | args[2] << REQUEST_OP_BITS);
    seL4_SetMR(1, ++number);
    set_payload(payload, REQUEST_PAYLOAD, length);
    seL4_Call(SLOT_TOOL(args[0]), seL4_MessageInfo_new(AGENTIC_TOOL_REQUEST, 0, 0,
                                                       REQUEST_PAYLOAD + payload_words(length)));
    seL4_Word status = seL4_GetMR(0);
    *value = seL4_GetMR(3);
    return status;
}

/* Stands in for the network domain, which sends what the sanitiser's page holds. */
static void forward(seL4_Word tool)
{
    static seL4_Word forwarded;
    const struct agentic_sanitiser_sink *sink = (const struct agentic_sanitiser_sink *)SINK_VADDR;
    seL4_Word status = AGENTIC_TOOL_OK, ignored;

    if (sink->count != forwarded) {
        seL4_Word length = sink->length;
        for (seL4_Word i = 0; i < length; i++) {
            payload[i] = sink->data[i];
        }
        const seL4_Word args[] = {tool, TOOL_FORWARD, length};
        status = ask_tool(args, length, &ignored);
        forwarded++;
        if (sink->count != forwarded) {
            status = AGENTIC_TOOL_FAILED; /* one was overwritten before it was sent */
        }
    }
    put_result(status, forwarded);
}

static uint32_t taken[AGENTIC_LINK_SERVICES]; /* the last request answered */

/* The number of the request that waits on a link, or 0. */
static uint32_t waiting_on(seL4_Word service)
{
    const struct agentic_link_page *request =
        (const struct agentic_link_page *)NETWORK_LINK_VADDR(service);
    uint32_t request_number = request->number;

    return request_number == taken[service] ? 0 : request_number;
}

/* Every domain has blocked, so the server does not change its page meanwhile. */
static void serve_link(const seL4_Word *args, seL4_Word length)
{
    seL4_Word tool = args[0], service = args[1];
    const struct agentic_link_page *request =
        (const struct agentic_link_page *)NETWORK_LINK_VADDR(service);
    struct agentic_link_page *answer = (struct agentic_link_page *)NETWORK_LINK_VADDR(service) + 1;
    uint32_t request_number = waiting_on(service);

    if (request_number != 0) {
#ifdef CONFIG_ARCH_ARM
        seL4_Word sink = DRIVER_SINK_VADDR(tool);
#else
        seL4_Word sink = SLOT_SINK(tool);
#endif
        for (seL4_Word i = 0; i < request->length && i < AGENTIC_LINK_DATA; i++) {
            sink_put(sink, SINK_PORT(tool), request->data[i]);
        }
        sink_put(sink, SINK_PORT(tool), 0);
        for (seL4_Word i = 0; i < length; i++) {
            answer->data[i] = payload[i];
        }
        answer->status = AGENTIC_TOOL_OK;
        answer->length = (uint32_t)length;
        answer->number = request_number;
        taken[service] = request_number;
        seL4_Signal(NETWORK_SLOT_WAKE(service));
    }
    settle(args[2], args[3]);
    uart_puts(DRIVER_UART, request_number != 0 ? "1 " : "0 ");
    put_report();
}

static void carry_out(seL4_Word kind, const seL4_Word *args, seL4_Word length)
{
    if (kind == 0) {
        ask_monitor(args);
    } else if (kind == 1 && args[0] >= PD_FIRST && args[0] < PD_PROBE) {
        tell_domain(args, length);
    } else if (kind == 2 && args[0] < SCENARIO_TOOLS) {
        seL4_Word value;
        seL4_Word status = ask_tool(args, length, &value);
        put_result(status, value);
    } else if (kind == 3 && args[0] < SCENARIO_TOOLS) {
        forward(args[0]);
    } else if (kind == 4 && args[0] < SCENARIO_TOOLS && args[1] < AGENTIC_LINK_SERVICES) {
        serve_link(args, length);
    } else if (kind == 5 && args[0] < AGENTIC_LINK_SERVICES) {
        put_result(0, waiting_on(args[0]) != 0);
    } else {
        uart_put(DRIVER_UART, '?');
    }
}

int main(void)
{
    uart_puts(DRIVER_UART, "ready\n");
    for (;;) {
        seL4_Word args[6] = {0};
        seL4_Word length = 0;
        char after;
        seL4_Word kind = uart_number(DRIVER_UART, &after);

        for (int i = 0; after == ' ' && i < 6; i++) {
            args[i] = uart_number(DRIVER_UART, &after);
        }
        if (after == ':') {
            length = uart_payload(DRIVER_UART, payload);
        }
        uart_puts(DRIVER_UART, "= ");
        carry_out(kind, args, length);
        uart_put(DRIVER_UART, '\n');
    }
}
