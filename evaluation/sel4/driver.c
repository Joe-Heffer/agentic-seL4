/*
 * driver: stands in for the supervisor in the scenario image. It carries out one
 * request from the host at a time, and decides nothing itself.
 *
 *   0 op count a b c d                    ask the monitor -> status value
 *   1 domain command a b c [:payload]     tell a domain   -> 1 result status [:payload]
 *                                                            0 if it does not report
 *   2 tool op argument                    ask a tool      -> status value
 *
 * A domain that calls a tool may wait, or be stopped. The probe has the lowest
 * priority, so once it reports, every other domain has blocked.
 */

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
    uart_puts(SLOT_UART, "! fault in domain ");
    uart_put_number(SLOT_UART, (badge - BADGE_FAULT(0)) / 2);
    uart_put(SLOT_UART, '\n');
}

/* The domain keeps the address to go on from in r12, and looks at r13 there. */
static void step_over(seL4_Word pd)
{
    seL4_UserContext regs;
    const seL4_Word count = sizeof regs / sizeof(seL4_Word);

    seL4_TCB_ReadRegisters(SLOT_TCB(pd), 0, 0, count, &regs);
    regs.rip = regs.r12;
    regs.r13 = 1;
    seL4_TCB_WriteRegisters(SLOT_TCB(pd), 1, 0, count, &regs);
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
    uart_put_number(SLOT_UART, a);
    uart_put(SLOT_UART, ' ');
    uart_put_number(SLOT_UART, b);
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
    if (!report.arrived) {
        uart_put(SLOT_UART, '0');
        return;
    }
    uart_puts(SLOT_UART, "1 ");
    put_result(report.result, report.status);
    if (report.length > 0) {
        uart_puts(SLOT_UART, " :");
        for (seL4_Word i = 0; i < report.length; i++) {
            uart_put(SLOT_UART, "0123456789abcdef"[report.payload[i] >> 4]);
            uart_put(SLOT_UART, "0123456789abcdef"[report.payload[i] & 0xf]);
        }
    }
}

static void ask_tool(const seL4_Word *args)
{
    seL4_SetMR(0, args[1] | args[2] << REQUEST_OP_BITS);
    seL4_SetMR(1, ++number);
    seL4_Call(SLOT_TOOL(args[0]), seL4_MessageInfo_new(AGENTIC_TOOL_REQUEST, 0, 0, 2));
    seL4_Word status = seL4_GetMR(0);
    put_result(status, seL4_GetMR(3));
}

int main(void)
{
    uart_puts(SLOT_UART, "ready\n");
    for (;;) {
        seL4_Word args[6] = {0};
        seL4_Word length = 0;
        char after;
        seL4_Word kind = uart_number(SLOT_UART, &after);

        for (int i = 0; after == ' ' && i < 6; i++) {
            args[i] = uart_number(SLOT_UART, &after);
        }
        if (after == ':') {
            char high = uart_get(SLOT_UART);
            while (hex_digit(high) >= 0) {
                int byte = hex_digit(high) << 4 | hex_digit(uart_get(SLOT_UART));
                if (length < PAYLOAD_BYTES) {
                    payload[length++] = (uint8_t)byte;
                }
                high = uart_get(SLOT_UART);
            }
        }
        uart_puts(SLOT_UART, "= ");
        if (kind == 0) {
            ask_monitor(args);
        } else if (kind == 1 && args[0] >= PD_FIRST && args[0] < PD_PROBE) {
            tell_domain(args, length);
        } else if (kind == 2 && args[0] < SCENARIO_TOOLS) {
            ask_tool(args);
        } else {
            uart_put(SLOT_UART, '?');
        }
        uart_put(SLOT_UART, '\n');
    }
}
