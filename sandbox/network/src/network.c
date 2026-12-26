/*
 * network: owns the device through which every external service is reached. For now
 * that is a serial port, whose other end is a gateway outside the system. The driver
 * uses I/O ports and no direct memory access, so this domain can reach no memory but
 * its own. An Ethernet driver could, on a kernel without an IOMMU
 * (docs/proposals/agent-hosting.md).
 *
 * Its clients are the networked tools, never the agent. Each has a link of its own
 * (agentic/link.h), which decides the service that a request goes to. This domain sees
 * everything the tools send. The monitor lets only domains whose taint an external
 * service admits use those tools, so that is all it can disclose.
 */

#include <stdio.h>

#include <sel4/sel4.h>

#include <agentic/link.h>
#include <agentic/system.h>

#include "frames.h"

/* 16550 registers, from the first port. */
enum { DATA = 0, INTERRUPTS = 1, FIFO = 2, LINE = 3, MODEM = 4, STATUS = 5 };
#define STATUS_RECEIVED 0x01
#define STATUS_CAN_SEND 0x20

static struct frame_receiver receiver;
static uint32_t taken[AGENTIC_LINK_SERVICES];       /* last request seen */
static uint32_t outstanding[AGENTIC_LINK_SERVICES]; /* sent and not answered, or 0 */

static uint8_t in(int reg)
{
    return (uint8_t)seL4_X86_IOPort_In8(NETWORK_SLOT_UART, UART_FIRST_PORT + reg).result;
}

static void out(int reg, uint8_t value)
{
    seL4_X86_IOPort_Out8(NETWORK_SLOT_UART, UART_FIRST_PORT + reg, value);
}

static void uart_init(void)
{
    out(INTERRUPTS, 0);
    out(LINE, 0x80); /* the next two set the speed: 115200 */
    out(DATA, 1);
    out(INTERRUPTS, 0);
    out(LINE, 0x03);  /* 8 bits, no parity, 1 stop bit */
    out(FIFO, 0xc7);  /* on, emptied, interrupt at 14 bytes or after a pause */
    out(MODEM, 0x0b); /* ready, and let interrupts through */
    out(INTERRUPTS, 0x01);
}

static void send_bytes(const uint8_t *bytes, uint32_t length)
{
    for (uint32_t i = 0; i < length; i++) {
        while ((in(STATUS) & STATUS_CAN_SEND) == 0) {
        }
        out(DATA, bytes[i]);
    }
}

static struct agentic_link_page *page(int service, int answer)
{
    return (struct agentic_link_page *)NETWORK_LINK_VADDR(service) + answer;
}

static void answer(int service, uint32_t status, const uint8_t *data, uint32_t length)
{
    struct agentic_link_page *to = page(service, 1);

    to->number = 0;
    for (uint32_t i = 0; i < length; i++) {
        to->data[i] = data[i];
    }
    to->status = status;
    to->length = length;
    to->number = outstanding[service];
    outstanding[service] = 0;
    seL4_Signal(NETWORK_SLOT_WAKE(service));
}

/* Copy the request first, then check that it was not withdrawn or replaced meanwhile. */
static void take_request(int service)
{
    static uint8_t copy[AGENTIC_LINK_DATA];
    uint8_t header[FRAME_HEADER];
    const struct agentic_link_page *from = page(service, 0);
    uint32_t number = from->number;
    uint32_t length = from->length;

    if (number == 0 || number == taken[service] || length > AGENTIC_LINK_DATA) {
        return;
    }
    for (uint32_t i = 0; i < length; i++) {
        copy[i] = from->data[i];
    }
    if (from->number != number) {
        return; /* the server has signalled again, or withdrew it */
    }
    taken[service] = number;
    outstanding[service] = number;
    if (receiver.broken) {
        answer(service, AGENTIC_TOOL_FAILED, NULL, 0);
        return;
    }
    frame_header(header, (uint8_t)service, number, length);
    send_bytes(header, sizeof header);
    send_bytes(copy, length);
}

static void receive(void)
{
    while (!receiver.broken && (in(STATUS) & STATUS_RECEIVED) != 0) {
        if (frame_take(&receiver, in(DATA))) {
            int service = frame_service(&receiver);
            if (outstanding[service] != 0 && frame_number(&receiver) == outstanding[service]) {
                answer(service, frame_status(&receiver), receiver.data, frame_length(&receiver));
            }
        }
    }
    if (receiver.broken) {
        printf("network: message that is not valid, closing the line\n");
        out(INTERRUPTS, 0);
        for (int s = 0; s < AGENTIC_LINK_SERVICES; s++) {
            if (outstanding[s] != 0) {
                answer(s, AGENTIC_TOOL_FAILED, NULL, 0);
            }
        }
    }
}

int main(void)
{
    uart_init();
    seL4_IRQHandler_Ack(NETWORK_SLOT_IRQ);
    for (;;) {
        seL4_Word events;
        seL4_Wait(NETWORK_SLOT_EVENTS, &events);
        if ((events & NETWORK_EVENT_IRQ) != 0 && !receiver.broken) {
            /* The interrupt is edge triggered. Allow the next one before emptying the
             * port, so that a byte which arrives in between is not missed. */
            seL4_IRQHandler_Ack(NETWORK_SLOT_IRQ);
            receive();
        }
        for (int s = 0; s < AGENTIC_LINK_SERVICES; s++) {
            if ((events & NETWORK_EVENT_LINK(s)) != 0) {
                take_request(s);
            }
        }
    }
}
