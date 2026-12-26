/*
 * network: owns the device through which every external service is reached. For now
 * that is a serial port, whose other end is a gateway outside the system. The driver
 * (agentic/uart.h) uses no direct memory access, so this domain can reach no memory but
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
#include <agentic/uart.h>

#include "frames.h"

#define NETWORK_UART UART_HANDLE(NETWORK_SLOT_UART)

static struct frame_receiver receiver;
static uint32_t taken[AGENTIC_LINK_SERVICES];       /* last request seen */
static uint32_t outstanding[AGENTIC_LINK_SERVICES]; /* sent and not answered, or 0 */

static void send_bytes(const uint8_t *bytes, uint32_t length)
{
    for (uint32_t i = 0; i < length; i++) {
        uart_send(NETWORK_UART, bytes[i]);
    }
}

static struct agentic_link_page *page(seL4_Word service, int answer)
{
    return (struct agentic_link_page *)NETWORK_LINK_VADDR(service) + answer;
}

static void answer(seL4_Word service, uint32_t status, const uint8_t *data, uint32_t length)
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
static void take_request(seL4_Word service)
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
    while (!receiver.broken && uart_received(NETWORK_UART)) {
        if (frame_take(&receiver, uart_take(NETWORK_UART))) {
            seL4_Word service = frame_service(&receiver);
            if (outstanding[service] != 0 && frame_number(&receiver) == outstanding[service]) {
                answer(service, frame_status(&receiver), receiver.data, frame_length(&receiver));
            }
        }
    }
    if (receiver.broken) {
        printf("network: message that is not valid, closing the line\n");
        uart_stop_interrupts(NETWORK_UART);
        for (seL4_Word s = 0; s < AGENTIC_LINK_SERVICES; s++) {
            if (outstanding[s] != 0) {
                answer(s, AGENTIC_TOOL_FAILED, NULL, 0);
            }
        }
    }
}

int main(void)
{
    uart_init(NETWORK_UART, true);
    /* An acknowledgement that fails stops further interrupts. The callers then wait
     * until they are revoked. */
    (void)seL4_IRQHandler_Ack(NETWORK_SLOT_IRQ);
    for (;;) {
        seL4_Word events;
        seL4_Wait(NETWORK_SLOT_EVENTS, &events);
        if ((events & NETWORK_EVENT_IRQ) != 0 && !receiver.broken) {
            /* The interrupt is edge triggered on pc99. Allow the next one before emptying
             * the port, so that a byte which arrives in between is not missed. On bcm2711
             * it is level triggered, and this order only wakes the domain once more. */
            (void)seL4_IRQHandler_Ack(NETWORK_SLOT_IRQ); /* as above */
            receive();
        }
        for (seL4_Word s = 0; s < AGENTIC_LINK_SERVICES; s++) {
            if ((events & NETWORK_EVENT_LINK(s)) != 0) {
                take_request(s);
            }
        }
    }
}
