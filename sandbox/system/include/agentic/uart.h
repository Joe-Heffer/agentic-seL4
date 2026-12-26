/*
 * Driver for the serial port that leads out of the system, by polling or with its
 * receive interrupt. The kernel's console is another port.
 *
 *   pc99      the second 16550, behind I/O ports
 *   bcm2711   UART0 of the Raspberry Pi 4, a PL011 behind a page of device memory
 *
 * `uart` is how the caller reaches the device: a capability to the I/O ports on pc99,
 * and the address of the page on bcm2711.
 */

#ifndef AGENTIC_UART_H
#define AGENTIC_UART_H

#include <stdbool.h>
#include <stdint.h>

#include <sel4/sel4.h>

#include <agentic/system.h>

#ifdef CONFIG_PLAT_BCM2711

/* Section 11.5 of "BCM2711 ARM Peripherals", and interrupt 57 of the VideoCore, which
 * the GIC sees as 96 + 57. */
#define UART_PADDR 0xfe201000ul
#define UART_IRQ 153

/* How a domain reaches the port, if the loader gave it one with this slot. */
#define UART_HANDLE(slot) UART_VADDR

/* Byte offsets of the registers. */
enum {
    UART_DATA = 0x00,
    UART_FLAGS = 0x18,
    UART_SPEED = 0x24,
    UART_SPEED_FRACTION = 0x28,
    UART_LINE = 0x2c,
    UART_CONTROL = 0x30,
    UART_INTERRUPTS = 0x38,
};
#define UART_RECEIVE_EMPTY (1u << 4) /* UART_FLAGS */
#define UART_SEND_FULL (1u << 5)

static inline uint32_t uart_read(seL4_Word uart, seL4_Word reg)
{
    return *(volatile uint32_t *)(uart + reg);
}

static inline void uart_write(seL4_Word uart, seL4_Word reg, uint32_t value)
{
    *(volatile uint32_t *)(uart + reg) = value;
}

/* Interrupts come when the queue fills up, or after a pause. */
static inline void uart_init(seL4_Word uart, bool interrupts)
{
    uart_write(uart, UART_INTERRUPTS, 0);
    uart_write(uart, UART_CONTROL, 0);
    uart_write(uart, UART_SPEED, 26); /* 115200, from the firmware's 48 MHz clock */
    uart_write(uart, UART_SPEED_FRACTION, 3);
    uart_write(uart, UART_LINE, 0x70);     /* 8 bits, no parity, 1 stop bit, with queues */
    uart_write(uart, UART_CONTROL, 0x301); /* on, in both directions */
    uart_write(uart, UART_INTERRUPTS, interrupts ? 0x50 : 0);
}

static inline void uart_stop_interrupts(seL4_Word uart)
{
    uart_write(uart, UART_INTERRUPTS, 0);
}

static inline bool uart_received(seL4_Word uart)
{
    return (uart_read(uart, UART_FLAGS) & UART_RECEIVE_EMPTY) == 0;
}

static inline bool uart_can_send(seL4_Word uart)
{
    return (uart_read(uart, UART_FLAGS) & UART_SEND_FULL) == 0;
}

#else

/* The second serial port of a PC, and its interrupt line. */
#define UART_FIRST_PORT 0x2f8
#define UART_IRQ_PIN 3

#define UART_HANDLE(slot) (slot)

/* Register numbers, from the first port. */
enum {
    UART_DATA = 0,
    UART_INTERRUPTS = 1,
    UART_QUEUE = 2,
    UART_LINE = 3,
    UART_MODEM = 4,
    UART_STATUS = 5,
};
#define UART_STATUS_RECEIVED 0x01
#define UART_STATUS_CAN_SEND 0x20

static inline uint32_t uart_read(seL4_Word uart, seL4_Word reg)
{
    return seL4_X86_IOPort_In8(uart, (seL4_Uint16)(UART_FIRST_PORT + reg)).result;
}

static inline void uart_write(seL4_Word uart, seL4_Word reg, uint32_t value)
{
    /* It fails only for a port outside the capability's range, and every register is
     * inside it. */
    (void)seL4_X86_IOPort_Out8(uart, (seL4_Uint16)(UART_FIRST_PORT + reg), value);
}

/* Interrupts come at 14 bytes, or after a pause. */
static inline void uart_init(seL4_Word uart, bool interrupts)
{
    uart_write(uart, UART_INTERRUPTS, 0);
    uart_write(uart, UART_LINE, 0x80); /* the next two set the speed: 115200 */
    uart_write(uart, UART_DATA, 1);
    uart_write(uart, UART_INTERRUPTS, 0);
    uart_write(uart, UART_LINE, 0x03);  /* 8 bits, no parity, 1 stop bit */
    uart_write(uart, UART_QUEUE, 0xc7); /* on, and emptied */
    uart_write(uart, UART_MODEM, 0x0b); /* ready, and let interrupts through */
    uart_write(uart, UART_INTERRUPTS, interrupts ? 0x01 : 0);
}

static inline void uart_stop_interrupts(seL4_Word uart)
{
    uart_write(uart, UART_INTERRUPTS, 0);
}

static inline bool uart_received(seL4_Word uart)
{
    return (uart_read(uart, UART_STATUS) & UART_STATUS_RECEIVED) != 0;
}

static inline bool uart_can_send(seL4_Word uart)
{
    return (uart_read(uart, UART_STATUS) & UART_STATUS_CAN_SEND) != 0;
}

#endif

static inline uint8_t uart_take(seL4_Word uart)
{
    return (uint8_t)uart_read(uart, UART_DATA);
}

static inline void uart_send(seL4_Word uart, uint8_t byte)
{
    while (!uart_can_send(uart)) {
    }
    uart_write(uart, UART_DATA, byte);
}

#endif /* AGENTIC_UART_H */
