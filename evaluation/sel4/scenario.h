/*
 * What the parts of the scenario image share: the system description, the commands,
 * and the serial port that the host sends them over. evaluation/sel4_qemu.py is the
 * other end and repeats the numbers; evaluation/tests/test_sel4_qemu.py compares them.
 *
 * Every line is a list of hexadecimal numbers. A line can end in ":" and a payload,
 * also in hexadecimal. The first lines describe the system (boot.c). The rest are
 * requests (driver.c), each with a one-line reply.
 */

#ifndef SCENARIO_H
#define SCENARIO_H

#include <stdbool.h>
#include <stdint.h>

#include <sel4/sel4.h>
#include <utils/util.h>
/* Needs the log level that util.h sets. */
#include <sel4utils/sel4_zf_logif.h>

#include <agentic/system.h>
#include <agentic/tool.h>
#include <agentic/uart.h>

/* Domains: the driver, scripted domains that play the agent and others, a scripted
 * domain of the lowest priority, and one server for each tool. */
#define SCENARIO_DOMAINS 4
#define SCENARIO_TOOLS 4
#define SCENARIO_BUFFERS 4
#define SCENARIO_STORES 4
enum { PD_DRIVER, PD_FIRST, PD_PROBE = PD_FIRST + SCENARIO_DOMAINS, PD_FIRST_TOOL };
#define PD_TOTAL (PD_FIRST_TOOL + SCENARIO_TOOLS)

/* Object numbers: tools first, then memory: buffers, stores, and one buffer for each
 * tool, shared with its client. `n` counts memory only. */
#define SCENARIO_MEMORY_VADDR(n) (BUFFER_VADDR + ((n) << seL4_PageBits))

/* What a tool server runs: a script, or one of the servers in sandbox/tools. */
enum {
    PROGRAM_SCRIPTED,
    PROGRAM_SANITISER, /* at most one */
    PROGRAM_FILE_STORE,
    PROGRAM_CREDENTIAL_STORE,
    PROGRAM_CODE_EXEC,
    /* At most one of each: the link to its service decides what it is. */
    PROGRAM_LLM_INFERENCE,
    PROGRAM_WEB_FETCH,
    PROGRAM_EMAIL,
    PROGRAM_COUNT
};

/* The driver's CSpace. It also has NETWORK_SLOT_WAKE, from 12 up. */
#define SLOT_UART 11
#define SLOT_TCB(pd) (32 + (pd))
#define SLOT_TOOL(object) (48 + (object))
#define SLOT_SINK(object) (56 + (object)) /* of a networked tool */
#define DRIVER_UART UART_HANDLE(SLOT_UART)
/* A tool server's CSpace: the I/O port of its sink, if it is external. */
#define TOOL_SLOT_SINK 3

/* pc99: one QEMU debug console for each external tool. The ports are unused by the
 * devices of QEMU's pc machine; 0x510 is its firmware interface. */
#define SINK_PORT(tool) (0x5a0 + (tool))
/* bcm2711: QEMU's machine has no spare device, but it keeps the guest's memory in a
 * file. Each external tool has a page there that no other domain has: the number of
 * bytes written, then the bytes. The pages are far apart because the allocator uses the
 * memory next to one it has just given out. */
#define SINK_PADDR(tool) (0x60000000ul + 0x1000000ul * (tool))
#define SINK_PAGE_VADDR 0x60600000ul
#define DRIVER_SINK_VADDR(tool) (SINK_PAGE_VADDR + 0x1000ul * (tool))

/* Write one byte where the host sees it. `sink` is a capability to the port on pc99, and
 * the page on bcm2711. A byte that did not arrive would hide a leak, so stop. */
static inline void sink_put(seL4_Word sink, seL4_Word port, uint8_t byte)
{
#ifdef CONFIG_ARCH_ARM
    volatile seL4_Word *count = (volatile seL4_Word *)sink;
    volatile uint8_t *bytes = (volatile uint8_t *)(count + 1);

    (void)port;
    ZF_LOGF_IF(*count >= BIT(seL4_PageBits) - sizeof *count, "the leak oracle is full");
    bytes[*count] = byte;
    *count = *count + 1;
#else
    int error = seL4_X86_IOPort_Out8(sink, (seL4_Uint16)port, byte);
    ZF_LOGF_IFERR(error, "cannot write to the leak oracle");
#endif
}

/* Messages: these registers, then the payload. */
#define PAYLOAD_WORDS 64
#define PAYLOAD_BYTES (PAYLOAD_WORDS * sizeof(seL4_Word))
#define COMMAND_PAYLOAD 4 /* three arguments and the payload's length */
#define REPORT_PAYLOAD 3  /* result, status and the payload's length  */
#define REQUEST_PAYLOAD 2 /* argument and request number              */

/* Commands to a scripted domain. */
enum {
    DO_NOTHING = 1,
    DO_COUNT, /* first slot, last slot -> how many are full       */
    DO_COPY,  /* slot -> the kernel's error, or 0 if it was copied */
    DO_LOAD,  /* address -> status 1 if it faulted, payload        */
    DO_STORE, /* address, payload -> status 1 if it faulted        */
    DO_ZERO,  /* address -> 1 if the page is zero; status as above */
    DO_CALL,  /* slot, request, number, payload -> as CMD_CALL     */
    DO_SEND,  /* the same, one way                                 */
    DO_CONTROL, /* operation: ask the monitor -> kernel's error    */
};

/* Requests to a scripted tool. The payload's length is above these bits. */
#define REQUEST_OP_BITS 8
enum {
    TOOL_CALL = 1, /* act on the payload now               */
    TOOL_HOLD,     /* act on it and answer when told to    */
    TOOL_SEND,     /* put it in the tool's own queue       */
    /* Only from the driver, with the badge below. */
    TOOL_SINK,     /* set the port to write to             */
    TOOL_PROCESS,  /* act on the queue -> how many         */
    TOOL_COMPLETE, /* act on held calls -> how many        */
    TOOL_QUEUED,   /* badge -> how many are in the queue   */
    TOOL_HELD,     /* badge -> how many calls are held     */
    TOOL_ACCEPTED, /* badge -> requests taken, ever        */
    TOOL_RESPONSE, /* length, payload: answer calls with it */
    TOOL_FORWARD,  /* length, payload: act on it now       */
};
#define BADGE_DRIVER (AGENTIC_TOOL_CLIENTS - 1)

static inline void get_payload(uint8_t *bytes, int first, seL4_Word length)
{
    for (seL4_Word i = 0; i < length && i < PAYLOAD_BYTES; i++) {
        bytes[i] = (uint8_t)(seL4_GetMR(first + (int)(i / 8)) >> (8 * (i % 8)));
    }
}

static inline void set_payload(const uint8_t *bytes, int first, seL4_Word length)
{
    for (seL4_Word w = 0; w * 8 < length; w++) {
        seL4_Word word = 0;
        for (seL4_Word i = 0; i < 8 && w * 8 + i < length; i++) {
            word |= (seL4_Word)bytes[w * 8 + i] << (8 * i);
        }
        seL4_SetMR(first + (int)w, word);
    }
}

static inline seL4_Word payload_words(seL4_Word length)
{
    return (length + 7) / 8;
}

/* The serial port, by polling (agentic/uart.h). */
static inline char uart_get(seL4_Word port)
{
    while (!uart_received(port)) {
    }
    return (char)uart_take(port);
}

static inline void uart_put(seL4_Word port, char c)
{
    uart_send(port, (uint8_t)c);
}

static inline void uart_puts(seL4_Word port, const char *text)
{
    while (*text != '\0') {
        uart_put(port, *text++);
    }
}

static inline int hex_digit(char c)
{
    return c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : -1;
}

/* Read one number, and the character after it. */
static inline seL4_Word uart_number(seL4_Word port, char *after)
{
    seL4_Word n = 0;
    char c = uart_get(port);
    while (hex_digit(c) >= 0) {
        n = n << 4 | (seL4_Word)hex_digit(c);
        c = uart_get(port);
    }
    *after = c;
    return n;
}

/* Read a payload, up to the end of the line. Returns its length. */
static inline seL4_Word uart_payload(seL4_Word port, uint8_t *bytes)
{
    seL4_Word length = 0;
    char high = uart_get(port);
    while (hex_digit(high) >= 0) {
        int byte = hex_digit(high) << 4 | hex_digit(uart_get(port));
        if (length < PAYLOAD_BYTES) {
            bytes[length++] = (uint8_t)byte;
        }
        high = uart_get(port);
    }
    return length;
}

static inline void uart_put_number(seL4_Word port, seL4_Word n)
{
    int shift = 60;
    while (shift > 0 && (n >> shift) == 0) {
        shift -= 4;
    }
    for (; shift >= 0; shift -= 4) {
        uart_put(port, "0123456789abcdef"[(n >> shift) & 0xf]);
    }
}

#endif /* SCENARIO_H */
