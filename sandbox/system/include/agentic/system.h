/*
 * The system description: which domains and objects exist, and what the loader
 * puts in each domain's CSpace. boot.c, the supervisor and the agent share it.
 */

#ifndef AGENTIC_SYSTEM_H
#define AGENTIC_SYSTEM_H

#include <agentic/tool.h>

/* Protection domains. The supervisor and the four local tool servers run their
 * own programs. The others run the scripted agent, FS too: it stands in for the
 * server of OBJECT_SHM, for the idle tool, and reads the sanitiser sink page. */
enum {
    PD_SUPERVISOR,
    PD_AGENT,
    PD_NEXT_CLIENT,
    PD_NARROW_CLIENT,
    PD_SPARE_CLIENT,
    PD_STORE_CLIENT,
    PD_CRED_CLIENT,
    PD_FS,
    PD_FILE_STORE,
    PD_SANITISER,
    PD_CREDENTIAL_STORE,
    PD_CODE_EXEC,
    PD_CROWD, /* the first of several clients that use one tool at once */
    PD_COUNT = PD_CROWD + 4
};
#define CROWD (PD_COUNT - PD_CROWD)

/* Endpoint capabilities that can be live at once, for the whole system. */
#define ENDPOINT_GRANTS 40

/* Objects. Each carries a fixed label. It is empty for every tool here, since none
 * returns labelled data in a reply: credential-store delivers secrets solely
 * through its LABEL_CREDENTIALS per-client buffers. */
enum {
    OBJECT_SHM,
    OBJECT_FILES,
    OBJECT_IDLE_TOOL,
    OBJECT_SANITISER,
    OBJECT_VAULT,
    OBJECT_WORKSPACE,
    OBJECT_FS_BUF_0,
    OBJECT_FS_BUF_1,
    OBJECT_CREDENTIAL_STORE,
    OBJECT_CRED_BUF_0,
    OBJECT_CRED_BUF_1,
    OBJECT_SAN_BUF_0,
    OBJECT_CODE_EXEC,
    OBJECT_EXEC_BUF_0,
    OBJECT_EXEC_BUF_1,
    OBJECT_COUNT
};
#define LABEL_CREDENTIALS 1u
#define LABEL_PERSONAL 2u

/* Where every domain that has a buffer or store sees it. Clear of the addresses
 * that sel4utils hands out, which start at 0x10000000. */
#define BUFFER_VADDR 0x60000000ul
#define VAULT_VADDR 0x60010000ul
#define WORKSPACE_VADDR 0x60020000ul
#define FS_BUF0_VADDR 0x60030000ul
#define FS_BUF1_VADDR 0x60031000ul
#define CRED_BUF0_VADDR 0x60040000ul
#define CRED_BUF1_VADDR 0x60041000ul
#define SAN_BUF0_VADDR 0x60050000ul
#define EXEC_BUF0_VADDR 0x60060000ul
#define EXEC_BUF1_VADDR 0x60061000ul
#define SINK_VADDR 0x60070000ul
/* Where a tool server sees its mailbox (agentic/tool.h). */
#define MAILBOX_VADDR 0x60200000ul
/* Where a tool server sees its contiguous per-client buffers. */
#define TOOL_BUFFERS_VADDR 0x60300000ul

/* A tool server's two link pages, and where the network domain sees those of service n. */
#define LINK_VADDR 0x60400000ul
#define NETWORK_LINK_VADDR(n) (LINK_VADDR + 0x2000ul * (n))

/* Where a domain that drives the serial port sees its registers, if they are in memory. */
#define UART_VADDR 0x60500000ul

/* CSpaces. No domain gets a capability to its own CNode, VSpace or thread. */
#define CSPACE_BITS 8
#define SLOT_FAULT 2      /* fixed by sel4utils on kernels without MCS */
#define SLOT_CONTROL 8    /* supervisor: requests to the monitor */
#define SLOT_REPORTS 9    /* results: agents send, the supervisor receives */
#define SLOT_COMMANDS 10  /* agent: receives its commands */
#define SLOT_SERVE 11     /* FS: receives requests for the idle tool */
#define SLOT_COMMANDS_TO(pd) (16 + (pd)) /* supervisor: one endpoint for each agent */
#define SLOT_GRANT(n) (64 + (n)) /* agent: monitor grants for call, from 1 up */
#define SLOT_SEND(n) (128 + (n)) /* agent: monitor grants for one-way send, from 1 up */

/* The network domain's CSpace, besides SLOT_FAULT. */
#define NETWORK_SLOT_UART 8 /* only where the port is reached through I/O ports */
#define NETWORK_SLOT_IRQ 9
#define NETWORK_SLOT_EVENTS 10
#define NETWORK_SLOT_WAKE(service) (12 + (service))
/* Badges on its notification. */
#define NETWORK_EVENT_IRQ 1u
#define NETWORK_EVENT_LINK(service) (2u << (service))

/* A tool server's addresses have more bits, which select a slot in its reply
 * CNode. Slot 0 of the root answers to every address below 2^8, which includes
 * SLOT_FAULT. */
#define TOOL_SLOT_FAULT 0
#define TOOL_SLOT_ENDPOINT 1
#define TOOL_SLOT_REPLIES 2
#define TOOL_SLOT_NETWORK 4 /* wakes the network domain. 3 is used in scenario.h */
#define TOOL_ADDRESS(slot) ((unsigned long)(slot) << AGENTIC_TOOL_CLIENT_BITS)

/* Badges on the reports endpoint. A domain can also send on its own fault
 * capability, so a fault report shows only which domain it came from. */
#define BADGE_REPORT(pd) (1u + 2u * (pd))
#define BADGE_FAULT(pd) (2u + 2u * (pd))

/* Commands to a scripted agent: label, then up to three message registers. The
 * report has the command as its label and the result in the first register. */
enum {
    CMD_NOTHING = 1,
    CMD_COUNT_CAPS, /* how many slots of its CSpace are full */
    CMD_COPY_CAP,   /* slot -> the kernel's error, or 0 if it was copied */
    CMD_PASS_CAP,   /* slot: calls it and sends the same capability along */
    CMD_SERVE_CAPS, /* answer one request -> how many capabilities came with it */
    CMD_READ,       /* address -> value */
    CMD_WRITE,      /* address, value */
    CMD_CALL,       /* slot, argument, request number -> value, then status */
    CMD_SEND,       /* slot, argument, request number -> 0 (one-way send) */
    CMD_SERVE,      /* requests -> how many came. Answers that many */
    CMD_SERVE_MONITOR, /* answer one message from the monitor -> how many requests
                        * came before it or were queued behind it */
};
#define CALL_REFUSED_BY_KERNEL 1000 /* added to the kernel's error number */

#endif /* AGENTIC_SYSTEM_H */
