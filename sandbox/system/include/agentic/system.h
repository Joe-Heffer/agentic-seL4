/*
 * The system description: which domains and objects exist, and what the loader
 * puts in each domain's CSpace. boot.c, the supervisor and the agent share it.
 */

#ifndef AGENTIC_SYSTEM_H
#define AGENTIC_SYSTEM_H

/* Protection domains. The supervisor, the file store and the sanitiser run their
 * own programs. The others run the scripted agent, FS too: it stands in for the server of the
 * buffer, and for a tool server that answers only when it is told to. */
enum {
    PD_SUPERVISOR,
    PD_AGENT,
    PD_NEXT_CLIENT,
    PD_NARROW_CLIENT,
    PD_SPARE_CLIENT,
    PD_FS,
    PD_FILE_STORE,
    PD_SANITISER,
    PD_COUNT
};

/* Objects. The buffer has a label. The tools have none: `mint` does not taint the
 * holder with a tool's label yet, so boot.c does not create one with a label. */
enum { OBJECT_SHM, OBJECT_FILES, OBJECT_IDLE_TOOL, OBJECT_SANITISER, OBJECT_COUNT };
#define LABEL_CREDENTIALS 1u
#define LABEL_PERSONAL 2u

/* Where every domain that has a buffer sees it. Clear of the addresses that
 * sel4utils hands out, which start at 0x10000000. */
#define BUFFER_VADDR 0x60000000ul
/* Where a tool server sees its mailbox (agentic/tool.h). */
#define MAILBOX_VADDR 0x60200000ul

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

/* A tool server's addresses have more bits, which select a slot in its reply
 * CNode. Slot 0 of the root answers to every address below 2^8, which includes
 * SLOT_FAULT. */
#define TOOL_SLOT_FAULT 0
#define TOOL_SLOT_ENDPOINT 1
#define TOOL_SLOT_REPLIES 2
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
