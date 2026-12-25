/*
 * The system description: which domains and objects exist, and what the loader
 * puts in each domain's CSpace. boot.c, the supervisor and the agent share it.
 */

#ifndef AGENTIC_SYSTEM_H
#define AGENTIC_SYSTEM_H

/* Protection domains. All but the supervisor run the scripted agent, FS too:
 * it stands in for the buffer's server until there is a file store (#67). */
enum { PD_SUPERVISOR, PD_AGENT, PD_NEXT_CLIENT, PD_FS, PD_COUNT };

/* Objects, and the label they carry. */
enum { OBJECT_SHM, OBJECT_COUNT };
#define LABEL_CREDENTIALS 1u

/* Where every domain that has a buffer sees it. Clear of the addresses that
 * sel4utils hands out, which start at 0x10000000. */
#define BUFFER_VADDR 0x60000000ul

/* CSpaces. No domain gets a capability to its own CNode, VSpace or thread. */
#define CSPACE_BITS 6
#define SLOT_FAULT 2      /* fixed by sel4utils on kernels without MCS */
#define SLOT_CONTROL 8    /* supervisor: requests to the monitor */
#define SLOT_REPORTS 9    /* results: agents send, the supervisor receives */
#define SLOT_COMMANDS 10  /* agent: receives its commands */
#define SLOT_COMMANDS_TO(pd) (16 + (pd)) /* supervisor: one endpoint for each agent */

/* Badges on the reports endpoint. A domain can also send on its own fault
 * capability, so a fault report shows only which domain it came from. */
#define BADGE_REPORT(pd) (1u + 2u * (pd))
#define BADGE_FAULT(pd) (2u + 2u * (pd))

/* Commands to a scripted agent: label, then one or two message registers. The
 * report has the command as its label and the result in the first register. */
enum {
    CMD_NOTHING = 1,
    CMD_COUNT_CAPS, /* how many slots of its CSpace are full */
    CMD_READ,       /* address -> value */
    CMD_WRITE,      /* address, value */
};

#endif /* AGENTIC_SYSTEM_H */
