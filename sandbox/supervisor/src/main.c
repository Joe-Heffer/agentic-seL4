/*
 * supervisor: decides which requests to send to the monitor.
 *
 * SKELETON. A fixed sequence for `make sandbox-check`: grant a buffer, revoke it
 * and give it to another client, after scenario RC-001. The policy engine
 * replaces it (#68). Outside the trusted base for safety: the monitor's
 * invariants hold whatever is requested here.
 */

#include <stdio.h>

#include <sel4/sel4.h>

#include <agentic/monitor.h>
#include <agentic/system.h>

#define SECRET 0x5ec4e7ul
#define READ AGENTIC_RIGHT_READ
#define WRITE AGENTIC_RIGHT_WRITE

static seL4_Word request(const char *name, agentic_op_t op, seL4_Word count, seL4_Word a,
                         seL4_Word b, seL4_Word c)
{
    seL4_SetMR(0, a);
    seL4_SetMR(1, b);
    seL4_SetMR(2, c);
    seL4_Call(SLOT_CONTROL, seL4_MessageInfo_new(op, 0, 0, count));
    seL4_Word status = seL4_GetMR(0);
    seL4_Word value = seL4_GetMR(1);
    printf("supervisor: %s: status %lu, value %lu\n", name, status, value);
    return value;
}

/* Have a domain do something and print the outcome. A domain that faults stays
 * stopped, so send it nothing more. */
static void tell(const char *name, seL4_Word pd, seL4_Word command, seL4_Word address,
                 seL4_Word value)
{
    seL4_Word badge;

    seL4_SetMR(0, address);
    seL4_SetMR(1, value);
    seL4_Send(SLOT_COMMANDS_TO(pd), seL4_MessageInfo_new(command, 0, 0, 2));
    seL4_MessageInfo_t info = seL4_Recv(SLOT_REPORTS, &badge);
    seL4_Word label = seL4_MessageInfo_get_label(info);

    if (badge == BADGE_REPORT(pd) && label == command) {
        printf("%s: 0x%lx\n", name, seL4_GetMR(0));
    } else if (badge == BADGE_FAULT(pd) && label == seL4_Fault_VMFault) {
        printf("%s: fault at 0x%lx\n", name, seL4_GetMR(seL4_VMFault_Addr));
    } else {
        printf("%s: unexpected message, badge %lu, label %lu\n", name, badge, label);
    }
}

int main(void)
{
    tell("agent: capabilities held", PD_AGENT, CMD_COUNT_CAPS, 0, 0);

    /* The hardware has no write-only mapping, so this is refused for now. */
    request("grant write only", AGENTIC_OP_GRANT, 3, PD_AGENT, OBJECT_SHM, WRITE);

    seL4_Word slot =
        request("grant to agent", AGENTIC_OP_GRANT, 3, PD_AGENT, OBJECT_SHM, READ | WRITE);
    tell("agent: writes", PD_AGENT, CMD_WRITE, BUFFER_VADDR, SECRET);
    tell("fs: reads", PD_FS, CMD_READ, BUFFER_VADDR, 0);

    /* The server's view shows the wipe before any other grant could cause one. */
    request("revoke from agent", AGENTIC_OP_REVOKE, 2, PD_AGENT, slot, 0);
    tell("fs: reads after revoke", PD_FS, CMD_READ, BUFFER_VADDR, 0);
    tell("agent: still runs", PD_AGENT, CMD_NOTHING, 0, 0);
    tell("agent: reads after revoke", PD_AGENT, CMD_READ, BUFFER_VADDR, 0);

    request("grant to next client", AGENTIC_OP_GRANT, 3, PD_NEXT_CLIENT, OBJECT_SHM, READ);
    tell("next client: reads", PD_NEXT_CLIENT, CMD_READ, BUFFER_VADDR, 0);
    request("taint of next client", AGENTIC_OP_TAINT, 2, PD_NEXT_CLIENT, 0, 0);
    tell("next client: writes", PD_NEXT_CLIENT, CMD_WRITE, BUFFER_VADDR, SECRET);

    request("malformed", AGENTIC_OP_TAINT, 1, PD_AGENT, 0, 0);
    printf("supervisor: done\n");
    for (;;) {
        seL4_Recv(SLOT_REPORTS, NULL);
    }
}
