/*
 * supervisor: decides which requests to send to the monitor.
 *
 * SKELETON. A fixed sequence that shows the control endpoint works, for
 * `make sandbox-check`. The policy engine replaces it (#68). Outside the trusted
 * base for safety: the monitor's invariants hold whatever is requested here.
 */

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#include <sel4/sel4.h>
#include <sel4utils/process.h>

#include <agentic/monitor.h>

/* Identifiers fixed by sandbox/system/src/boot.c. */
#define PD_AGENT 1
#define OBJECT_NOTES 0

static void request(seL4_CPtr control, const char *name, agentic_op_t op, seL4_Word count)
{
    seL4_Call(control, seL4_MessageInfo_new(op, 0, 0, count));
    seL4_Word status = seL4_GetMR(0);
    seL4_Word value = seL4_GetMR(1);
    printf("supervisor: %s: status %" PRIu64 ", value %" PRIu64 "\n", name,
           (uint64_t)status, (uint64_t)value);
}

int main(int argc, char **argv)
{
    if (argc < 1) {
        printf("supervisor: no control endpoint given\n");
        return 1;
    }
    seL4_CPtr control = (seL4_CPtr)strtoul(argv[0], NULL, 10);

    /* Refused until capabilities can be installed (#65). The agent is suspended
     * and resumed on the way, so it must still start afterwards. */
    seL4_SetMR(0, PD_AGENT);
    seL4_SetMR(1, OBJECT_NOTES);
    seL4_SetMR(2, AGENTIC_RIGHT_READ);
    request(control, "grant", AGENTIC_OP_GRANT, 3);

    seL4_SetMR(0, PD_AGENT);
    seL4_SetMR(1, 1);
    request(control, "taint", AGENTIC_OP_TAINT, 2);

    seL4_SetMR(0, PD_AGENT);
    request(control, "malformed", AGENTIC_OP_TAINT, 1);

    seL4_TCB_Suspend(SEL4UTILS_TCB_SLOT);
    return 0;
}
