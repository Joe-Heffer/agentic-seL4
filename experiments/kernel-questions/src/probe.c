/*
 * The process under test. It asks the root task for a command, carries it out
 * and reports the result with the next request. The root task restarts it at
 * loop() after a fault.
 */

#include <stddef.h>
#include <stdnoreturn.h>

#include <sel4/sel4.h>

#include "common.h"

static noreturn void loop(void)
{
    /* Volatile, so that each command's access to memory happens. */
    volatile seL4_Word stack_marker = 0;
    seL4_Word result = 0;

    for (;;) {
        seL4_SetCapReceivePath(1, SLOT_RECEIVE, PROBE_CNODE_BITS);
        seL4_SetMR(0, result);
        seL4_SetMR(1, (seL4_Word)loop);
        seL4_SetMR(2, (seL4_Word)&stack_marker);
        seL4_MessageInfo_t info = seL4_Call(SLOT_HARNESS, seL4_MessageInfo_new(0, 0, 0, 3));
        seL4_Word command = seL4_GetMR(0);
        seL4_Word a = seL4_GetMR(1);
        seL4_Word b = seL4_GetMR(2);

        result = 0;
        switch (command) {
        case CMD_COUNT_CAPS:
            for (seL4_CPtr slot = 0; slot < (1u << PROBE_CNODE_BITS); slot++) {
                result += seL4_DebugCapIdentify(slot) != 0;
            }
            break;
        case CMD_COPY:
            result = seL4_CNode_Copy(a, SLOT_RECEIVE, PROBE_CNODE_BITS, a, b, PROBE_CNODE_BITS,
                                     seL4_AllRights);
            break;
        case CMD_READ:
            result = *(volatile seL4_Word *)a;
            break;
        case CMD_WRITE:
            *(volatile seL4_Word *)a = b;
            break;
        case CMD_SEND:
            seL4_SetMR(0, b);
            seL4_Send(a, seL4_MessageInfo_new(0, 0, 0, 1));
            break;
        case CMD_CALL:
            seL4_SetMR(0, b);
            info = seL4_Call(a, seL4_MessageInfo_new(0, 0, 0, 1));
            /* The kernel's own errors arrive in the label. */
            result = seL4_MessageInfo_get_label(info) != 0 ? 1000 + seL4_MessageInfo_get_label(info)
                                                           : seL4_GetMR(0);
            break;
        case CMD_RECV:
#ifdef CONFIG_KERNEL_MCS
            seL4_Wait(a, NULL);
#else
            seL4_Recv(a, NULL);
#endif
            result = seL4_GetMR(0);
            break;
        case CMD_RECEIVE_CAP:
            result = seL4_MessageInfo_get_extraCaps(info);
            break;
        case CMD_SPIN:
            while (((volatile seL4_Word *)a)[1] == 0) {
                ((volatile seL4_Word *)a)[0]++;
            }
            break;
        default:
            break;
        }
    }
}

int main(void)
{
    loop();
}
