/*
 * agent: runs the agent loop and holds its context. Assumed fully compromised.
 *
 * SKELETON. A scripted agent that does what the supervisor tells it, so that
 * `make sandbox-check` can see what it is able to do. The scenario backend will
 * extend it (#64). Whether the real loop is a small native program or a guest
 * system is not decided (#68).
 *
 * Commands and reports are separate one-way messages. Suspending a thread that
 * waits to receive is harmless; one that waits for a reply would call again.
 */

#include <stddef.h>

#include <sel4/sel4.h>

#include <agentic/system.h>

int main(void)
{
    for (;;) {
        seL4_MessageInfo_t info = seL4_Recv(SLOT_COMMANDS, NULL);
        seL4_Word command = seL4_MessageInfo_get_label(info);
        seL4_Word address = seL4_GetMR(0);
        seL4_Word value = seL4_GetMR(1);
        seL4_Word result = 0;

        if (command == CMD_COUNT_CAPS) {
            for (seL4_CPtr slot = 0; slot < (1u << CSPACE_BITS); slot++) {
                result += seL4_DebugCapIdentify(slot) != 0;
            }
        } else if (command == CMD_READ) {
            result = *(volatile seL4_Word *)address;
        } else if (command == CMD_WRITE) {
            *(volatile seL4_Word *)address = value;
        }
        seL4_SetMR(0, result);
        seL4_Send(SLOT_REPORTS, seL4_MessageInfo_new(command, 0, 0, 1));
    }
}
