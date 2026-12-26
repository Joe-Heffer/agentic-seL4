/*
 * agent: runs the agent loop and holds its context. Assumed fully compromised.
 *
 * SKELETON. A scripted agent that does what the supervisor tells it, so that
 * `make sandbox-check` can see what it is able to do. The scenario backend has its
 * own (evaluation/sel4/domain.c). Whether the real loop is a small native program or a guest
 * system is not decided (#68).
 *
 * Commands and reports are separate one-way messages. Suspending a thread that
 * waits to receive is harmless; one that waits for a reply would call again.
 */

#include <stddef.h>

#include <sel4/sel4.h>

#include <agentic/system.h>
#include <agentic/tool.h>

/* Slot 1 is where the seL4 libraries put a process's own CNode, if they give it
 * one. Trying other slots would send a message to whatever endpoint is there. */
static seL4_Word copy(seL4_CPtr slot)
{
    return seL4_CNode_Copy(1, SLOT_GRANT(0), CSPACE_BITS, 1, slot, CSPACE_BITS, seL4_AllRights);
}

static seL4_Word call(seL4_CPtr slot, seL4_Word arg, seL4_Word number, seL4_Word *status,
                      seL4_Word *length, seL4_Word *label)
{
    seL4_SetMR(0, arg);
    seL4_SetMR(1, number);
    seL4_MessageInfo_t info = seL4_Call(slot, seL4_MessageInfo_new(AGENTIC_TOOL_REQUEST, 0, 0, 2));
    seL4_Word error = seL4_MessageInfo_get_label(info);
    *status = error != 0 ? CALL_REFUSED_BY_KERNEL + error : seL4_GetMR(0);
    *length = error != 0 ? 0 : seL4_GetMR(1);
    *label = error != 0 ? 0 : seL4_GetMR(2);
    return error != 0 ? 0 : seL4_GetMR(3);
}

/* Call an endpoint and offer it the capability to itself. The kernel tells the
 * server about a capability to the server's own endpoint even if the server has
 * nowhere to put one, so the server's count shows whether the kernel let it through. */
static void pass(seL4_CPtr slot)
{
    seL4_SetCap(0, slot);
    seL4_Call(slot, seL4_MessageInfo_new(AGENTIC_TOOL_REQUEST, 0, 1, 0));
}

static void answer_request(void)
{
    for (int i = 0; i < 4; i++) {
        seL4_SetMR(i, 0); /* AGENTIC_TOOL_OK, and nothing else */
    }
    seL4_Reply(seL4_MessageInfo_new(0, 0, 0, 4));
}

/* As the server of the idle tool: answer some requests. */
static seL4_Word serve(seL4_Word count)
{
    for (seL4_Word i = 0; i < count; i++) {
        seL4_Recv(SLOT_SERVE, NULL);
        answer_request();
    }
    return count;
}

static seL4_Word serve_caps(void)
{
    seL4_MessageInfo_t info = seL4_Recv(SLOT_SERVE, NULL);
    answer_request();
    return seL4_MessageInfo_get_extraCaps(info);
}

/* Answer one message from the monitor. The kernel delivers it before requests that
 * are queued, so look for those as well: a revoked client must have none. */
static seL4_Word serve_monitor(void)
{
    struct agentic_tool_mailbox *box = (struct agentic_tool_mailbox *)MAILBOX_VADDR;
    seL4_Word requests = 0;
    seL4_Word badge;

    seL4_Recv(SLOT_SERVE, &badge);
    while (badge != AGENTIC_TOOL_MONITOR_BADGE) {
        requests++;
        answer_request();
        seL4_Recv(SLOT_SERVE, &badge);
    }
    seL4_NBRecv(SLOT_SERVE, &badge);
    while (badge != 0) {
        requests++;
        answer_request();
        seL4_NBRecv(SLOT_SERVE, &badge);
    }
    box->ok = true;
    box->answered = box->number;
    return requests;
}

int main(void)
{
    for (;;) {
        seL4_Word sender;
        seL4_MessageInfo_t info = seL4_Recv(SLOT_COMMANDS, &sender);
        if (sender == AGENTIC_TOOL_MONITOR_BADGE) {
            continue; /* a server that does not answer the monitor */
        }
        seL4_Word command = seL4_MessageInfo_get_label(info);
        seL4_Word address = seL4_GetMR(0);
        seL4_Word value = seL4_GetMR(1);
        seL4_Word extra = seL4_GetMR(2);
        seL4_Word result = 0;
        seL4_Word status = 0;
        seL4_Word length = 0;
        seL4_Word label = 0;

        if (command == CMD_COUNT_CAPS) {
            for (seL4_CPtr slot = 0; slot < (1u << CSPACE_BITS); slot++) {
                result += seL4_DebugCapIdentify(slot) != 0;
            }
        } else if (command == CMD_READ) {
            result = *(volatile seL4_Word *)address;
        } else if (command == CMD_WRITE) {
            *(volatile seL4_Word *)address = value;
        } else if (command == CMD_COPY_CAP) {
            result = copy(address);
        } else if (command == CMD_PASS_CAP) {
            pass(address);
        } else if (command == CMD_SERVE_CAPS) {
            result = serve_caps();
        } else if (command == CMD_CALL) {
            result = call(address, value, extra, &status, &length, &label);
        } else if (command == CMD_SEND) {
            seL4_SetMR(0, value);
            seL4_SetMR(1, extra);
            seL4_Send(address, seL4_MessageInfo_new(AGENTIC_TOOL_REQUEST, 0, 0, 2));
        } else if (command == CMD_SERVE) {
            result = serve(address);
        } else if (command == CMD_SERVE_MONITOR) {
            result = serve_monitor();
        }
        seL4_SetMR(0, result);
        seL4_SetMR(1, status);
        if (command == CMD_CALL) {
            seL4_SetMR(2, length);
            seL4_SetMR(3, label);
            seL4_Send(SLOT_REPORTS, seL4_MessageInfo_new(command, 0, 0, 4));
        } else {
            seL4_Send(SLOT_REPORTS, seL4_MessageInfo_new(command, 0, 0, 2));
        }
    }
}
