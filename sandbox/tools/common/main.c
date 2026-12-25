/*
 * Entry point shared by every tool server: one message at a time.
 *
 * On a kernel without MCS, a server that answers a call later has to save the
 * reply capability in a CNode. It gets a CNode of its own for that, separate from
 * its CSpace's root, with one slot for each client. The kernel does not copy reply
 * capabilities, and no other capability can get in: nobody has the grant right to
 * send one, and the server cannot name its endpoint as a source to copy from.
 *
 * Arguments: the endpoint, then the first address of the reply CNode. Slot 0 of
 * that CNode, which no client uses, holds the capability to the CNode itself.
 */

#include <stdio.h>
#include <stdlib.h>

#include <sel4/sel4.h>

#include <agentic/tool.h>

static seL4_MessageInfo_t set_message(struct agentic_tool_reply r)
{
    seL4_SetMR(0, r.status);
    seL4_SetMR(1, r.length);
    seL4_SetMR(2, r.label);
    seL4_SetMR(3, r.value);
    return seL4_MessageInfo_new(0, 0, 0, 4);
}

int main(int argc, char **argv)
{
    seL4_Word badge;
    seL4_CPtr endpoint, replies;
    seL4_MessageInfo_t info;

    if (argc < 2) {
        printf("%s: no endpoint given\n", agentic_this_tool.name);
        return 1;
    }
    endpoint = (seL4_CPtr)strtoul(argv[0], NULL, 10);
    replies = (seL4_CPtr)strtoul(argv[1], NULL, 10);
    info = seL4_Recv(endpoint, &badge);
    for (;;) {
        seL4_Word length = seL4_MessageInfo_get_length(info);
        seL4_Word op = seL4_MessageInfo_get_label(info);
        uint64_t arg = length > 0 ? seL4_GetMR(0) : 0;
        uint64_t number = length > 1 ? seL4_GetMR(1) : 0;
        uint64_t client;
        struct agentic_tool_reply answer;
        struct agentic_tool_reply r =
            agentic_tool_dispatch(&agentic_this_tool, badge, op, arg, number);

        /* Calls that were held until now. If the caller was suspended since, the
         * kernel has removed the reply capability and this has no effect. */
        while (agentic_tool_next_answer(&client, &answer)) {
            seL4_Send(replies + client, set_message(answer));
        }
        if (badge == AGENTIC_TOOL_MONITOR_BADGE && op == AGENTIC_TOOL_ABORT
            && r.status == AGENTIC_TOOL_OK
            && seL4_CNode_Delete(replies, arg, AGENTIC_TOOL_CLIENT_BITS) != seL4_NoError) {
            r.status = AGENTIC_TOOL_FAILED;
        }
        if (r.status == AGENTIC_TOOL_HELD) {
            /* A repeated call replaces the reply capability of the first one. If
             * saving fails the client waits until it is suspended or revoked. */
            if (seL4_CNode_Delete(replies, badge, AGENTIC_TOOL_CLIENT_BITS) != seL4_NoError
                || seL4_CNode_SaveCaller(replies, badge, AGENTIC_TOOL_CLIENT_BITS)
                       != seL4_NoError) {
                printf("%s: cannot hold a call\n", agentic_this_tool.name);
            }
            info = seL4_Recv(endpoint, &badge);
        } else {
            info = seL4_ReplyRecv(endpoint, set_message(r), &badge);
        }
    }
}
