/*
 * Entry point shared by every tool server: one message at a time.
 *
 * On a kernel without MCS, a server that answers a call later has to save the
 * reply capability in a CNode. It gets a CNode of its own for that, separate from
 * its CSpace's root, with one slot for each client. The kernel does not copy reply
 * capabilities, and no other capability can get in: nobody has the grant right to
 * send one, and the server cannot name its endpoint as a source to copy from.
 *
 * Arguments: the endpoint, the first address of the reply CNode, and the address
 * of the mailbox. Slot 0 of that CNode, which no client uses, holds the capability
 * to the CNode itself. Three more are optional: the address and number of the
 * buffers shared with clients, and the address of the page for outbound data. Two more
 * are for a link to the network domain: the address of its pages, and the capability
 * that wakes the domain. Each is 0 if there is none.
 */

#include <stdio.h>
#include <stdlib.h>

#include <sel4/sel4.h>

#include <agentic/link.h>
#include <agentic/tool.h>

static seL4_CPtr network;

static void wake_network(void)
{
    seL4_Signal(network);
}

static seL4_MessageInfo_t set_message(struct agentic_tool_reply r)
{
    seL4_SetMR(0, r.status);
    seL4_SetMR(1, r.length);
    seL4_SetMR(2, r.label);
    seL4_SetMR(3, r.value);
    return seL4_MessageInfo_new(0, 0, 0, 4);
}

/* Do what the monitor asks, and say so in the mailbox. If the monitor gave up on
 * an earlier message and wrote a new one while this read it, read it again. */
static void answer_monitor(struct agentic_tool_mailbox *box, seL4_CPtr replies)
{
    uint64_t number, steps, badge;
    bool ok;

    do {
        number = box->number;
        steps = box->steps;
        badge = box->badge;
    } while (number != box->number);
    ok = agentic_tool_clean_up(&agentic_this_tool, steps, badge);
    if (ok && (steps & AGENTIC_TOOL_ABORT) != 0) {
        ok = seL4_CNode_Delete(replies, badge, AGENTIC_TOOL_CLIENT_BITS) == seL4_NoError;
    }
    box->ok = ok;
    box->answered = number;
}

/* Send the calls that were held until now. If a caller was suspended since, the kernel
 * has removed the reply capability and this has no effect. */
static void send_answers(seL4_CPtr replies)
{
    uint64_t client;
    struct agentic_tool_reply answer;

    while (agentic_tool_next_answer(&client, &answer)) {
        seL4_Send(replies + client, set_message(answer));
    }
}

/* The boot arguments, in the order that the comment above gives. */
enum {
    ARG_ENDPOINT,
    ARG_REPLIES,
    ARG_MAILBOX,
    ARG_REQUIRED,
    ARG_BUFFERS = ARG_REQUIRED,
    ARG_BUFFER_COUNT,
    ARG_SINK,
    ARG_LINK,
    ARG_NETWORK
};

/* An argument that the loader did not give is 0. */
static seL4_Word argument(int argc, char **argv, int index)
{
    return index < argc ? strtoul(argv[index], NULL, 10) : 0;
}

/* Connect the pages of a link to the network domain, if the tool has one. */
static void set_link(uintptr_t pages, seL4_CPtr wake)
{
    if (pages == 0 || wake == 0) {
        return;
    }
    network = wake;
    agentic_tool_set_link((struct agentic_tool_link){
        (struct agentic_link_page *)pages,
        (const struct agentic_link_page *)(pages + sizeof(struct agentic_link_page)),
        wake_network});
}

/* Keep the caller's reply capability, to answer later. A repeated call replaces the
 * one of the first. If saving fails the client waits until it is suspended or
 * revoked. */
static void hold_caller(seL4_CPtr replies, seL4_Word badge)
{
    if (seL4_CNode_Delete(replies, badge, AGENTIC_TOOL_CLIENT_BITS) != seL4_NoError
        || seL4_CNode_SaveCaller(replies, badge, AGENTIC_TOOL_CLIENT_BITS) != seL4_NoError) {
        printf("%s: cannot hold a call\n", agentic_this_tool.name);
    }
}

/* Carry out a client's request, and send the answers to earlier calls that are due. */
static struct agentic_tool_reply serve_client(seL4_MessageInfo_t info, seL4_Word badge,
                                              seL4_CPtr replies)
{
    seL4_Word length = seL4_MessageInfo_get_length(info);
    seL4_Word op = seL4_MessageInfo_get_label(info);
    uint64_t arg = length > 0 ? seL4_GetMR(0) : 0;
    uint64_t number = length > 1 ? seL4_GetMR(1) : 0;
    struct agentic_tool_reply reply =
        agentic_tool_dispatch(&agentic_this_tool, badge, op, arg, number);

    send_answers(replies);
    return reply;
}

int main(int argc, char **argv)
{
    if (argc < ARG_REQUIRED) {
        printf("%s: arguments missing\n", agentic_this_tool.name);
        return 1;
    }
    seL4_CPtr endpoint = argument(argc, argv, ARG_ENDPOINT);
    seL4_CPtr replies = argument(argc, argv, ARG_REPLIES);
    struct agentic_tool_mailbox *box =
        (struct agentic_tool_mailbox *)argument(argc, argv, ARG_MAILBOX);
    agentic_tool_set_buffers((void *)argument(argc, argv, ARG_BUFFERS),
                             argument(argc, argv, ARG_BUFFER_COUNT));
    agentic_tool_set_sink((void *)argument(argc, argv, ARG_SINK));

    set_link(argument(argc, argv, ARG_LINK), argument(argc, argv, ARG_NETWORK));

    seL4_Word badge;
    seL4_MessageInfo_t info = seL4_Recv(endpoint, &badge);
    for (;;) {
        /* A notification. The kernel delivers it before any request that is queued, and
         * nobody waits for a reply to it. The monitor comes first, so that a call it
         * aborts is not answered. */
        if (badge >= AGENTIC_TOOL_CLIENTS) {
            if ((badge & AGENTIC_TOOL_MONITOR_BADGE) != 0) {
                answer_monitor(box, replies);
            }
            if ((badge & AGENTIC_TOOL_LINK_BADGE) != 0 && agentic_this_tool.wake != NULL) {
                agentic_this_tool.wake();
                send_answers(replies);
            }
            info = seL4_Recv(endpoint, &badge);
            continue;
        }
        struct agentic_tool_reply reply = serve_client(info, badge, replies);
        if (reply.status == AGENTIC_TOOL_HELD) {
            hold_caller(replies, badge);
            info = seL4_Recv(endpoint, &badge);
        } else {
            info = seL4_ReplyRecv(endpoint, set_message(reply), &badge);
        }
    }
}
