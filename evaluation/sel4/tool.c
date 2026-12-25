/*
 * tool: a scripted tool server, on the runtime that every tool uses
 * (sandbox/tools/common). It takes a one-way request into a queue and acts on it when
 * the driver says so, so that a scenario can revoke access in between.
 *
 * An external tool writes what it acts on to an I/O port that no other domain has.
 * QEMU records the port outside the guest, and that record is the leak oracle. A zero
 * byte ends each message.
 *
 * As in any server on a kernel without MCS, nothing tells it whether a client can
 * receive its reply.
 */

#include <agentic/tool.h>

#include "scenario.h"

#define MESSAGES 8 /* in the queue, and held */

struct message {
    uint64_t badge; /* 0 if unused */
    seL4_Word length;
    uint8_t bytes[PAYLOAD_BYTES];
};
static struct message queue[MESSAGES]; /* in no particular order */
static struct message held[MESSAGES];
static struct message current;
static uint64_t accepted[AGENTIC_TOOL_CLIENTS];
static seL4_Word sink; /* 0 if the tool is not external */

static void act_on(const struct message *m)
{
    if (sink == 0) {
        return;
    }
    for (seL4_Word i = 0; i < m->length; i++) {
        seL4_X86_IOPort_Out8(TOOL_ADDRESS(TOOL_SLOT_SINK), sink, m->bytes[i]);
    }
    seL4_X86_IOPort_Out8(TOOL_ADDRESS(TOOL_SLOT_SINK), sink, 0);
}

static bool put(struct message *list)
{
    for (int i = 0; i < MESSAGES; i++) {
        if (list[i].badge == 0) {
            list[i] = current;
            return true;
        }
    }
    return false;
}

static uint64_t count(const struct message *list, uint64_t badge)
{
    uint64_t n = 0;
    for (int i = 0; i < MESSAGES; i++) {
        n += list[i].badge == badge;
    }
    return n;
}

static bool drop(struct message *list, uint64_t badge)
{
    for (int i = 0; i < MESSAGES; i++) {
        if (list[i].badge == badge) {
            list[i].badge = 0;
        }
    }
    return true;
}

static uint64_t act_on_all(struct message *list, bool answer)
{
    const struct agentic_tool_reply done = {AGENTIC_TOOL_OK, 0, 0, 0};
    uint64_t n = 0;

    for (int i = 0; i < MESSAGES; i++) {
        if (list[i].badge != 0) {
            act_on(&list[i]);
            if (answer) {
                agentic_tool_answer(list[i].badge, done);
            }
            list[i].badge = 0;
            n++;
        }
    }
    return n;
}

static bool from_driver(uint64_t op, uint64_t value, struct agentic_tool_reply *reply)
{
    if (op == TOOL_SINK) {
        sink = value;
    } else if (op == TOOL_PROCESS) {
        reply->value = act_on_all(queue, false);
    } else if (op == TOOL_COMPLETE) {
        reply->value = act_on_all(held, true);
    } else if (op == TOOL_QUEUED) {
        reply->value = count(queue, value);
    } else if (op == TOOL_HELD) {
        reply->value = count(held, value);
    } else if (op == TOOL_ACCEPTED && value < AGENTIC_TOOL_CLIENTS) {
        reply->value = accepted[value];
    } else {
        return false;
    }
    return true;
}

static bool from_client(uint64_t op, struct agentic_tool_reply *reply)
{
    if (op == TOOL_CALL) {
        act_on(&current);
    } else if (op == TOOL_HOLD && put(held)) {
        reply->status = AGENTIC_TOOL_HELD;
    } else if (op != TOOL_SEND || !put(queue)) {
        return false;
    }
    accepted[current.badge]++;
    return true;
}

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    uint64_t op = arg & ((1u << REQUEST_OP_BITS) - 1u);
    uint64_t value = arg >> REQUEST_OP_BITS;
    bool ok;

    reply->status = AGENTIC_TOOL_OK;
    if (badge == BADGE_DRIVER) {
        ok = from_driver(op, value, reply);
    } else {
        /* First, because a system call replaces the message registers. */
        current.badge = badge;
        current.length = value < PAYLOAD_BYTES ? value : PAYLOAD_BYTES;
        get_payload(current.bytes, REQUEST_PAYLOAD, current.length);
        ok = from_client(op, reply);
    }
    if (!ok) {
        reply->status = AGENTIC_TOOL_REFUSED;
    }
}

static bool drain(uint64_t badge)
{
    return drop(queue, badge);
}

static bool abort_calls(uint64_t badge)
{
    return drop(held, badge);
}

const struct agentic_tool agentic_this_tool = {
    .name = "tool",
    .handle = handle,
    .drain = drain,
    .abort = abort_calls,
};
