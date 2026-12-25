/*
 * Messages that a tool server accepts, and the interface each tool implements.
 *
 * Agents reach a server through a capability with a badge, and the monitor
 * through one without. The kernel reports a missing badge as 0, and the monitor
 * never issues badge 0, so a client cannot pass itself off as the monitor.
 *
 * The kernel can deliver a call twice: a client that is suspended while it waits
 * for a reply makes the call again when it resumes (docs/spec/sandbox.md, "Calls
 * that are repeated"). Each request therefore has a number, which a client starts
 * at 1 and raises for each new request. A server carries out each number once.
 * This protects against accidents. A client that lies about its numbers can only
 * repeat its own requests, which it could do anyway.
 *
 * Status: draft. How a server reports labels to the monitor, and how that is
 * checked, is an open question in docs/spec/sandbox.md. For now the label
 * travels in the reply and nothing acts on it, so boot.c creates only tools whose
 * data has no label.
 */

#ifndef AGENTIC_TOOL_H
#define AGENTIC_TOOL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include <agentic/monitor.h>

#define AGENTIC_TOOL_MONITOR_BADGE 0u
#define AGENTIC_TOOL_CLIENT_BITS 8 /* badges are below 2^8, as in core.h */
#define AGENTIC_TOOL_CLIENTS (1u << AGENTIC_TOOL_CLIENT_BITS)

typedef enum agentic_tool_op {
    AGENTIC_TOOL_REQUEST = 1, /* client: what the tool defines, request number */
    AGENTIC_TOOL_DRAIN = 2,   /* monitor: badge; drop its queued messages    */
    AGENTIC_TOOL_ABORT = 3,   /* monitor: badge; abandon its calls, no reply */
} agentic_tool_op_t;

typedef enum agentic_tool_status {
    AGENTIC_TOOL_OK = 0,
    AGENTIC_TOOL_REFUSED = 1,       /* the tool's own rules, or not allowed  */
    AGENTIC_TOOL_FAILED = 2,        /* tried and did not succeed             */
    AGENTIC_TOOL_UNIMPLEMENTED = 3,
    AGENTIC_TOOL_HELD = 4,          /* inside a server only: answered later  */
} agentic_tool_status_t;

struct agentic_tool_reply {
    agentic_tool_status_t status;
    uint64_t length;                /* of the reply in the client's buffer   */
    agentic_label_t label;          /* of the data returned                  */
    uint64_t value;                 /* a result that fits in one register    */
};

/* A NULL function is not implemented, and its requests fail. `handle` can set the
 * status to AGENTIC_TOOL_HELD and answer later with agentic_tool_answer. After
 * `abort` returns true it must not answer that client's held call. */
struct agentic_tool {
    const char *name;               /* as in project/plan.toml */
    void (*handle)(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply);
    bool (*drain)(uint64_t badge);
    bool (*abort)(uint64_t badge);
};

/* Each server defines this one object. */
extern const struct agentic_tool agentic_this_tool;

struct agentic_tool_reply agentic_tool_dispatch(const struct agentic_tool *tool, uint64_t badge,
                                                uint64_t op, uint64_t arg, uint64_t number);

/* For a tool: answer the call it holds for this client. Ignored if there is none. */
void agentic_tool_answer(uint64_t badge, struct agentic_tool_reply reply);

/* For the runtime: take the next answer to send, if there is one. */
bool agentic_tool_next_answer(uint64_t *badge, struct agentic_tool_reply *reply);

#endif /* AGENTIC_TOOL_H */
