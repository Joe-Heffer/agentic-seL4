/*
 * Messages that a tool server accepts, and the interface each tool implements.
 *
 * Agents reach a server through a capability with a badge, and the monitor
 * through one without. The kernel reports a missing badge as 0, and the monitor
 * never issues badge 0, so a client cannot pass itself off as the monitor.
 *
 * Status: draft. How a server reports labels to the monitor, and how that is
 * checked, is an open question in docs/spec/sandbox.md. For now the label
 * travels in the reply and nothing acts on it.
 */

#ifndef AGENTIC_TOOL_H
#define AGENTIC_TOOL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include <agentic/monitor.h>

#define AGENTIC_TOOL_MONITOR_BADGE 0u

typedef enum agentic_tool_op {
    AGENTIC_TOOL_REQUEST = 1, /* client: length of the message in its buffer */
    AGENTIC_TOOL_DRAIN = 2,   /* monitor: badge; drop its queued messages    */
    AGENTIC_TOOL_ABORT = 3,   /* monitor: badge; abandon its calls, no reply */
} agentic_tool_op_t;

typedef enum agentic_tool_status {
    AGENTIC_TOOL_OK = 0,
    AGENTIC_TOOL_REFUSED = 1,       /* the tool's own rules, or not allowed  */
    AGENTIC_TOOL_FAILED = 2,        /* tried and did not succeed             */
    AGENTIC_TOOL_UNIMPLEMENTED = 3,
} agentic_tool_status_t;

struct agentic_tool_reply {
    agentic_tool_status_t status;
    uint64_t length;                /* of the reply in the client's buffer   */
    agentic_label_t label;          /* of the data returned                  */
};

/* A NULL function is not implemented, and its requests fail. */
struct agentic_tool {
    const char *name;               /* as in project/plan.toml */
    void (*handle)(uint64_t badge, uint64_t length, struct agentic_tool_reply *reply);
    bool (*drain)(uint64_t badge);
    bool (*abort)(uint64_t badge);
};

/* Each server defines this one object. */
extern const struct agentic_tool agentic_this_tool;

struct agentic_tool_reply agentic_tool_dispatch(const struct agentic_tool *tool, uint64_t badge,
                                                uint64_t op, uint64_t arg);

#endif /* AGENTIC_TOOL_H */
