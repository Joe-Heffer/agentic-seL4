/* Decide what a message to a tool server may do. No seL4 calls, so that host
 * tests can cover it. Linked into every server. */

#include <agentic/tool.h>

static struct agentic_tool_reply clean_up(bool (*step)(uint64_t), uint64_t caller, uint64_t badge)
{
    struct agentic_tool_reply r = {AGENTIC_TOOL_UNIMPLEMENTED, 0, 0};

    if (caller != AGENTIC_TOOL_MONITOR_BADGE) {
        r.status = AGENTIC_TOOL_REFUSED;
    } else if (step != NULL) {
        r.status = step(badge) ? AGENTIC_TOOL_OK : AGENTIC_TOOL_FAILED;
    }
    return r;
}

struct agentic_tool_reply agentic_tool_dispatch(const struct agentic_tool *tool, uint64_t badge,
                                                uint64_t op, uint64_t arg)
{
    struct agentic_tool_reply r = {AGENTIC_TOOL_REFUSED, 0, 0};

    if (op == AGENTIC_TOOL_DRAIN) {
        return clean_up(tool->drain, badge, arg);
    }
    if (op == AGENTIC_TOOL_ABORT) {
        return clean_up(tool->abort, badge, arg);
    }
    if (op == AGENTIC_TOOL_REQUEST && badge != AGENTIC_TOOL_MONITOR_BADGE) {
        r.status = AGENTIC_TOOL_UNIMPLEMENTED;
        if (tool->handle != NULL) {
            tool->handle(badge, arg, &r);
        }
    }
    return r;
}
