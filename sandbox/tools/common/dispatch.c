/* Decide what a message to a tool server may do. No seL4 calls, so that host
 * tests can cover it. Linked into every server. */

#include <agentic/tool.h>

/* The last request of each client. A client has one request at a time. */
struct session {
    uint64_t number;
    bool held;                       /* being carried out, not answered yet */
    bool due;                        /* `last` still has to be sent         */
    struct agentic_tool_reply last;  /* sent again if the request is        */
};
static struct session sessions[AGENTIC_TOOL_CLIENTS];

static struct agentic_tool_reply only_status(agentic_tool_status_t status)
{
    struct agentic_tool_reply r = {status, 0, 0, 0};
    return r;
}

static struct agentic_tool_reply request(const struct agentic_tool *tool, uint64_t badge,
                                         uint64_t arg, uint64_t number)
{
    struct session *s = &sessions[badge];

    if (tool->handle == NULL) {
        return only_status(AGENTIC_TOOL_UNIMPLEMENTED);
    }
    if (number != 0 && number == s->number) {
        /* The same request again. Do not carry it out twice. */
        return s->held ? only_status(AGENTIC_TOOL_HELD) : s->last;
    }
    if (number <= s->number || s->held) {
        return only_status(AGENTIC_TOOL_REFUSED);
    }
    s->number = number;
    s->last = only_status(AGENTIC_TOOL_FAILED);
    tool->handle(badge, arg, &s->last);
    s->held = s->last.status == AGENTIC_TOOL_HELD;
    return s->last;
}

static struct agentic_tool_reply clean_up(bool (*step)(uint64_t), uint64_t badge)
{
    if (step == NULL) {
        return only_status(AGENTIC_TOOL_UNIMPLEMENTED);
    }
    if (badge == AGENTIC_TOOL_MONITOR_BADGE || badge >= AGENTIC_TOOL_CLIENTS) {
        return only_status(AGENTIC_TOOL_REFUSED);
    }
    return only_status(step(badge) ? AGENTIC_TOOL_OK : AGENTIC_TOOL_FAILED);
}

struct agentic_tool_reply agentic_tool_dispatch(const struct agentic_tool *tool, uint64_t badge,
                                                uint64_t op, uint64_t arg, uint64_t number)
{
    struct agentic_tool_reply r = only_status(AGENTIC_TOOL_REFUSED);

    if (badge == AGENTIC_TOOL_MONITOR_BADGE) {
        if (op == AGENTIC_TOOL_DRAIN) {
            r = clean_up(tool->drain, arg);
        } else if (op == AGENTIC_TOOL_ABORT) {
            r = clean_up(tool->abort, arg);
            if (r.status == AGENTIC_TOOL_OK) {
                sessions[arg].due = false;
                if (sessions[arg].held) {
                    /* The number stays used, so the call cannot start again. */
                    sessions[arg].held = false;
                    sessions[arg].last = only_status(AGENTIC_TOOL_FAILED);
                }
            }
        }
    } else if (op == AGENTIC_TOOL_REQUEST && badge < AGENTIC_TOOL_CLIENTS) {
        r = request(tool, badge, arg, number);
    }
    return r;
}

void agentic_tool_answer(uint64_t badge, struct agentic_tool_reply reply)
{
    if (badge < AGENTIC_TOOL_CLIENTS && sessions[badge].held) {
        sessions[badge].held = false;
        sessions[badge].due = true;
        sessions[badge].last = reply;
    }
}

bool agentic_tool_next_answer(uint64_t *badge, struct agentic_tool_reply *reply)
{
    for (uint64_t b = 0; b < AGENTIC_TOOL_CLIENTS; b++) {
        if (sessions[b].due) {
            sessions[b].due = false;
            *badge = b;
            *reply = sessions[b].last;
            return true;
        }
    }
    return false;
}
