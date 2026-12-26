/* Decide what a message to a tool server may do. No seL4 calls, so that host
 * tests can cover it. Linked into every server. */

#include <agentic/tool.h>

/* The last request of each client, which has one request at a time. It has
 * the role of the client table in Viewstamped Replication (docs/related-work.md). */
struct session {
    uint64_t number;
    enum {
        ANSWERED = 0, /* or no request yet                */
        HELD,         /* being carried out, not answered  */
        DUE,          /* `last` still has to be sent      */
    } state;
    struct agentic_tool_reply last; /* sent again if the request is */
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
        return s->state == HELD ? only_status(AGENTIC_TOOL_HELD) : s->last;
    }
    if (number <= s->number || s->state == HELD) {
        return only_status(AGENTIC_TOOL_REFUSED);
    }
    s->number = number;
    s->last = only_status(AGENTIC_TOOL_FAILED);
    tool->handle(badge, arg, &s->last);
    s->state = s->last.status == AGENTIC_TOOL_HELD ? HELD : ANSWERED;
    return s->last;
}

static bool is_client(uint64_t badge)
{
    return badge != 0 && badge < AGENTIC_TOOL_CLIENTS;
}

struct agentic_tool_reply agentic_tool_dispatch(const struct agentic_tool *tool, uint64_t badge,
                                                uint64_t op, uint64_t arg, uint64_t number)
{
    if (op != AGENTIC_TOOL_REQUEST || !is_client(badge)) {
        return only_status(AGENTIC_TOOL_REFUSED);
    }
    return request(tool, badge, arg, number);
}

bool agentic_tool_clean_up(const struct agentic_tool *tool, uint64_t steps, uint64_t badge)
{
    bool ok = true;

    if (!is_client(badge) || steps == 0
        || (steps & ~(uint64_t)(AGENTIC_TOOL_DRAIN | AGENTIC_TOOL_ABORT)) != 0) {
        return false;
    }
    if ((steps & AGENTIC_TOOL_DRAIN) != 0) {
        ok = tool->drain != NULL && tool->drain(badge);
    }
    if ((steps & AGENTIC_TOOL_ABORT) != 0) {
        if (tool->abort == NULL || !tool->abort(badge)) {
            ok = false;
        } else {
            if (sessions[badge].state == HELD) {
                /* The number stays used, so the call cannot start again. */
                sessions[badge].last = only_status(AGENTIC_TOOL_FAILED);
            }
            sessions[badge].state = ANSWERED; /* an answer that is due is not sent */
        }
    }
    return ok;
}

bool agentic_tool_holds(uint64_t badge)
{
    return badge < AGENTIC_TOOL_CLIENTS && sessions[badge].state == HELD;
}

void agentic_tool_answer(uint64_t badge, struct agentic_tool_reply reply)
{
    if (agentic_tool_holds(badge)) {
        sessions[badge].state = DUE;
        sessions[badge].last = reply;
    }
}

bool agentic_tool_next_answer(uint64_t *badge, struct agentic_tool_reply *reply)
{
    for (uint64_t b = 0; b < AGENTIC_TOOL_CLIENTS; b++) {
        if (sessions[b].state == DUE) {
            sessions[b].state = ANSWERED;
            *badge = b;
            *reply = sessions[b].last;
            return true;
        }
    }
    return false;
}

static uint8_t *tool_buffers;
static size_t tool_buffer_count;
static uint8_t *tool_sink;

void agentic_tool_set_buffers(void *base, size_t count)
{
    tool_buffers = (uint8_t *)base;
    tool_buffer_count = base != NULL ? count : 0;
}

uint8_t *agentic_tool_buffer(uint64_t index)
{
    if (tool_buffers == NULL || index >= tool_buffer_count) {
        return NULL;
    }
    return tool_buffers + index * AGENTIC_TOOL_BUF_SIZE;
}

void agentic_tool_set_sink(void *sink)
{
    tool_sink = (uint8_t *)sink;
}

uint8_t *agentic_tool_sink(void)
{
    return tool_sink;
}

static struct agentic_tool_link tool_link;

void agentic_tool_set_link(struct agentic_tool_link link)
{
    tool_link = link;
}

struct agentic_tool_link agentic_tool_link(void)
{
    return tool_link;
}
