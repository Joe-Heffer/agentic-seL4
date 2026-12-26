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

static volatile uint8_t *tool_buffers;
static size_t tool_buffer_count;
static void *tool_sink;

void agentic_tool_set_buffers(void *base, size_t count)
{
    tool_buffers = base;
    tool_buffer_count = base != NULL ? count : 0;
}

/* The top bits of a badge select the buffer (tool.h). */
static volatile uint8_t *client_buffer(uint64_t badge)
{
    uint64_t index = badge >> AGENTIC_TOOL_BUF_SHIFT;

    return index < tool_buffer_count ? tool_buffers + index * AGENTIC_TOOL_BUF_SIZE : NULL;
}

bool agentic_tool_has_buffer(uint64_t badge)
{
    return client_buffer(badge) != NULL;
}

bool agentic_tool_take(uint64_t badge, uint8_t *to, size_t length)
{
    const volatile uint8_t *buffer = client_buffer(badge);

    if (buffer == NULL || length > AGENTIC_TOOL_BUF_SIZE) {
        return false;
    }
    for (size_t i = 0; i < length; i++) {
        to[i] = buffer[i];
    }
    return true;
}

bool agentic_tool_put(uint64_t badge, const uint8_t *from, size_t length, size_t area)
{
    volatile uint8_t *buffer = client_buffer(badge);

    if (buffer == NULL || length > area || area > AGENTIC_TOOL_BUF_SIZE) {
        return false;
    }
    for (size_t i = 0; i < area; i++) {
        buffer[i] = i < length ? from[i] : 0;
    }
    return true;
}

void agentic_tool_wipe(uint8_t *bytes, size_t length)
{
    volatile uint8_t *p = bytes;

    for (size_t i = 0; i < length; i++) {
        p[i] = 0;
    }
}

void agentic_tool_set_sink(void *sink)
{
    tool_sink = sink;
}

void *agentic_tool_sink(void)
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
