/*
 * The part that the networked tools share: pass a request over the link and hold the
 * call until the answer comes. The server itself never waits for the network, so it
 * can always do what the monitor asks.
 *
 * One request is outstanding at a time, for all clients together. A second client is
 * told that the server is busy, so clients that must not learn about each other need
 * separate servers.
 */

#include <agentic/link.h>
#include <agentic/tool.h>

static uint32_t number;  /* of the last request, never reused */
static uint64_t waiting; /* the client whose call is held, or 0 */
static uint8_t staging[AGENTIC_LINK_DATA]; /* private, between a client and the link */

void agentic_remote_start(uint64_t badge, uint64_t length, agentic_remote_accept_t accept,
                          struct agentic_tool_reply *reply)
{
    struct agentic_tool_link link = agentic_tool_link();

    if (link.request == NULL || waiting != 0) {
        reply->status = AGENTIC_TOOL_FAILED;
        return;
    }
    reply->status = AGENTIC_TOOL_REFUSED;
    if (length == 0 || length > AGENTIC_LINK_DATA || !agentic_tool_take(badge, staging, length)) {
        return;
    }
    if (accept != NULL && !accept(staging, length)) {
        return;
    }
    link.request->number = 0;
    for (uint64_t i = 0; i < length; i++) {
        link.request->data[i] = staging[i];
    }
    link.request->length = (uint32_t)length;
    if (++number == 0) {
        number = 1;
    }
    link.request->number = number;
    waiting = badge;
    link.notify();
    reply->status = AGENTIC_TOOL_HELD;
}

/* The network domain is not trusted to give a length that fits. */
void agentic_remote_wake(void)
{
    struct agentic_tool_link link = agentic_tool_link();
    struct agentic_tool_reply reply = {AGENTIC_TOOL_FAILED, 0, 0, 0};
    uint64_t badge = waiting;
    uint32_t length;

    if (waiting == 0 || link.answer == NULL || link.answer->number != number) {
        return; /* nothing yet, or the answer to a call that was aborted */
    }
    length = link.answer->length;
    for (uint32_t i = 0; i < length && i < AGENTIC_LINK_DATA; i++) {
        staging[i] = link.answer->data[i];
    }
    if (link.answer->status == AGENTIC_TOOL_OK && length <= AGENTIC_LINK_DATA
        && agentic_tool_put(badge, staging, length, length)) {
        reply.status = AGENTIC_TOOL_OK;
        reply.length = length;
    }
    waiting = 0;
    agentic_tool_answer(badge, reply);
}

/* A request is started as soon as it is received. */
bool agentic_remote_drain(uint64_t badge)
{
    (void)badge;
    return true;
}

bool agentic_remote_abort(uint64_t badge)
{
    if (waiting == badge) {
        agentic_tool_link().request->number = 0;
        waiting = 0;
    }
    return true;
}
