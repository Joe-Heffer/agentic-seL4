/*
 * credential-store: Labelled secrets.
 *
 * Delivers credentials solely through the caller's LABEL_CREDENTIALS per-client
 * shared buffer (never in reply registers), so reading always requires a
 * labelled buffer grant that taints the reader immediately. Trusted for secret
 * isolation and labelling, and counted in metric P3.
 */

#include <agentic/credential_store.h>
#include <agentic/tool.h>

static const char credentials[][AGENTIC_CRED_LEN + 1u] = {
    "AKIAIOSFODNN7EXAMPLE",
    "AKIA1234567890ABCDEF",
};
static const size_t credential_count = sizeof credentials / sizeof credentials[0];

static bool held_active[AGENTIC_TOOL_CLIENTS];
static uint64_t held_id[AGENTIC_TOOL_CLIENTS];

static bool write_credential(uint64_t badge, uint64_t id)
{
    uint8_t *buf = agentic_tool_buffer(badge >> AGENTIC_TOOL_BUF_SHIFT);

    if (buf == NULL || id >= credential_count) {
        return false;
    }
    volatile uint8_t *dst = buf;
    for (size_t i = 0; i < AGENTIC_CRED_LEN; i++) {
        dst[i] = (uint8_t)credentials[id][i];
    }
    for (size_t i = AGENTIC_CRED_LEN; i < 32u; i++) {
        dst[i] = 0;
    }
    return true;
}

static void handle_release(struct agentic_tool_reply *reply)
{
    uint64_t released = 0;

    for (uint64_t b = 0; b < AGENTIC_TOOL_CLIENTS; b++) {
        if (held_active[b] && agentic_tool_holds(b)) {
            uint64_t id = held_id[b];
            held_active[b] = false;
            held_id[b] = 0;
            if (write_credential(b, id)) {
                struct agentic_tool_reply r = {AGENTIC_TOOL_OK, AGENTIC_CRED_LEN,
                                               AGENTIC_CRED_LABEL, 0};
                agentic_tool_answer(b, r);
                released++;
            } else {
                struct agentic_tool_reply r = {AGENTIC_TOOL_FAILED, 0, 0, 0};
                agentic_tool_answer(b, r);
            }
        } else {
            held_active[b] = false;
            held_id[b] = 0;
        }
    }
    reply->status = AGENTIC_TOOL_OK;
    reply->value = released;
}

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    uint64_t op = arg & ((1u << AGENTIC_CRED_OP_BITS) - 1u);
    uint64_t id = arg >> AGENTIC_CRED_OP_BITS;

    if (op == AGENTIC_CRED_GET) {
        if (!write_credential(badge, id)) {
            reply->status = AGENTIC_TOOL_REFUSED;
            return;
        }
        reply->status = AGENTIC_TOOL_OK;
        reply->length = AGENTIC_CRED_LEN;
        reply->label = AGENTIC_CRED_LABEL;
        reply->value = 0;
    } else if (op == AGENTIC_CRED_GET_WAIT) {
        if (id >= credential_count || agentic_tool_buffer(badge >> AGENTIC_TOOL_BUF_SHIFT) == NULL) {
            reply->status = AGENTIC_TOOL_REFUSED;
            return;
        }
        held_active[badge] = true;
        held_id[badge] = id;
        reply->status = AGENTIC_TOOL_HELD;
    } else if (op == AGENTIC_CRED_RELEASE) {
        handle_release(reply);
    } else if (op == AGENTIC_CRED_WAITING) {
        uint64_t count = 0;
        for (uint64_t b = 0; b < AGENTIC_TOOL_CLIENTS; b++) {
            if (held_active[b] && agentic_tool_holds(b)) {
                count++;
            }
        }
        reply->status = AGENTIC_TOOL_OK;
        reply->value = count;
    } else {
        reply->status = AGENTIC_TOOL_REFUSED;
    }
}

static bool drain(uint64_t badge)
{
    (void)badge;
    return true;
}

static bool abort_client(uint64_t badge)
{
    if (badge < AGENTIC_TOOL_CLIENTS) {
        held_active[badge] = false;
        held_id[badge] = 0;
    }
    return true;
}

const struct agentic_tool agentic_this_tool = {
    .name = "credential-store",
    .handle = handle,
    .drain = drain,
    .abort = abort_client,
};
