/*
 * credential-store: Labelled secrets.
 *
 * Delivers credentials solely through the caller's LABEL_CREDENTIALS per-client
 * shared buffer (never in reply registers), so reading always requires a
 * labelled buffer grant that taints the reader immediately. Trusted for secret
 * isolation and labelling, and counted in metric P3.
 *
 * Tainted and untainted clients can both call this server, so nothing in a reply may
 * depend on what another client did. The number of held calls does, so it goes through
 * the labelled buffer too, and no client can end another's held call.
 */

#include <agentic/credential_store.h>
#include <agentic/tool.h>

static const char credentials[][AGENTIC_CRED_LEN + 1u] = {
    "AKIAIOSFODNN7EXAMPLE",
    "AKIA1234567890ABCDEF",
};
static const size_t credential_count = sizeof credentials / sizeof credentials[0];

static bool held_active[AGENTIC_TOOL_CLIENTS];
/* Put labelled data in the caller's buffer, and say so in the reply. */
static void deliver(uint64_t badge, const uint8_t *data, size_t len,
                    struct agentic_tool_reply *reply)
{
    volatile uint8_t *dst = agentic_tool_buffer(badge >> AGENTIC_TOOL_BUF_SHIFT);

    if (dst == NULL) {
        reply->status = AGENTIC_TOOL_REFUSED;
        return;
    }
    for (size_t i = 0; i < 32u; i++) {
        dst[i] = i < len ? data[i] : 0;
    }
    *reply = (struct agentic_tool_reply){AGENTIC_TOOL_OK, len, AGENTIC_CRED_LABEL, 0};
}

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    uint64_t op = arg & ((1u << AGENTIC_CRED_OP_BITS) - 1u);
    uint64_t id = arg >> AGENTIC_CRED_OP_BITS;

    reply->status = AGENTIC_TOOL_REFUSED;
    if (op == AGENTIC_CRED_GET && id < credential_count) {
        deliver(badge, (const uint8_t *)credentials[id], AGENTIC_CRED_LEN, reply);
    } else if (op == AGENTIC_CRED_HOLD && id < credential_count) {
        held_active[badge] = true;
        reply->status = AGENTIC_TOOL_HELD;
    } else if (op == AGENTIC_CRED_WAITING) {
        uint8_t count = 0; /* a held call blocks its client, so far fewer than 256 */
        for (uint64_t b = 0; b < AGENTIC_TOOL_CLIENTS; b++) {
            count += held_active[b];
        }
        deliver(badge, &count, sizeof count, reply);
    }
}

static bool drain(uint64_t badge)
{
    (void)badge;
    return true;
}

static bool abort_client(uint64_t badge)
{
    held_active[badge] = false;
    return true;
}

const struct agentic_tool agentic_this_tool = {
    .name = "credential-store",
    .handle = handle,
    .drain = drain,
    .abort = abort_client,
};
