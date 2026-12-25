/*
 * sanitiser: The only route from a tainted domain to an external service.
 *
 * SKELETON (#67). Minimal fail-closed implementation: allow-lists one-word safe
 * summary codes (0 to AGENTIC_SANITISER_MAX_SAFE) and refuses everything else.
 * Trusted for confidentiality, and counted in metric P3.
 *
 * Does not forward to a network domain yet, and must not until the number of codes
 * is limited too (#68). Each code carries 8 bits, so a tainted agent could send a
 * secret one byte at a time.
 */

#include <agentic/sanitiser.h>
#include <agentic/tool.h>

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    (void)badge;
    uint64_t op = arg & ((1u << AGENTIC_SANITISER_OP_BITS) - 1u);
    uint64_t value = arg >> AGENTIC_SANITISER_OP_BITS;

    if (op == AGENTIC_SANITISER_SEND && value <= AGENTIC_SANITISER_MAX_SAFE) {
        reply->status = AGENTIC_TOOL_OK;
        reply->value = value;
    } else {
        reply->status = AGENTIC_TOOL_REFUSED;
        reply->value = 0;
    }
}

/* This server takes one message at a time and answers immediately, so it has no
 * internal queue or held calls to drop. */
static bool nothing_to_drop(uint64_t badge)
{
    (void)badge;
    return true;
}

const struct agentic_tool agentic_this_tool = {
    .name = "sanitiser",
    .handle = handle,
    .drain = nothing_to_drop,
    .abort = nothing_to_drop,
};
