/*
 * file-store: Workspace files.
 *
 * SKELETON (#67). Two read-only files of one word each, and a log that can only
 * grow, all in memory. Files are to be shared through a separate buffer for each
 * client, chosen by badge. The log is shared by every client, so they can signal
 * to each other through it. Untrusted.
 */

#include <agentic/file_store.h>
#include <agentic/tool.h>

static const uint64_t files[] = {0xf11e0, 0xf11e1};
static uint64_t entries;

/* Every held call waits for the next entry. */
static void append(void)
{
    struct agentic_tool_reply r = {AGENTIC_TOOL_OK, 0, 0, ++entries};

    for (uint64_t badge = 0; badge < AGENTIC_TOOL_CLIENTS; badge++) {
        agentic_tool_answer(badge, r); /* ignored unless a call is held */
    }
}

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    (void)badge;
    uint64_t op = arg & ((1u << AGENTIC_FILE_OP_BITS) - 1u);
    uint64_t file = arg >> AGENTIC_FILE_OP_BITS;

    reply->status = AGENTIC_TOOL_OK;
    if (op == AGENTIC_FILE_READ && file < sizeof files / sizeof files[0]) {
        reply->value = files[file];
    } else if (op == AGENTIC_FILE_APPEND) {
        append();
        reply->value = entries;
    } else if (op == AGENTIC_FILE_APPEND_WAIT) {
        append();
        reply->status = AGENTIC_TOOL_HELD;
    } else if (op == AGENTIC_FILE_WAITING) {
        for (uint64_t b = 0; b < AGENTIC_TOOL_CLIENTS; b++) {
            reply->value += agentic_tool_holds(b);
        }
    } else {
        reply->status = AGENTIC_TOOL_REFUSED;
    }
}

/* This server takes one message at a time and answers it or holds it, so it never
 * has one that is received and not started. The shared code keeps the held calls. */
static bool nothing_to_drop(uint64_t badge)
{
    (void)badge;
    return true;
}

const struct agentic_tool agentic_this_tool = {
    .name = "file-store",
    .handle = handle,
    .drain = nothing_to_drop,
    .abort = nothing_to_drop,
};
