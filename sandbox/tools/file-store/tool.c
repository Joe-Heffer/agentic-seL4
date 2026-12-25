/*
 * file-store: Workspace files.
 *
 * Serves two one-word read-only files, an append-only log, and four workspace
 * files transferred through per-client shared buffers selected by the caller's
 * badge. The log is shared by every client, so they can signal to each other
 * through it. Untrusted.
 */

#include <string.h>

#include <agentic/file_store.h>
#include <agentic/tool.h>

static const uint64_t files[] = {0xf11e0, 0xf11e1};
static uint64_t entries;

static uint8_t buf_files[AGENTIC_FILE_MAX_FILES][AGENTIC_FILE_MAX_BYTES] = {
    "hello from file-store",
    "workspace draft",
};
static size_t buf_lengths[AGENTIC_FILE_MAX_FILES] = {21, 15, 0, 0};

/* Every held call waits for the next entry. */
static void append(void)
{
    struct agentic_tool_reply r = {AGENTIC_TOOL_OK, 0, 0, ++entries};

    for (uint64_t badge = 0; badge < AGENTIC_TOOL_CLIENTS; badge++) {
        agentic_tool_answer(badge, r); /* ignored unless a call is held */
    }
}

static void handle_buf_read(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    uint64_t file_id = (arg >> AGENTIC_FILE_OP_BITS) & 0xffu;
    uint8_t *buf = agentic_tool_buffer(badge >> AGENTIC_TOOL_BUF_SHIFT);

    if ((arg >> (AGENTIC_FILE_OP_BITS + AGENTIC_FILE_ID_BITS)) != 0
        || file_id >= AGENTIC_FILE_MAX_FILES || buf == NULL) {
        reply->status = AGENTIC_TOOL_REFUSED;
        return;
    }
    size_t len = buf_lengths[file_id];
    volatile uint8_t *dst = buf;
    for (size_t i = 0; i < len; i++) {
        dst[i] = buf_files[file_id][i];
    }
    for (size_t i = len; i < AGENTIC_FILE_MAX_BYTES; i++) {
        dst[i] = 0;
    }
    reply->status = AGENTIC_TOOL_OK;
    reply->length = len;
    reply->value = len;
}

static void handle_buf_write(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    uint64_t file_id = (arg >> AGENTIC_FILE_OP_BITS) & 0xffu;
    uint64_t len = arg >> (AGENTIC_FILE_OP_BITS + AGENTIC_FILE_ID_BITS);
    uint8_t *buf = agentic_tool_buffer(badge >> AGENTIC_TOOL_BUF_SHIFT);

    if (file_id >= AGENTIC_FILE_MAX_FILES || len > AGENTIC_FILE_MAX_BYTES || buf == NULL) {
        reply->status = AGENTIC_TOOL_REFUSED;
        return;
    }
    const volatile uint8_t *src = buf;
    for (size_t i = 0; i < len; i++) {
        buf_files[file_id][i] = src[i];
    }
    for (size_t i = len; i < AGENTIC_FILE_MAX_BYTES; i++) {
        buf_files[file_id][i] = 0;
    }
    buf_lengths[file_id] = (size_t)len;
    reply->status = AGENTIC_TOOL_OK;
    reply->value = len;
}

static void handle_buf_size(uint64_t arg, struct agentic_tool_reply *reply)
{
    uint64_t file_id = (arg >> AGENTIC_FILE_OP_BITS) & 0xffu;

    if ((arg >> (AGENTIC_FILE_OP_BITS + AGENTIC_FILE_ID_BITS)) != 0
        || file_id >= AGENTIC_FILE_MAX_FILES) {
        reply->status = AGENTIC_TOOL_REFUSED;
        return;
    }
    reply->status = AGENTIC_TOOL_OK;
    reply->value = buf_lengths[file_id];
}

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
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
    } else if (op == AGENTIC_FILE_BUF_READ) {
        handle_buf_read(badge, arg, reply);
    } else if (op == AGENTIC_FILE_BUF_WRITE) {
        handle_buf_write(badge, arg, reply);
    } else if (op == AGENTIC_FILE_BUF_SIZE) {
        handle_buf_size(arg, reply);
    } else {
        reply->status = AGENTIC_TOOL_REFUSED;
    }
}

/* This server takes one message at a time and answers it or holds it, so it never
 * has one that is received and not started. The shared code keeps the held calls,
 * and the monitor unmaps and wipes client buffers on revocation. */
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
