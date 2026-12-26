/*
 * file-store: Workspace files.
 *
 * Serves two one-word read-only files, an append-only log, and four workspace
 * files transferred through per-client shared buffers selected by the caller's
 * badge. The log is shared by every client, so they can signal to each other
 * through it. Untrusted.
 */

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

/* The file that a request names. */
static uint64_t file_id(uint64_t arg)
{
    return (arg >> AGENTIC_FILE_OP_BITS) & ((1u << AGENTIC_FILE_ID_BITS) - 1u);
}

/* The rest of the request, which only a write uses. */
static uint64_t length_argument(uint64_t arg)
{
    return arg >> (AGENTIC_FILE_OP_BITS + AGENTIC_FILE_ID_BITS);
}

static void handle_buf_read(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    uint64_t id = file_id(arg);

    if (length_argument(arg) == 0 && id < AGENTIC_FILE_MAX_FILES
        && agentic_tool_put(badge, buf_files[id], buf_lengths[id], AGENTIC_FILE_MAX_BYTES)) {
        reply->status = AGENTIC_TOOL_OK;
        reply->length = buf_lengths[id];
        reply->value = buf_lengths[id];
    }
}

static void handle_buf_write(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    uint64_t id = file_id(arg);
    uint64_t length = length_argument(arg);

    if (id < AGENTIC_FILE_MAX_FILES && length <= AGENTIC_FILE_MAX_BYTES
        && agentic_tool_take(badge, buf_files[id], length)) {
        agentic_tool_wipe(buf_files[id] + length, AGENTIC_FILE_MAX_BYTES - length);
        buf_lengths[id] = length;
        reply->status = AGENTIC_TOOL_OK;
        reply->value = length;
    }
}

static void handle_buf_size(uint64_t arg, struct agentic_tool_reply *reply)
{
    uint64_t id = file_id(arg);

    if (length_argument(arg) == 0 && id < AGENTIC_FILE_MAX_FILES) {
        reply->status = AGENTIC_TOOL_OK;
        reply->value = buf_lengths[id];
    }
}

/* The status stays `refused` unless a request is carried out. */
static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    uint64_t op = arg & ((1u << AGENTIC_FILE_OP_BITS) - 1u);
    uint64_t file = arg >> AGENTIC_FILE_OP_BITS;

    reply->status = AGENTIC_TOOL_REFUSED;
    if (op == AGENTIC_FILE_READ && file < sizeof files / sizeof files[0]) {
        reply->status = AGENTIC_TOOL_OK;
        reply->value = files[file];
    } else if (op == AGENTIC_FILE_APPEND) {
        append();
        reply->status = AGENTIC_TOOL_OK;
        reply->value = entries;
    } else if (op == AGENTIC_FILE_APPEND_WAIT) {
        append();
        reply->status = AGENTIC_TOOL_HELD;
    } else if (op == AGENTIC_FILE_WAITING) {
        reply->status = AGENTIC_TOOL_OK;
        for (uint64_t b = 0; b < AGENTIC_TOOL_CLIENTS; b++) {
            reply->value += agentic_tool_holds(b);
        }
    } else if (op == AGENTIC_FILE_BUF_READ) {
        handle_buf_read(badge, arg, reply);
    } else if (op == AGENTIC_FILE_BUF_WRITE) {
        handle_buf_write(badge, arg, reply);
    } else if (op == AGENTIC_FILE_BUF_SIZE) {
        handle_buf_size(arg, reply);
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
