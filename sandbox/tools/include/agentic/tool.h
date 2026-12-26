/*
 * Messages that a tool server accepts, and the interface each tool implements.
 *
 * Agents call a server on its endpoint, with a badge below AGENTIC_TOOL_CLIENTS.
 * The monitor signals a notification that is bound to the server's thread, with a
 * badge above that range, so a client cannot pass itself off as the monitor. What
 * the monitor asks for is in a mailbox, a page that it shares with this server.
 *
 * The kernel can deliver a call twice: a client that is suspended while it waits
 * for a reply makes the call again when it resumes (docs/spec/sandbox.md, "Calls
 * that are repeated"). Each request therefore has a number, which a client starts
 * at 1 and raises for each new request. A server carries out each number once.
 * This protects against accidents. A client that lies about its numbers can only
 * repeat its own requests, which it could do anyway.
 *
 * Status: draft. Nothing acts on the label in a reply. The monitor is to taint a
 * client when it is given the capability (docs/spec/sandbox.md). Until it does,
 * labelled data may leave a server only through a buffer with that label.
 */

#ifndef AGENTIC_TOOL_H
#define AGENTIC_TOOL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include <agentic/monitor.h>

#define AGENTIC_TOOL_CLIENT_BITS 8 /* badges are below 2^8, as in core.h */
#define AGENTIC_TOOL_CLIENTS (1u << AGENTIC_TOOL_CLIENT_BITS)
#define AGENTIC_TOOL_MONITOR_BADGE AGENTIC_TOOL_CLIENTS
/* From the network domain, on the same notification (agentic/link.h). The kernel joins
 * the badges of signals that arrive together, so each is one bit. */
#define AGENTIC_TOOL_LINK_BADGE (AGENTIC_TOOL_CLIENTS << 1)

/* Per-client shared buffers are 4 KiB pages. The monitor does not check that a badge
 * matches the buffer that its holder was granted (docs/spec/sandbox.md, "Local tool
 * protection domains"). The top 2 bits of an 8-bit badge
 * select buffer 0..3 (1..63 -> 0, 64..127 -> 1, 128..191 -> 2, 192..255 -> 3). */
#define AGENTIC_TOOL_BUF_SIZE 4096u
#define AGENTIC_TOOL_BUF_SHIFT 6u
#define AGENTIC_TOOL_BUFFERS (AGENTIC_TOOL_CLIENTS >> AGENTIC_TOOL_BUF_SHIFT)

typedef enum agentic_tool_op {
    AGENTIC_TOOL_REQUEST = 1, /* client: what the tool defines, request number */
} agentic_tool_op_t;

/* What the monitor can ask a server to do about a badge. One message can ask for
 * both. */
enum {
    AGENTIC_TOOL_DRAIN = 1, /* drop its messages that are received, not started */
    AGENTIC_TOOL_ABORT = 2, /* abandon its calls and do not reply               */
};

/* The monitor fills in the first three fields and signals. The server does what
 * they say, then sets `ok`, and last copies `number` to `answered`. An answer that
 * comes too late has an old number, so it is not taken for a later one. */
struct agentic_tool_mailbox {
    volatile uint64_t number;
    volatile uint64_t steps;
    volatile uint64_t badge;
    volatile uint64_t ok;
    volatile uint64_t answered;
};

typedef enum agentic_tool_status {
    AGENTIC_TOOL_OK = 0,
    AGENTIC_TOOL_REFUSED = 1,       /* the tool's own rules, or not allowed  */
    AGENTIC_TOOL_FAILED = 2,        /* tried and did not succeed             */
    AGENTIC_TOOL_UNIMPLEMENTED = 3,
    AGENTIC_TOOL_HELD = 4,          /* inside a server only: answered later  */
} agentic_tool_status_t;

struct agentic_tool_reply {
    agentic_tool_status_t status;
    uint64_t length;                /* of the reply in the client's buffer   */
    agentic_label_t label;          /* of the data returned                  */
    uint64_t value;                 /* a result that fits in one register    */
};

/* A NULL function is not implemented, and its requests fail. `handle` can set the
 * status to AGENTIC_TOOL_HELD and answer later with agentic_tool_answer. Once
 * `abort` returns true, the shared code no longer holds that client's call. `wake` is
 * called when the network domain has written an answer.
 *
 * A server must wait for nothing except its own endpoint, or the monitor gives up on
 * it (docs/spec/sandbox.md, "Waiting for a tool server"). One that needs a device
 * holds the call and goes on receiving. */
struct agentic_tool {
    const char *name;               /* as in project/plan.toml */
    void (*handle)(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply);
    bool (*drain)(uint64_t badge);
    bool (*abort)(uint64_t badge);
    void (*wake)(void);
};

/* Each server defines this one object. */
extern const struct agentic_tool agentic_this_tool;

struct agentic_tool_reply agentic_tool_dispatch(const struct agentic_tool *tool, uint64_t badge,
                                                uint64_t op, uint64_t arg, uint64_t number);

/* For the runtime: do what the monitor asks about a badge. Every step is tried.
 * Returns false if one failed or is not implemented. */
bool agentic_tool_clean_up(const struct agentic_tool *tool, uint64_t steps, uint64_t badge);

/* For a tool: is a call from this client held? */
bool agentic_tool_holds(uint64_t badge);

/* For a tool: answer the call it holds for this client. Ignored if there is none. */
void agentic_tool_answer(uint64_t badge, struct agentic_tool_reply reply);

/* For the runtime: take the next answer to send, if there is one. */
bool agentic_tool_next_answer(uint64_t *badge, struct agentic_tool_reply *reply);

/* Optional per-client shared buffers and outbound sink page, registered by the
 * runtime or host tests. */
void agentic_tool_set_buffers(void *base, size_t count);
void agentic_tool_set_sink(void *sink);
void *agentic_tool_sink(void);

/* For a tool: is there a buffer that this client's badge selects? */
bool agentic_tool_has_buffer(uint64_t badge);

/* For a tool: copy the start of the client's buffer, reading each byte once, so that
 * the client cannot change what the tool has checked. Returns false, with nothing
 * copied, if there is no buffer or it is shorter. */
bool agentic_tool_take(uint64_t badge, uint8_t *to, size_t length);

/* For a tool: put data at the start of the client's buffer, and zeros after it up to
 * `area` bytes. Returns false, with nothing written, if that does not fit. */
bool agentic_tool_put(uint64_t badge, const uint8_t *from, size_t length, size_t area);

/* For a tool: clear private memory. The compiler does not leave this out. */
void agentic_tool_wipe(uint8_t *bytes, size_t length);

/* The two pages shared with the network domain, and how to wake it. NULL if the
 * server has no link. */
struct agentic_link_page;
struct agentic_tool_link {
    struct agentic_link_page *request;
    const struct agentic_link_page *answer;
    void (*notify)(void);
};
void agentic_tool_set_link(struct agentic_tool_link link);
struct agentic_tool_link agentic_tool_link(void);

#endif /* AGENTIC_TOOL_H */
