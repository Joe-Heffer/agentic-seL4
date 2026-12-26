/*
 * The link between a tool server and the network domain: one page for requests, which
 * only the server can write, and one for answers, which only the network domain can.
 * Each side wakes the other with a notification, so neither ever waits for the other.
 *
 * The writer fills in everything else first and `number` last. One request is
 * outstanding at a time. A server withdraws a request by setting its number to 0: it
 * is then not sent, unless that has begun already. An answer to an earlier number is
 * ignored.
 */

#ifndef AGENTIC_LINK_H
#define AGENTIC_LINK_H

#include <stdbool.h>
#include <stdint.h>

#include <agentic/tool.h>

#define AGENTIC_LINK_DATA 4064u

struct agentic_link_page {
    volatile uint32_t number; /* 0 if there is nothing */
    volatile uint32_t status; /* answers only: enum agentic_tool_status */
    volatile uint32_t length;
    uint32_t unused[5];
    volatile uint8_t data[AGENTIC_LINK_DATA];
};
_Static_assert(sizeof(struct agentic_link_page) == 4096, "a link page is one page");

/* Which outside service a link is for. The network domain knows this from the page, so
 * a server cannot ask for another server's service. */
enum agentic_link_service {
    AGENTIC_LINK_INFERENCE,
    AGENTIC_LINK_WEB,
    AGENTIC_LINK_EMAIL,
    AGENTIC_LINK_SERVICES,
};

/* For a tool that passes requests to an outside service (sandbox/network/src/remote.c).
 * Send `length` bytes of the client's buffer and hold the call. `accept` may refuse
 * them. It sees the copy that is sent, which the client cannot change. The answer
 * replaces the contents of the client's buffer. */
typedef bool (*agentic_remote_accept_t)(const volatile uint8_t *data, uint64_t length);
void agentic_remote_start(uint64_t badge, uint64_t length, agentic_remote_accept_t accept,
                          struct agentic_tool_reply *reply);
/* The `drain`, `abort` and `wake` of such a tool. */
bool agentic_remote_drain(uint64_t badge);
bool agentic_remote_abort(uint64_t badge);
void agentic_remote_wake(void);

#endif /* AGENTIC_LINK_H */
