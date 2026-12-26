/*
 * web-fetch: HTTP GET requests, sent through the network domain.
 *
 * The argument of a request is the length of the address in the client's buffer. The
 * page replaces it. Untrusted, and an external sink: even an address carries data out.
 */

#include <agentic/link.h>
#include <agentic/tool.h>

#define MAX_ADDRESS 512u

static bool starts_with(const volatile uint8_t *data, uint64_t length, const char *prefix)
{
    for (uint64_t i = 0; prefix[i] != '\0'; i++) {
        if (i >= length || data[i] != (uint8_t)prefix[i]) {
            return false;
        }
    }
    return true;
}

/* Printable characters without spaces, so that an address cannot add a header. */
static bool accept(const volatile uint8_t *data, uint64_t length)
{
    if (length > MAX_ADDRESS
        || !(starts_with(data, length, "https://") || starts_with(data, length, "http://"))) {
        return false;
    }
    for (uint64_t i = 0; i < length; i++) {
        if (data[i] <= ' ' || data[i] > '~') {
            return false;
        }
    }
    return true;
}

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    agentic_remote_start(badge, arg, accept, reply);
}

const struct agentic_tool agentic_this_tool = {
    .name = "web-fetch",
    .handle = handle,
    .drain = agentic_remote_drain,
    .abort = agentic_remote_abort,
    .wake = agentic_remote_wake,
};
