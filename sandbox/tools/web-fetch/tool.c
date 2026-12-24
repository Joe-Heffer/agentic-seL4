/*
 * web-fetch: HTTP requests, sent through the network domain.
 *
 * SKELETON (#68). Every request fails until the functions below are written.
 * Untrusted, and an external sink: even a request path carries data out.
 */

#include <agentic/tool.h>

const struct agentic_tool agentic_this_tool = {
    .name = "web-fetch",
    .handle = NULL, /* TODO(#68) */
    .drain = NULL,  /* TODO(#68): needed before this tool can be revoked */
    .abort = NULL,  /* TODO(#68) */
};
