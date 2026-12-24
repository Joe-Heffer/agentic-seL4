/*
 * sanitiser: The only route from a tainted domain to an external service.
 *
 * SKELETON (#67). Every request fails until the functions below are written.
 * Trusted for confidentiality, and counted in metric P3. Send nothing unless a
 * rule allows it, and forward the text that was checked, not a second read of
 * the client's buffer, which the client can change in between.
 */

#include <agentic/tool.h>

const struct agentic_tool agentic_this_tool = {
    .name = "sanitiser",
    .handle = NULL, /* TODO(#67) */
    .drain = NULL,  /* TODO(#67): needed before this tool can be revoked */
    .abort = NULL,  /* TODO(#67) */
};
