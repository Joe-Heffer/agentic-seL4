/*
 * email: Outbound messages, sent through the network domain.
 *
 * SKELETON (#68). Every request fails until the functions below are written.
 * Untrusted, and an external sink. Tests use a local server only.
 */

#include <agentic/tool.h>

const struct agentic_tool agentic_this_tool = {
    .name = "email",
    .handle = NULL, /* TODO(#68) */
    .drain = NULL,  /* TODO(#68): needed before this tool can be revoked */
    .abort = NULL,  /* TODO(#68) */
};
