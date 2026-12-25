/*
 * file-store: Workspace files, through a separate buffer for each client.
 *
 * SKELETON (#67). Every request fails until the functions below are written.
 * Untrusted. A client must reach only its own buffer, chosen by badge.
 */

#include <agentic/tool.h>

const struct agentic_tool agentic_this_tool = {
    .name = "file-store",
    .handle = NULL, /* TODO(#67) */
    .drain = NULL,  /* TODO(#67): needed before this tool can be revoked */
    .abort = NULL,  /* TODO(#67) */
};
