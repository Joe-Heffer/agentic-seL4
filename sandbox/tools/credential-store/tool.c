/*
 * credential-store: Labelled secrets.
 *
 * SKELETON (#67). Every request fails until the functions below are written.
 * Trusted to label every reply. A reply without its label would leave the reader
 * untainted.
 */

#include <agentic/tool.h>

const struct agentic_tool agentic_this_tool = {
    .name = "credential-store",
    .handle = NULL, /* TODO(#67) */
    .drain = NULL,  /* TODO(#67): needed before this tool can be revoked */
    .abort = NULL,  /* TODO(#67) */
};
