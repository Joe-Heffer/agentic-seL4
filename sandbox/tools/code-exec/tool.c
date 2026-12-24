/*
 * code-exec: Runs code that the agent wrote.
 *
 * SKELETON (#67). Every request fails until the functions below are written.
 * Untrusted. Its domain gets no capability beyond its input and output. The
 * interpreter is not chosen yet.
 */

#include <agentic/tool.h>

const struct agentic_tool agentic_this_tool = {
    .name = "code-exec",
    .handle = NULL, /* TODO(#67) */
    .drain = NULL,  /* TODO(#67): needed before this tool can be revoked */
    .abort = NULL,  /* TODO(#67) */
};
