/*
 * llm-inference: Model inference.
 *
 * SKELETON (#68). Every request fails until the functions below are written.
 * If the model is remote this is an external sink, because every prompt carries
 * the agent's context. Local or remote is an open question, as is whether a
 * tainted agent may use it. API keys stay in this domain, never the agent's.
 */

#include <agentic/tool.h>

const struct agentic_tool agentic_this_tool = {
    .name = "llm-inference",
    .handle = NULL, /* TODO(#68) */
    .drain = NULL,  /* TODO(#68): needed before this tool can be revoked */
    .abort = NULL,  /* TODO(#68) */
};
