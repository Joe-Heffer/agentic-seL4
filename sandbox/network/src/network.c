/*
 * network: owns the network device. Every external service is reached through it.
 *
 * SKELETON (#68). It speaks the tool protocol, but its clients are web-fetch,
 * email and llm-inference, never the agent. Trusted to forward only what it is
 * sent. The driver, the network stack and where TLS ends are not decided.
 */

#include <agentic/tool.h>

const struct agentic_tool agentic_this_tool = {
    .name = "network",
    .handle = NULL, /* TODO(#68) */
    .drain = NULL,  /* TODO(#68) */
    .abort = NULL,  /* TODO(#68) */
};
