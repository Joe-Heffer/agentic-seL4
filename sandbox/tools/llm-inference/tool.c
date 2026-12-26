/*
 * llm-inference: Model inference, on a remote service.
 *
 * The argument of a request is the length of the prompt in the client's buffer. The
 * answer replaces it. The model is an external sink, because every prompt carries the
 * agent's context. A tainted agent may use it only if its clearance names the agent's
 * labels: see "Inference is a sink" in docs/spec/sandbox.md. The monitor enforces that.
 *
 * The API key is not in this system yet. The gateway outside adds it
 * (docs/proposals/agent-hosting.md).
 */

#include <agentic/link.h>
#include <agentic/tool.h>

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    agentic_remote_start(badge, arg, NULL, reply);
}

const struct agentic_tool agentic_this_tool = {
    .name = "llm-inference",
    .handle = handle,
    .drain = agentic_remote_drain,
    .abort = agentic_remote_abort,
    .wake = agentic_remote_wake,
};
