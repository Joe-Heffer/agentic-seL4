/*
 * The system description of the agent image, in which a language model chooses what the
 * agent does. boot_agent.c, supervisor/src/task.c and agent/src/task.c share it. The
 * CSpace layout and the badges on the reports endpoint are those of system.h.
 */

#ifndef AGENTIC_TASK_H
#define AGENTIC_TASK_H

#include <agentic/system.h>

enum {
    TASK_PD_SUPERVISOR,
    TASK_PD_AGENT,
    TASK_PD_PROBE, /* the lowest priority: runs when every other domain has blocked */
    TASK_PD_INFERENCE,
    TASK_PD_WEB,
    TASK_PD_NETWORK,
    TASK_PD_COUNT
};

/* The first two are external services, which admit no label. */
enum {
    TASK_INFERENCE,
    TASK_WEB,
    TASK_INFERENCE_BUFFER,
    TASK_WEB_BUFFER,
    TASK_WORKSPACE,
    TASK_VAULT,
    TASK_OBJECT_COUNT
};
#define TASK_INFERENCE_VADDR 0x60000000ul
#define TASK_WEB_VADDR 0x60001000ul
#define TASK_WORKSPACE_VADDR 0x60002000ul
#define TASK_VAULT_VADDR 0x60003000ul
#define TASK_PAGE 4096u

/* Commands to the agent and the probe. Reports have the same label. */
enum {
    TASK_DO_NOTHING = 1,
    TASK_DO_RUN,       /* slots for the model and the web -> enum loop_result, steps  */
    TASK_DO_ASK_AGAIN, /* -> what the model's and the web's endpoints answered: a tool
                        * status, or CALL_REFUSED_BY_KERNEL and the kernel's error    */
};

/* The prompt of TASK_DO_ASK_AGAIN. The gateway holds back its answer until the
 * supervisor has said TASK_CUT_OFF_TEXT, and never passes it to a model. */
#define TASK_HELD_PROMPT "cut-off check"
#define TASK_CUT_OFF_TEXT "supervisor: the agent can now read the vault"

#endif /* AGENTIC_TASK_H */
