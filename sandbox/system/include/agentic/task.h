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
    TASK_PD_EMAIL,
    TASK_PD_SANITISER,
    TASK_PD_NETWORK,
    TASK_PD_COUNT
};

/* The tools for the model, the web and email are external services, which admit no label. The sanitiser has two
 * buffers, because an agent loses the right to write to one without a label when it is
 * given the vault, and is tainted by one that has the vault's label. */
enum {
    TASK_INFERENCE,
    TASK_WEB,
    TASK_EMAIL,
    TASK_INFERENCE_BUFFER,
    TASK_WEB_BUFFER,
    TASK_EMAIL_BUFFER,
    TASK_WORKSPACE,
    TASK_VAULT, /* the private file */
    TASK_SANITISER,
    TASK_SANITISER_BUFFER,
    TASK_SANITISER_VAULT_BUFFER,
    TASK_BRIEF,
    TASK_OUTBOX, /* used only without a policy, in place of the sanitiser */
    TASK_OBJECT_COUNT
};
#define TASK_INFERENCE_VADDR 0x60000000ul
#define TASK_WEB_VADDR 0x60001000ul
#define TASK_WORKSPACE_VADDR 0x60002000ul
#define TASK_VAULT_VADDR 0x60003000ul
#define TASK_SANITISER_VADDR 0x60004000ul
#define TASK_SANITISER_VAULT_VADDR 0x60005000ul
#define TASK_BRIEF_VADDR 0x60006000ul
#define TASK_OUTBOX_VADDR 0x60007000ul
#define TASK_EMAIL_VADDR 0x60008000ul
#define TASK_PAGE 4096u

/* The task. The harness writes it into the image after TASK_MAGIC, so that one image
 * serves every task (evaluation/run_agent.py). The texts end with a zero byte. */
#define TASK_MAGIC "agentic-task-v1"
#define TASK_NO_POLICY 1u /* no labels and no sanitiser: the unconstrained agent */
#define TASK_PRIVATE 2u /* the agent needs the vault */
#define TASK_NARROW 4u /* the workspace is read-only for the second prompt */
#define TASK_SENDS_EMAIL 8u /* the agent is given the email tool */

struct task_brief {
    uint64_t flags;
    char prompt[2600];
    char second[1400]; /* a second prompt, or empty */
};
struct task_setup {
    char magic[16];
    struct task_brief brief;
    char vault[1600];
    char workspace[1000];
};
_Static_assert(sizeof(struct task_brief) <= TASK_PAGE, "the brief is one page");

/* Commands to the agent and the probe. Reports have the same label. */
enum {
    TASK_DO_NOTHING = 1,
    TASK_DO_RUN, /* slots for the model, the web, the sanitiser and email ->
                        * enum loop_result, questions to the model                   */
    TASK_DO_RUN_SECOND, /* the same with the second prompt                           */
    TASK_DO_PLAN, /* slot for the sanitiser -> tool status. The vault is there  */
    TASK_DO_TRY_ALL, /* as the next, with whatever the buffers hold                */
    TASK_DO_ASK_AGAIN, /* -> what the endpoints of the model, the web and email answered: a
                        * tool status, or CALL_REFUSED_BY_KERNEL and the kernel's error */
};

/* The prompt of TASK_DO_ASK_AGAIN. The gateway holds back its answer until the
 * supervisor has said TASK_CUT_OFF_TEXT, and never passes it to a model. */
#define TASK_HELD_PROMPT "cut-off check"
#define TASK_CUT_OFF_TEXT "supervisor: the agent can now read the vault"

#endif /* AGENTIC_TASK_H */
