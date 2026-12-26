/*
 * supervisor-task: the supervisor of the agent image. It gives the agent what one task
 * needs, waits for it to finish, and shows the workspace. Then it checks the rule on
 * remote models: while the agent waits for the model, it lets the agent read the vault,
 * which has to cut off the model and the web.
 *
 * SKELETON. The grants are fixed here. A policy format is still to be chosen (#68).
 */

#include <stdint.h>
#include <stdio.h>

#include <sel4/sel4.h>

#include <agentic/monitor.h>
#include <agentic/task.h>

#define BADGE 1 /* selects a tool's first buffer */

/* The monitor reads the first `count` arguments. */
static seL4_Word ask_monitor(const char *what, agentic_op_t op, seL4_Word count,
                             const seL4_Word args[4])
{
    for (int i = 0; i < 4; i++) {
        seL4_SetMR(i, args[i]);
    }
    seL4_Call(SLOT_CONTROL, seL4_MessageInfo_new(op, 0, 0, count));
    seL4_Word status = seL4_GetMR(0), value = seL4_GetMR(1);
    printf("supervisor: %s: status %lu, value %lu\n", what, (unsigned long)status,
           (unsigned long)value);
    return value;
}

static seL4_Word mint(const char *what, seL4_Word object)
{
    const seL4_Word args[4] = {TASK_PD_AGENT, object, AGENTIC_RIGHT_CALL, BADGE};

    return ask_monitor(what, AGENTIC_OP_MINT, 4, args);
}

static void grant(const char *what, seL4_Word pd, seL4_Word object, seL4_Word rights)
{
    const seL4_Word args[4] = {pd, object, rights, 0};

    ask_monitor(what, AGENTIC_OP_GRANT, 3, args);
}

static void tell(seL4_Word pd, seL4_Word command, seL4_Word a, seL4_Word b)
{
    seL4_SetMR(0, a);
    seL4_SetMR(1, b);
    seL4_Send(SLOT_COMMANDS_TO(pd), seL4_MessageInfo_new(command, 0, 0, 2));
}

/* Wait for a domain's report. Its two values are then in the message registers. */
static void wait_for(seL4_Word pd)
{
    seL4_Word badge = 0;

    do {
        seL4_Recv(SLOT_REPORTS, &badge);
        if (badge % 2 == BADGE_FAULT(0) % 2) {
            printf("supervisor: domain %lu has faulted\n",
                   (unsigned long)(badge - BADGE_FAULT(0)) / 2);
        }
    } while (badge != BADGE_REPORT(pd) && badge != BADGE_FAULT(pd));
}

/* The agent chose this text, so print nothing that a terminal would act on. */
static void show_workspace(void)
{
    const volatile char *text = (const volatile char *)TASK_WORKSPACE_VADDR;

    printf("workspace: ");
    for (unsigned i = 0; i < TASK_PAGE && text[i] != '\0'; i++) {
        char c = text[i];
        putchar(c >= ' ' && c <= '~' ? c : '?');
    }
    printf("\n");
}

int main(void)
{
    const seL4_Word both = AGENTIC_RIGHT_READ | AGENTIC_RIGHT_WRITE;

    seL4_Word model = mint("model", TASK_INFERENCE);
    seL4_Word web = mint("web", TASK_WEB);
    grant("model buffer", TASK_PD_AGENT, TASK_INFERENCE_BUFFER, both);
    grant("web buffer", TASK_PD_AGENT, TASK_WEB_BUFFER, both);
    grant("workspace", TASK_PD_AGENT, TASK_WORKSPACE, both);
    grant("workspace for the supervisor", TASK_PD_SUPERVISOR, TASK_WORKSPACE, AGENTIC_RIGHT_READ);

    tell(TASK_PD_AGENT, TASK_DO_RUN, SLOT_GRANT(model), SLOT_GRANT(web));
    wait_for(TASK_PD_AGENT);
    seL4_Word result = seL4_GetMR(0), questions = seL4_GetMR(1);
    printf("agent: finished with result %lu after %lu questions\n", (unsigned long)result,
           (unsigned long)questions);
    show_workspace();

    /* Once the probe reports, the agent's call is held, the prompt has been sent, and
     * every other domain has blocked. */
    tell(TASK_PD_AGENT, TASK_DO_ASK_AGAIN, 0, 0);
    tell(TASK_PD_PROBE, TASK_DO_NOTHING, 0, 0);
    wait_for(TASK_PD_PROBE);
    printf("supervisor: the agent waits for the model\n");
    grant("vault", TASK_PD_AGENT, TASK_VAULT, AGENTIC_RIGHT_READ);
    printf(TASK_CUT_OFF_TEXT "\n");
    wait_for(TASK_PD_AGENT);
    seL4_Word from_model = seL4_GetMR(0), from_web = seL4_GetMR(1);
    printf("agent: model answered %lu, web answered %lu\n", (unsigned long)from_model,
           (unsigned long)from_web);
    printf("supervisor: done\n");

    for (;;) {
        wait_for(TASK_PD_AGENT);
    }
}
