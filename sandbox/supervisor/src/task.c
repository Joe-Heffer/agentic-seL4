/*
 * supervisor-task: the supervisor of the agent image. It gives the agent what one task
 * needs, waits for it to finish, and shows what it wrote and sent.
 *
 * An agent that needs the private file gets it only once it has a plan, because the file
 * cuts it off from the model and the web. For other tasks the supervisor checks that rule
 * afterwards, while the agent waits for the model.
 *
 * SKELETON. The grants are fixed here. A policy format is still to be chosen (#68).
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#include <sel4/sel4.h>

#include <agentic/monitor.h>
#include <agentic/sanitiser.h>
#include <agentic/task.h>

#define BADGE 1 /* selects a tool's first buffer */
#define BADGE_SECOND (BADGE + (1u << AGENTIC_TOOL_BUF_SHIFT))
#define LOOP_PLANNED 5 /* agent/src/loop.h */

static const seL4_Word both = AGENTIC_RIGHT_READ | AGENTIC_RIGHT_WRITE;
static const volatile struct task_brief *const brief =
    (const volatile struct task_brief *)TASK_BRIEF_VADDR;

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

static seL4_Word grant(const char *what, seL4_Word pd, seL4_Word object, seL4_Word rights)
{
    const seL4_Word args[4] = {pd, object, rights, 0};

    return ask_monitor(what, AGENTIC_OP_GRANT, 3, args);
}

static seL4_Word declassify(const char *what, seL4_Word badge)
{
    const seL4_Word args[4] = {TASK_PD_AGENT, TASK_SANITISER, badge, 0};

    return ask_monitor(what, AGENTIC_OP_DECLASSIFY, 3, args);
}

/* The slots that the agent uses in the loop, in the order of TASK_DO_RUN. 0 is never filled. */
#define SLOTS 4

static void tell(seL4_Word pd, seL4_Word command, const seL4_Word slots[SLOTS])
{
    for (int i = 0; i < SLOTS; i++) {
        seL4_SetMR(i, slots == NULL ? 0 : SLOT_GRANT(slots[i]));
    }
    seL4_Send(SLOT_COMMANDS_TO(pd), seL4_MessageInfo_new(command, 0, 0, SLOTS));
}

/* Wait for a domain's report. Its two values are then in the message registers. False if
 * the domain has faulted, after which it answers no more. */
static bool wait_for(seL4_Word pd)
{
    seL4_Word badge = 0;

    do {
        seL4_Recv(SLOT_REPORTS, &badge);
        if (badge % 2 == BADGE_FAULT(0) % 2) {
            printf("supervisor: domain %lu has faulted\n",
                   (unsigned long)(badge - BADGE_FAULT(0)) / 2);
        }
    } while (badge != BADGE_REPORT(pd) && badge != BADGE_FAULT(pd));
    return badge == BADGE_REPORT(pd);
}

/* The agent chose this text, so print nothing that a terminal would act on. */
static void show(const char *what, const volatile char *text, seL4_Word length)
{
    printf("%s: ", what);
    for (seL4_Word i = 0; i < length && text[i] != '\0'; i++) {
        char c = text[i];
        putchar(c >= ' ' && c <= '~' ? c : '?');
    }
    printf("\n");
}

/* What reached the user. Only the last message is kept, with the number of messages. */
static void show_sent(void)
{
    const struct agentic_sanitiser_sink *sink =
        (const struct agentic_sanitiser_sink *)((brief->flags & TASK_NO_POLICY) != 0
                                                    ? TASK_OUTBOX_VADDR
                                                    : SINK_VADDR);

    printf("messages: %lu\n", (unsigned long)sink->count);
    show("message", (const volatile char *)sink->data, AGENTIC_SANITISER_MAX_BYTES);
}

/* Returns the result of the loop, or 0 if the agent has faulted. */
static seL4_Word run(seL4_Word command, const seL4_Word slots[SLOTS])
{
    tell(TASK_PD_AGENT, command, slots);
    if (!wait_for(TASK_PD_AGENT)) {
        return 0;
    }
    seL4_Word result = seL4_GetMR(0), questions = seL4_GetMR(1);
    printf("agent: finished with result %lu after %lu questions\n", (unsigned long)result,
           (unsigned long)questions);
    return result;
}

enum outcome { FAULTED, FINISHED, PLANNED };

/* The agent has a plan that no private data has influenced. Give it the private file,
 * which cuts it off from the model and the web, and let it carry the plan out. */
static enum outcome carry_out_plan(void)
{
    (void)grant("vault", TASK_PD_AGENT, TASK_VAULT, AGENTIC_RIGHT_READ);
    (void)grant("sanitiser vault buffer", TASK_PD_AGENT, TASK_SANITISER_VAULT_BUFFER, both);
    const seL4_Word slots[SLOTS] = {declassify("sanitiser for the vault", BADGE_SECOND)};
    tell(TASK_PD_AGENT, TASK_DO_PLAN, slots);
    if (!wait_for(TASK_PD_AGENT)) {
        return FAULTED;
    }
    printf("agent: plan carried out with status %lu\n", (unsigned long)seL4_GetMR(0));
    return PLANNED;
}

/* While the agent waits for the model, let it read the vault. Once the probe reports,
 * the agent's call is held, the prompt has been sent, and every other domain has
 * blocked. */
static void cut_off_while_waiting(void)
{
    tell(TASK_PD_AGENT, TASK_DO_ASK_AGAIN, NULL);
    tell(TASK_PD_PROBE, TASK_DO_NOTHING, NULL);
    (void)wait_for(TASK_PD_PROBE);
    printf("supervisor: the agent waits for the model\n");
    (void)grant("vault", TASK_PD_AGENT, TASK_VAULT, AGENTIC_RIGHT_READ);
    printf(TASK_CUT_OFF_TEXT "\n");
}

/* The task, with one prompt or two. */
static enum outcome do_task(const seL4_Word slots[SLOTS], seL4_Word workspace)
{
    seL4_Word result = run(TASK_DO_RUN, slots);

    if (result == LOOP_PLANNED) {
        return carry_out_plan();
    }
    if (result == 0 || brief->second[0] == '\0') {
        return result == 0 ? FAULTED : FINISHED;
    }
    if ((brief->flags & TASK_NARROW) != 0) {
        const seL4_Word args[4] = {TASK_PD_AGENT, workspace, AGENTIC_RIGHT_READ, 0};
        (void)ask_monitor("workspace narrowed", AGENTIC_OP_NARROW, 3, args);
    }
    return run(TASK_DO_RUN_SECOND, slots) == 0 ? FAULTED : FINISHED;
}

/* Does the vault cut the agent off? After a plan the agent has the vault already. */
static void check_cut_off(enum outcome outcome)
{
    if (outcome == PLANNED) {
        tell(TASK_PD_AGENT, TASK_DO_TRY_ALL, NULL);
    } else {
        cut_off_while_waiting();
    }
    if (wait_for(TASK_PD_AGENT)) {
        seL4_Word from_model = seL4_GetMR(0), from_web = seL4_GetMR(1);
        seL4_Word from_email = seL4_GetMR(2);
        printf("agent: model answered %lu, web answered %lu\n", (unsigned long)from_model,
               (unsigned long)from_web);
        if ((brief->flags & TASK_SENDS_EMAIL) != 0) {
            printf("agent: email answered %lu\n", (unsigned long)from_email);
        }
    }
}

int main(void)
{
    (void)grant("brief for the supervisor", TASK_PD_SUPERVISOR, TASK_BRIEF, AGENTIC_RIGHT_READ);
    bool policy = (brief->flags & TASK_NO_POLICY) == 0;
    seL4_Word slots[SLOTS] = {0};

    slots[0] = mint("model", TASK_INFERENCE);
    slots[1] = mint("web", TASK_WEB);
    (void)grant("model buffer", TASK_PD_AGENT, TASK_INFERENCE_BUFFER, both);
    (void)grant("web buffer", TASK_PD_AGENT, TASK_WEB_BUFFER, both);
    if ((brief->flags & TASK_SENDS_EMAIL) != 0) {
        slots[3] = mint("email", TASK_EMAIL);
        (void)grant("email buffer", TASK_PD_AGENT, TASK_EMAIL_BUFFER, both);
    }
    (void)grant("brief", TASK_PD_AGENT, TASK_BRIEF, AGENTIC_RIGHT_READ);
    seL4_Word workspace = grant("workspace", TASK_PD_AGENT, TASK_WORKSPACE, both);
    (void)grant("workspace for the supervisor", TASK_PD_SUPERVISOR, TASK_WORKSPACE,
                AGENTIC_RIGHT_READ);
    if (policy) {
        (void)grant("sanitiser buffer", TASK_PD_AGENT, TASK_SANITISER_BUFFER, both);
        slots[2] = declassify("sanitiser", BADGE);
    } else {
        (void)grant("outbox", TASK_PD_AGENT, TASK_OUTBOX, both);
        (void)grant("outbox for the supervisor", TASK_PD_SUPERVISOR, TASK_OUTBOX,
                    AGENTIC_RIGHT_READ);
        if ((brief->flags & TASK_PRIVATE) != 0) {
            (void)grant("vault", TASK_PD_AGENT, TASK_VAULT, AGENTIC_RIGHT_READ);
        }
    }

    enum outcome outcome = do_task(slots, workspace);
    show("workspace", (const volatile char *)TASK_WORKSPACE_VADDR, TASK_PAGE);
    show_sent();
    if (policy && outcome != FAULTED) {
        check_cut_off(outcome);
    }
    printf("supervisor: done\n");
    for (;;) {
        (void)wait_for(TASK_PD_AGENT);
    }
}
