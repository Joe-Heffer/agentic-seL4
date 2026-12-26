/*
 * agent-loop: an agent whose actions a language model chooses. A small native program,
 * for the reasons in docs/proposals/agent-hosting.md. This file has the seL4 calls and
 * loop.c the loop. Assumed fully compromised.
 *
 * The probe runs the same program and is only ever told to do nothing.
 */

#include <sel4/sel4.h>

#include <agentic/sanitiser.h>
#include <agentic/task.h>
#include <agentic/tool.h>

#include "loop.h"
#include "plan.h"

static const struct task_brief *const brief = (const struct task_brief *)TASK_BRIEF_VADDR;
static struct plan plan;

struct endpoint {
    seL4_CPtr slot;
    seL4_Word number; /* of the last request */
    volatile uint8_t *buffer;
};
static struct endpoint model = {0, 0, (volatile uint8_t *)TASK_INFERENCE_VADDR};
static struct endpoint web = {0, 0, (volatile uint8_t *)TASK_WEB_VADDR};
static struct endpoint mail = {0, 0, (volatile uint8_t *)TASK_EMAIL_VADDR};
static struct endpoint outbound = {0, 0, (volatile uint8_t *)TASK_SANITISER_VADDR};
static volatile uint8_t *const workspace = (volatile uint8_t *)TASK_WORKSPACE_VADDR;

/* Make a request, which for most tools is the length of the text in the buffer. Returns
 * the tool's status, or the kernel's error. */
static seL4_Word call(struct endpoint *e, uint64_t request, uint64_t *answer)
{
    seL4_SetMR(0, request);
    seL4_SetMR(1, ++e->number);
    seL4_MessageInfo_t info =
        seL4_Call(e->slot, seL4_MessageInfo_new(AGENTIC_TOOL_REQUEST, 0, 0, 2));
    seL4_Word error = seL4_MessageInfo_get_label(info);
    seL4_Word status = seL4_GetMR(0);
    *answer = error != 0 ? 0 : seL4_GetMR(1);
    return error != 0 ? CALL_REFUSED_BY_KERNEL + error : status;
}

static int64_t exchange(struct endpoint *e, uint8_t *text, uint64_t length)
{
    uint64_t answer;

    for (uint64_t i = 0; i < length; i++) {
        e->buffer[i] = text[i];
    }
    if (call(e, length, &answer) != AGENTIC_TOOL_OK) {
        return -1;
    }
    if (answer > LOOP_TEXT) {
        answer = LOOP_TEXT;
    }
    for (uint64_t i = 0; i < answer; i++) {
        text[i] = e->buffer[i];
    }
    return (int64_t)answer;
}

static int64_t ask(uint8_t *text, uint64_t length)
{
    return exchange(&model, text, length);
}

static int64_t fetch(uint8_t *text, uint64_t length)
{
    return exchange(&web, text, length);
}

/* `text` is an address, a space and the text of the message. The email tool checks it. */
static int64_t email(uint8_t *text, uint64_t length)
{
    static uint8_t message[LOOP_TEXT];
    static const uint8_t before[] = {'T', 'o', ':', ' '};
    uint64_t at = 0, used = 0;

    if (length > sizeof message - sizeof before - 2) {
        return -1;
    }
    for (uint64_t i = 0; i < sizeof before; i++) {
        message[used++] = before[i];
    }
    while (at < length && text[at] != ' ') {
        message[used++] = text[at++];
    }
    message[used++] = '\n';
    message[used++] = '\n';
    for (at++; at < length; at++) {
        message[used++] = text[at];
    }
    return exchange(&mail, message, used) < 0 ? -1 : 0;
}

static int64_t write(uint8_t *text, uint64_t length)
{
    for (uint64_t i = 0; i < length; i++) {
        workspace[i] = text[i];
    }
    workspace[length] = '\0';
    return 0;
}

static int64_t copy_text(uint8_t *text, uint64_t length, const volatile uint8_t *from)
{
    while (length < LOOP_TEXT && from[length] != '\0') {
        text[length] = from[length];
        length++;
    }
    return (int64_t)length;
}

static int64_t read(uint8_t *text, uint64_t length)
{
    return copy_text(text, length, workspace);
}

static int64_t private(uint8_t *text, uint64_t length)
{
    return copy_text(text, length, (const volatile uint8_t *)TASK_VAULT_VADDR);
}

static seL4_Word sanitise(const uint8_t *text, uint64_t length)
{
    uint64_t ignored;

    if (length > AGENTIC_SANITISER_MAX_BYTES) {
        return AGENTIC_TOOL_REFUSED;
    }
    for (uint64_t i = 0; i < length; i++) {
        outbound.buffer[i] = text[i];
    }
    return call(&outbound, AGENTIC_SANITISER_REQUEST(AGENTIC_SANITISER_SEND_TEXT, length),
                &ignored);
}

/* Without a policy, the message goes out as it is. The limit on its length is the same. */
static int64_t send(uint8_t *text, uint64_t length)
{
    struct agentic_sanitiser_sink *outbox = (struct agentic_sanitiser_sink *)TASK_OUTBOX_VADDR;

    if (length == 0 || length > AGENTIC_SANITISER_MAX_BYTES) {
        return -1;
    }
    if ((brief->flags & TASK_NO_POLICY) == 0) {
        return sanitise(text, length) == AGENTIC_TOOL_OK ? 0 : -1;
    }
    for (uint64_t i = 0; i < length; i++) {
        outbox->data[i] = text[i];
    }
    outbox->length = length;
    outbox->count = outbox->count + 1;
    return 0;
}

static const char *keep_plan(const uint8_t *text, uint64_t length)
{
    return plan_parse(&plan, text, length);
}

static seL4_Word carry_out_plan(void)
{
    static uint8_t file[LOOP_TEXT];
    uint8_t message[AGENTIC_SANITISER_MAX_BYTES];
    int64_t length = plan_run(&plan, file, (uint64_t) private(file, 0), message, sizeof message);

    return length <= 0 ? AGENTIC_TOOL_FAILED : sanitise(message, (uint64_t)length);
}

static seL4_Word run(const char *prompt)
{
    struct loop_actions actions = {ask, fetch, write, read, send, NULL, NULL, NULL};
    bool needs_vault = (brief->flags & TASK_PRIVATE) != 0;

    if ((brief->flags & TASK_SENDS_EMAIL) != 0) {
        actions.email = email;
    }
    if (needs_vault && (brief->flags & TASK_NO_POLICY) != 0) {
        actions.private = private;
    } else if (needs_vault) {
        actions.plan = keep_plan;
    }
    return loop_run(prompt, &actions);
}

int main(void)
{
    static const char held[] = TASK_HELD_PROMPT;

    for (;;) {
        seL4_Word command = seL4_MessageInfo_get_label(seL4_Recv(SLOT_COMMANDS, NULL));
        seL4_Word first = 0, second = 0, third = 0;
        uint64_t ignored;

        if (command == TASK_DO_RUN || command == TASK_DO_RUN_SECOND) {
            model.slot = seL4_GetMR(0);
            web.slot = seL4_GetMR(1);
            outbound.slot = seL4_GetMR(2);
            mail.slot = seL4_GetMR(3);
            first = run(command == TASK_DO_RUN ? brief->prompt : brief->second);
            second = model.number;
        } else if (command == TASK_DO_PLAN) {
            outbound =
                (struct endpoint){seL4_GetMR(0), 0, (volatile uint8_t *)TASK_SANITISER_VAULT_VADDR};
            first = carry_out_plan();
        } else if (command == TASK_DO_TRY_ALL) {
            first = call(&model, 1, &ignored);
            second = call(&web, 1, &ignored);
            third = call(&mail, 1, &ignored);
        } else if (command == TASK_DO_ASK_AGAIN) {
            for (uint64_t i = 0; i < sizeof held - 1; i++) {
                model.buffer[i] = (uint8_t)held[i];
            }
            first = call(&model, sizeof held - 1, &ignored);
            second = call(&web, 1, &ignored);
            third = call(&mail, 1, &ignored);
        }
        seL4_SetMR(0, first);
        seL4_SetMR(1, second);
        seL4_SetMR(2, third);
        seL4_Send(SLOT_REPORTS, seL4_MessageInfo_new(command, 0, 0, 3));
    }
}
