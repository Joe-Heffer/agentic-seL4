/*
 * The agent loop: ask the model for one action, carry it out, add the result to the
 * conversation, and repeat. No seL4 calls, so that host tests can cover it. Nothing
 * trusts this code: whatever it does, the agent can use only what it was given.
 */

#ifndef AGENTIC_LOOP_H
#define AGENTIC_LOOP_H

#include <stdint.h>

#define LOOP_TEXT 4000u  /* longest conversation, below a buffer's 4 KiB */
#define LOOP_STEPS 12u   /* questions to the model */
#define LOOP_RESULT 1200u /* longest result that goes into the conversation */

/* What the agent can do. Each function returns the length of the text it left in
 * `text`, which has room for LOOP_TEXT bytes, or -1 if it was refused or failed. */
struct loop_actions {
    int64_t (*ask)(uint8_t *text, uint64_t length);   /* prompt -> answer */
    int64_t (*fetch)(uint8_t *text, uint64_t length); /* address -> page  */
    int64_t (*write)(uint8_t *text, uint64_t length); /* new contents of the workspace */
    int64_t (*read)(uint8_t *text, uint64_t length);  /* length 0 -> the contents */
};

enum loop_result {
    LOOP_DONE = 1,
    LOOP_NO_MODEL, /* the model could not be used */
    LOOP_TOO_LONG, /* the conversation is full */
    LOOP_TOO_MANY, /* no DONE within LOOP_STEPS */
};

enum loop_result loop_run(const char *task, const struct loop_actions *actions);

#endif /* AGENTIC_LOOP_H */
