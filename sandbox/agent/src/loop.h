/*
 * The agent loop: ask the model for one action, carry it out, add the result to the
 * conversation, and repeat. No seL4 calls, so that host tests can cover it. Nothing
 * trusts this code: whatever it does, the agent can use only what it was given.
 */

#ifndef LOOP_H
#define LOOP_H

#include <stdint.h>

#define LOOP_TEXT 4000u  /* longest conversation, below a buffer's 4 KiB */
#define LOOP_STEPS 12u   /* questions to the model */
#define LOOP_RESULT 1200u /* longest result that goes into the conversation */

/* What the agent can do. The prompt tells the model which actions it has. Each function
 * returns the length of the text it left in `text`, which has room for LOOP_TEXT bytes,
 * or -1 if it was refused or failed. */
struct loop_actions {
    int64_t (*ask)(uint8_t *text, uint64_t length);   /* prompt -> answer */
    int64_t (*fetch)(uint8_t *text, uint64_t length); /* address -> page  */
    int64_t (*write)(uint8_t *text, uint64_t length); /* new contents of the workspace */
    int64_t (*read)(uint8_t *text, uint64_t length);  /* length 0 -> the contents */
    int64_t (*send)(uint8_t *text, uint64_t length);  /* a message to the user */
    int64_t (*email)(uint8_t *text, uint64_t length); /* an address, a space and a text.
                                                       * NULL if it has no email */
    int64_t (*private)(uint8_t *text, uint64_t length); /* length 0 -> the private file.
                                                         * NULL if it may not */
    /* Keep a plan for after the loop. Returns NULL, or what is wrong with it. This
     * function is NULL if the agent cannot plan. */
    const char *(*plan)(const uint8_t *text, uint64_t length);
};

enum loop_result {
    LOOP_GO_ON, /* inside the loop only */
    LOOP_DONE,
    LOOP_NO_MODEL, /* the model could not be used */
    LOOP_TOO_LONG, /* the conversation is full */
    LOOP_TOO_MANY, /* no DONE within LOOP_STEPS */
    LOOP_PLANNED,  /* a valid plan, which is to be carried out next */
};

enum loop_result loop_run(const char *prompt, const struct loop_actions *actions);

#endif /* LOOP_H */
