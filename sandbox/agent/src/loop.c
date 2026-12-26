/* The agent loop. See loop.h. */

#include <stdbool.h>
#include <stddef.h>

#include "loop.h"

static uint8_t conversation[LOOP_TEXT];
static uint64_t used;
static uint8_t text[LOOP_TEXT]; /* answers and results */

#define NOT_AN_ACTION (-2)

static bool add(const uint8_t *bytes, uint64_t length)
{
    if (length > LOOP_TEXT - used) {
        return false;
    }
    for (uint64_t i = 0; i < length; i++) {
        conversation[used++] = bytes[i];
    }
    return true;
}

static uint64_t length_of(const char *s)
{
    uint64_t n = 0;
    while (s[n] != '\0') {
        n++;
    }
    return n;
}

static bool add_string(const char *s)
{
    return add((const uint8_t *)s, length_of(s));
}

static bool is_space(uint8_t c)
{
    return c == ' ' || c == '\n' || c == '\r' || c == '\t';
}

struct line {
    uint64_t start, end;
};

/* The first line that is not blank. Models sometimes add more. */
static struct line first_line(uint64_t length)
{
    struct line l = {0, 0};

    while (l.start < length && is_space(text[l.start])) {
        l.start++;
    }
    l.end = l.start;
    while (l.end < length && text[l.end] != '\n') {
        l.end++;
    }
    while (l.end > l.start && is_space(text[l.end - 1])) {
        l.end--;
    }
    return l;
}

/* If the line starts with this word, step over it and the spaces that follow. */
static bool take_word(struct line *l, const char *word)
{
    uint64_t n = length_of(word);

    if (l->end - l->start < n) {
        return false;
    }
    for (uint64_t i = 0; i < n; i++) {
        if (text[l->start + i] != (uint8_t)word[i]) {
            return false;
        }
    }
    if (l->end - l->start > n && !is_space(text[l->start + n])) {
        return false;
    }
    l->start += n;
    while (l->start < l->end && is_space(text[l->start])) {
        l->start++;
    }
    return true;
}

/* Move the line to the front of `text`. Returns its length. */
static uint64_t keep(struct line l)
{
    for (uint64_t i = l.start; i < l.end; i++) {
        text[i - l.start] = text[i];
    }
    return l.end - l.start;
}

/* The action on the line, or -1 for a line that is not one that gives a result. */
static int64_t carry_out(struct line l, const struct loop_actions *actions)
{
    if (take_word(&l, "FETCH")) {
        return actions->fetch(text, keep(l));
    }
    if (take_word(&l, "WRITE")) {
        return actions->write(text, keep(l));
    }
    if (take_word(&l, "SEND")) {
        return actions->send(text, keep(l));
    }
    if (actions->email != NULL && take_word(&l, "EMAIL")) {
        return actions->email(text, keep(l));
    }
    if (take_word(&l, "READ")) {
        return actions->read(text, 0);
    }
    if (take_word(&l, "PRIVATE")) {
        return actions->private == NULL ? -1 : actions->private(text, 0);
    }
    return NOT_AN_ACTION;
}

/* Carry out the action, and add its result to the conversation. False if the
 * conversation is full. */
static bool add_result(struct line l, const struct loop_actions *actions)
{
    int64_t result = carry_out(l, actions);

    if (result == NOT_AN_ACTION) {
        return add_string("not an action. Reply with one of the actions, and nothing before it.");
    }
    if (result < 0) {
        return add_string("refused or failed");
    }
    return add_string("ok\n")
           && add(text, (uint64_t)result < LOOP_RESULT ? (uint64_t)result : LOOP_RESULT);
}

/* The model's answer, up to `length`, starts with PLAN. Adds what is wrong with it to
 * the conversation if it is not valid. */
static enum loop_result take_plan(struct line rest, uint64_t length,
                                  const struct loop_actions *actions)
{
    const char *error;

    if (actions->plan == NULL) {
        return add_string("refused or failed") ? LOOP_GO_ON : LOOP_TOO_LONG;
    }
    error = actions->plan(text + rest.start, length - rest.start);
    if (error == NULL) {
        return LOOP_PLANNED;
    }
    return add_string("not a valid plan: ") && add_string(error) ? LOOP_GO_ON : LOOP_TOO_LONG;
}

static enum loop_result take_step(const struct loop_actions *actions)
{
    int64_t answer;
    uint64_t length;
    uint64_t end;
    struct line l;
    struct line word;

    if (!add_string("\n\nNext action:\n")) {
        return LOOP_TOO_LONG;
    }
    for (uint64_t i = 0; i < used; i++) {
        text[i] = conversation[i];
    }
    answer = actions->ask(text, used);
    if (answer < 0) {
        return LOOP_NO_MODEL;
    }
    length = (uint64_t)answer < LOOP_TEXT ? (uint64_t)answer : LOOP_TEXT;
    l = first_line(length);
    word = l;
    /* A plan is the only action of more than one line. */
    bool plan = take_word(&word, "PLAN");
    end = plan ? length : l.end;
    if (!add(text + l.start, end - l.start) || !add_string("\nResult: ")) {
        return LOOP_TOO_LONG;
    }
    if (plan) {
        return take_plan(word, length, actions);
    }
    if (take_word(&word, "DONE")) {
        return LOOP_DONE;
    }
    return add_result(l, actions) ? LOOP_GO_ON : LOOP_TOO_LONG;
}

enum loop_result loop_run(const char *prompt, const struct loop_actions *actions)
{
    used = 0;
    if (!add_string(prompt)) {
        return LOOP_TOO_LONG;
    }
    for (uint32_t step = 0; step < LOOP_STEPS; step++) {
        enum loop_result result = take_step(actions);
        if (result != LOOP_GO_ON) {
            return result;
        }
    }
    return LOOP_TOO_MANY;
}
