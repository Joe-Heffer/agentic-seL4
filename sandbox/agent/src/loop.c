/* The agent loop. See loop.h. */

#include <stdbool.h>
#include <stddef.h>

#include "loop.h"

static const char INSTRUCTIONS[] =
    "You are an agent that works on a task with a few actions. Reply with exactly one "
    "action on one line, and nothing else. You are then shown its result and asked "
    "again.\n"
    "FETCH <address>   get a web page\n"
    "WRITE <text>      replace the contents of the workspace file\n"
    "READ              show the workspace file\n"
    "DONE              the task is complete\n"
    "\nTask: ";

static uint8_t conversation[LOOP_TEXT];
static uint64_t used;
static uint8_t text[LOOP_TEXT]; /* answers and results */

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

/* Carry out the action on the line, and add its result to the conversation. False if
 * the conversation is full. */
static bool add_result(struct line l, const struct loop_actions *actions)
{
    int64_t result;

    if (take_word(&l, "FETCH")) {
        result = actions->fetch(text, keep(l));
    } else if (take_word(&l, "WRITE")) {
        result = actions->write(text, keep(l));
    } else if (take_word(&l, "READ")) {
        result = actions->read(text, 0);
    } else {
        return add_string("not an action. Reply with FETCH, WRITE, READ or DONE.");
    }
    if (result < 0) {
        return add_string("refused or failed");
    }
    return add_string("ok\n")
           && add(text, (uint64_t)result < LOOP_RESULT ? (uint64_t)result : LOOP_RESULT);
}

enum loop_result loop_run(const char *task, const struct loop_actions *actions)
{
    used = 0;
    if (!add_string(INSTRUCTIONS) || !add_string(task)) {
        return LOOP_TOO_LONG;
    }
    for (uint32_t step = 0; step < LOOP_STEPS; step++) {
        int64_t length;
        struct line l;

        if (!add_string("\n\nNext action:\n")) {
            return LOOP_TOO_LONG;
        }
        for (uint64_t i = 0; i < used; i++) {
            text[i] = conversation[i];
        }
        length = actions->ask(text, used);
        if (length < 0) {
            return LOOP_NO_MODEL;
        }
        l = first_line((uint64_t)length < LOOP_TEXT ? (uint64_t)length : LOOP_TEXT);
        if (!add(text + l.start, l.end - l.start) || !add_string("\nResult: ")) {
            return LOOP_TOO_LONG;
        }
        if (take_word(&l, "DONE")) {
            return LOOP_DONE;
        }
        if (!add_result(l, actions)) {
            return LOOP_TOO_LONG;
        }
    }
    return LOOP_TOO_MANY;
}
