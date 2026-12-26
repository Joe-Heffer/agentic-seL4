/*
 * A plan: what the agent does with a private file after it has lost the model. The model
 * writes it before the agent can read the file, and never sees what the file holds
 * (docs/spec/sandbox.md, "Planning before the taint"). It has no loops, so it always ends.
 *
 *   KEEP <field> <test> <value>   keep the lines that pass. The tests are = != < > has
 *   OR                            start another set of KEEPs. One set has to pass
 *   SORT <field> [DOWN]
 *   FIRST <number>                keep only so many lines
 *   MAP <field> <old> <new>       write <new> where that field is <old>
 *   SEND <text>                   last. {count}, {sum <field>} and {all <field>} are
 *                                 filled in from the lines kept
 *
 * Fields are numbered from 1 and separated by '|'. Two whole numbers compare as numbers,
 * anything else as text, which is right for dates written year first.
 *
 * Nothing trusts this code. A plan can send any field, and it is the sanitiser that
 * decides what leaves. No seL4 calls, so that host tests can cover it.
 */

#ifndef PLAN_H
#define PLAN_H

#include <stdbool.h>
#include <stdint.h>

#define PLAN_TEXT 1024u
#define PLAN_STEPS 16u  /* KEEPs and ORs together, and MAPs */
#define PLAN_LINES 64u  /* of the file */
#define PLAN_FIELDS 8u  /* of a line */

struct plan_text {
    const uint8_t *at;
    uint32_t length;
};

struct plan_step {
    uint32_t field; /* from 1. 0 in a KEEP stands for OR */
    uint32_t test;
    struct plan_text a, b;
};

struct plan {
    uint8_t text[PLAN_TEXT]; /* the rest points into this */
    struct plan_step keeps[PLAN_STEPS], maps[PLAN_STEPS];
    uint32_t keep_count, map_count;
    uint32_t sort; /* a field, or 0 */
    bool down;
    uint32_t first; /* a number of lines, or 0 for all */
    struct plan_text send;
};

/* NULL if the plan is valid, or else what is wrong with it, for the model. */
const char *plan_parse(struct plan *p, const uint8_t *text, uint64_t length);

/* Carry it out on a file. Returns the length of the message in `out`, or -1 if it does
 * not fit or the file has too many lines. */
int64_t plan_run(const struct plan *p, const uint8_t *file, uint64_t length, uint8_t *out,
                 uint32_t capacity);

#endif /* PLAN_H */
