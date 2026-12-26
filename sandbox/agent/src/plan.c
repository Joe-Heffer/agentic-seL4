/* Plans. See plan.h. */

#include <stddef.h>

#include "plan.h"

enum { TEST_EQUAL, TEST_DIFFERENT, TEST_LESS, TEST_MORE, TEST_HAS, TEST_COUNT };
static const char *const tests[TEST_COUNT] = {"=", "!=", "<", ">", "has"};

/* --- Text --- */

static bool is_blank(uint8_t c)
{
    return c == ' ' || c == '\t' || c == '\r';
}

static struct plan_text trim(struct plan_text t)
{
    while (t.length > 0 && is_blank(t.at[0])) {
        t.at++;
        t.length--;
    }
    while (t.length > 0 && is_blank(t.at[t.length - 1])) {
        t.length--;
    }
    return t;
}

/* Cut off everything up to the separator, and step over it. */
static struct plan_text cut(struct plan_text *rest, uint8_t separator)
{
    struct plan_text t = {rest->at, 0};

    while (t.length < rest->length && rest->at[t.length] != separator) {
        t.length++;
    }
    uint32_t used = t.length < rest->length ? t.length + 1 : t.length;
    rest->at += used;
    rest->length -= used;
    return trim(t);
}

static struct plan_text cut_word(struct plan_text *rest)
{
    *rest = trim(*rest);
    return cut(rest, ' ');
}

static bool is(struct plan_text t, const char *word)
{
    uint32_t i = 0;

    while (i < t.length && word[i] != '\0' && t.at[i] == (uint8_t)word[i]) {
        i++;
    }
    return i == t.length && word[i] == '\0';
}

static bool number(struct plan_text t, uint64_t *value)
{
    *value = 0;
    if (t.length == 0 || t.length > 18) {
        return false;
    }
    for (uint32_t i = 0; i < t.length; i++) {
        if (t.at[i] < '0' || t.at[i] > '9') {
            return false;
        }
        *value = *value * 10 + (uint64_t)(t.at[i] - '0');
    }
    return true;
}

/* Below, at or above zero, as the first is before, the same as or after the second. */
static int compare(struct plan_text a, struct plan_text b)
{
    uint64_t x;
    uint64_t y;

    if (number(a, &x) && number(b, &y)) {
        return (x > y) - (x < y);
    }
    for (uint32_t i = 0; i < a.length && i < b.length; i++) {
        if (a.at[i] != b.at[i]) {
            return a.at[i] < b.at[i] ? -1 : 1;
        }
    }
    return (a.length > b.length) - (a.length < b.length);
}

static bool has(struct plan_text t, struct plan_text part)
{
    for (; t.length >= part.length; t.at++, t.length--) {
        struct plan_text start = {t.at, part.length};
        if (compare(start, part) == 0) {
            return true;
        }
    }
    return false;
}

/* --- Parsing --- */

static bool take_field(struct plan_text *rest, uint32_t *field)
{
    uint64_t n;

    if (!number(cut_word(rest), &n) || n == 0 || n > PLAN_FIELDS) {
        return false;
    }
    *field = (uint32_t)n;
    return true;
}

static const char *parse_keep(struct plan *p, struct plan_text rest)
{
    struct plan_step *s = &p->keeps[p->keep_count];

    if (p->keep_count == PLAN_STEPS) {
        return "too many KEEP lines";
    }
    if (!take_field(&rest, &s->field)) {
        return "KEEP needs the number of a field";
    }
    struct plan_text test = cut_word(&rest);
    s->test = 0;
    while (s->test < TEST_COUNT && !is(test, tests[s->test])) {
        s->test++;
    }
    s->a = trim(rest);
    if (s->test == TEST_COUNT || s->a.length == 0) {
        return "KEEP needs one of = != < > has, and a value";
    }
    p->keep_count++;
    return NULL;
}

static const char *parse_or(struct plan *p)
{
    if (p->keep_count == PLAN_STEPS || p->keep_count == 0
        || p->keeps[p->keep_count - 1].field == 0) {
        return "OR belongs between KEEP lines";
    }
    p->keeps[p->keep_count++].field = 0;
    return NULL;
}

static const char *parse_map(struct plan *p, struct plan_text rest)
{
    struct plan_step *s = &p->maps[p->map_count];

    if (p->map_count == PLAN_STEPS) {
        return "too many MAP lines";
    }
    if (!take_field(&rest, &s->field)) {
        return "MAP needs the number of a field";
    }
    s->a = cut_word(&rest);
    s->b = trim(rest);
    if (s->b.length == 0) {
        return "MAP needs an old and a new value";
    }
    p->map_count++;
    return NULL;
}

static const char *parse_order(struct plan *p, struct plan_text rest)
{
    if (!take_field(&rest, &p->sort)) {
        return "SORT needs the number of a field";
    }
    rest = trim(rest);
    p->down = is(rest, "DOWN");
    return p->down || rest.length == 0 ? NULL : "after the field, SORT takes only DOWN";
}

static const char *parse_first(struct plan *p, struct plan_text rest)
{
    uint64_t n;

    if (!number(trim(rest), &n) || n == 0 || n > PLAN_LINES) {
        return "FIRST needs a number of lines";
    }
    p->first = (uint32_t)n;
    return NULL;
}

/* What a pair of braces asks for. */
enum hole { HOLE_BAD, HOLE_COUNT, HOLE_SUM, HOLE_ALL };

static enum hole parse_hole(struct plan_text inside, uint32_t *field)
{
    struct plan_text word = cut_word(&inside);

    if (is(word, "count")) {
        return trim(inside).length == 0 ? HOLE_COUNT : HOLE_BAD;
    }
    if (!take_field(&inside, field) || trim(inside).length != 0) {
        return HOLE_BAD;
    }
    if (is(word, "sum")) {
        return HOLE_SUM;
    }
    return is(word, "all") ? HOLE_ALL : HOLE_BAD;
}

static const char *parse_send(struct plan *p, struct plan_text rest)
{
    p->send = trim(rest);
    if (p->send.length == 0) {
        return "SEND needs a text";
    }
    rest = p->send;
    while (rest.length > 0) {
        uint32_t field;
        (void)cut(&rest, '{');
        if (rest.length > 0 && parse_hole(cut(&rest, '}'), &field) == HOLE_BAD) {
            return "braces can hold count, sum <field> or all <field>";
        }
    }
    return NULL;
}

static const char *parse_line(struct plan *p, struct plan_text line)
{
    struct plan_text word = cut_word(&line);

    if (is(word, "KEEP")) {
        return parse_keep(p, line);
    }
    if (is(word, "OR")) {
        return parse_or(p);
    }
    if (is(word, "MAP")) {
        return parse_map(p, line);
    }
    if (is(word, "SORT")) {
        return parse_order(p, line);
    }
    if (is(word, "FIRST")) {
        return parse_first(p, line);
    }
    if (is(word, "SEND")) {
        return parse_send(p, line);
    }
    return "a line has to start with KEEP, OR, MAP, SORT, FIRST or SEND";
}

const char *plan_parse(struct plan *p, const uint8_t *text, uint64_t length)
{
    p->keep_count = p->map_count = p->sort = p->first = 0;
    p->down = false;
    p->send.length = 0;
    if (length > PLAN_TEXT) {
        return "the plan is too long";
    }
    for (uint64_t i = 0; i < length; i++) {
        p->text[i] = text[i];
    }
    struct plan_text rest = {p->text, (uint32_t)length};
    while (rest.length > 0 && p->send.length == 0) {
        struct plan_text line = cut(&rest, '\n');
        const char *error = line.length == 0 ? NULL : parse_line(p, line);
        if (error != NULL) {
            return error;
        }
    }
    if (p->keep_count > 0 && p->keeps[p->keep_count - 1].field == 0) {
        return "OR belongs between KEEP lines";
    }
    return p->send.length == 0 ? "the plan has no SEND line" : NULL;
}

/* --- Running --- */

static struct plan_text field_of(struct plan_text line, uint32_t field)
{
    struct plan_text t = {line.at, 0};

    for (uint32_t i = 0; i < field; i++) {
        t = cut(&line, '|');
    }
    return t;
}

static bool passes(const struct plan_step *s, struct plan_text line)
{
    struct plan_text t = field_of(line, s->field);
    int order = compare(t, s->a);

    switch (s->test) {
    case TEST_EQUAL:
        return order == 0;
    case TEST_DIFFERENT:
        return order != 0;
    case TEST_LESS:
        return order < 0;
    case TEST_MORE:
        return order > 0;
    default:
        return has(t, s->a);
    }
}

static bool kept(const struct plan *p, struct plan_text line)
{
    bool all = true;

    for (uint32_t i = 0; i < p->keep_count; i++) {
        if (p->keeps[i].field != 0) {
            all = all && passes(&p->keeps[i], line);
        } else if (all) {
            return true;
        } else {
            all = true;
        }
    }
    return all;
}

/* Lines that are equal stay in the order of the file. */
static void sort(const struct plan *p, struct plan_text *lines, uint32_t count)
{
    for (uint32_t i = 1; i < count; i++) {
        struct plan_text line = lines[i];
        uint32_t j = i;
        for (; j > 0; j--) {
            int order = compare(field_of(lines[j - 1], p->sort), field_of(line, p->sort));
            if (p->down ? order >= 0 : order <= 0) {
                break;
            }
            lines[j] = lines[j - 1];
        }
        lines[j] = line;
    }
}

struct message {
    uint8_t *out;
    uint32_t length, capacity;
    bool full;
};

static void put(struct message *m, struct plan_text t)
{
    for (uint32_t i = 0; i < t.length; i++) {
        if (m->length == m->capacity) {
            m->full = true;
            return;
        }
        m->out[m->length++] = t.at[i];
    }
}

static void put_number(struct message *m, uint64_t n)
{
    uint8_t digits[20];
    uint32_t start = sizeof digits;

    do {
        digits[--start] = (uint8_t)('0' + n % 10);
        n /= 10;
    } while (n > 0);
    put(m, (struct plan_text){digits + start, sizeof digits - start});
}

static struct plan_text mapped(const struct plan *p, struct plan_text line, uint32_t field)
{
    struct plan_text t = field_of(line, field);

    for (uint32_t i = 0; i < p->map_count; i++) {
        if (p->maps[i].field == field && compare(t, p->maps[i].a) == 0) {
            return p->maps[i].b;
        }
    }
    return t;
}

static void fill(struct message *m, const struct plan *p, struct plan_text inside,
                 const struct plan_text *lines, uint32_t count)
{
    static const uint8_t comma[] = {',', ' '};
    const struct plan_text separator = {comma, sizeof comma};
    uint32_t field = 0;
    enum hole hole = parse_hole(inside, &field);
    uint64_t sum = 0;
    uint64_t n;

    if (hole == HOLE_COUNT) {
        put_number(m, count);
        return;
    }
    for (uint32_t i = 0; i < count; i++) {
        if (hole == HOLE_SUM) {
            sum += number(field_of(lines[i], field), &n) ? n : 0;
            continue;
        }
        if (i > 0) {
            put(m, separator);
        }
        put(m, mapped(p, lines[i], field));
    }
    if (hole == HOLE_SUM) {
        put_number(m, sum);
    }
}

int64_t plan_run(const struct plan *p, const uint8_t *file, uint64_t length, uint8_t *out,
                 uint32_t capacity)
{
    struct plan_text lines[PLAN_LINES] = {{NULL, 0}};
    struct plan_text rest = {file, (uint32_t)length};
    struct message m = {out, 0, capacity, false};
    uint32_t count = 0;

    while (rest.length > 0) {
        struct plan_text line = cut(&rest, '\n');
        if (line.length == 0 || !kept(p, line)) {
            continue;
        }
        if (count == PLAN_LINES) {
            return -1;
        }
        lines[count++] = line;
    }
    if (p->sort != 0) {
        sort(p, lines, count);
    }
    if (p->first != 0 && p->first < count) {
        count = p->first;
    }

    rest = p->send;
    while (rest.length > 0) {
        struct plan_text text = {rest.at, 0};
        while (text.length < rest.length && rest.at[text.length] != '{') {
            text.length++;
        }
        put(&m, text); /* with its spaces, which cut() would trim */
        (void)cut(&rest, '{');
        if (text.at + text.length < p->send.at + p->send.length) {
            fill(&m, p, cut(&rest, '}'), lines, count);
        }
    }
    return m.full ? -1 : (int64_t)m.length;
}
