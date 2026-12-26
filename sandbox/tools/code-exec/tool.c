/*
 * code-exec: Runs code that the agent wrote.
 *
 * Self-contained, zero-allocation C11 bounded imperative interpreter with 26
 * signed 64-bit variables (a..z), integer literals, unary -/!, binary
 * + - * / % == != < <= > >=, parentheses, assignments, if/else, and while.
 * A semicolon or a newline ends a statement.
 * Fresh state per execution; bounded nesting depth and step fuel.
 *
 * Untrusted. Its domain holds no capabilities beyond its endpoint, reply CNode,
 * mailbox, and per-client buffers.
 */

#include <limits.h>

#include <agentic/code_exec.h>
#include <agentic/tool.h>

#define MAX_DEPTH 16u
#define MAX_HELD_EXEC 4u
#define RESULT_BYTES 32u /* of the buffer, with zeros after the result */

enum exec_err {
    EXEC_OK = 0,
    EXEC_REFUSED = 1, /* syntax error, nesting limit, or fuel exhausted */
    EXEC_FAILED = 2,  /* runtime arithmetic error (div/mod by zero, INT64_MIN/-1) */
};

struct parser {
    const uint8_t *code;
    size_t len;
    size_t pos;
    uint32_t fuel;
    uint32_t depth;
    int64_t vars[26];
    int64_t last;
    enum exec_err err;
};

struct held_exec {
    bool active;
    uint64_t badge;
    size_t len;
    uint8_t code[AGENTIC_EXEC_MAX_CODE];
};

static struct held_exec held_pool[MAX_HELD_EXEC];

static bool fail_exec(struct parser *p, enum exec_err err)
{
    if (p->err == EXEC_OK) {
        p->err = err;
    }
    return false;
}

static bool tick(struct parser *p)
{
    if (p->err != EXEC_OK) {
        return false;
    }
    if (p->fuel == 0) {
        return fail_exec(p, EXEC_REFUSED);
    }
    p->fuel--;
    return true;
}

static bool is_alpha(uint8_t c)
{
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
}

static bool is_digit(uint8_t c)
{
    return c >= '0' && c <= '9';
}

static void skip_spaces(struct parser *p, bool newlines)
{
    while (p->pos < p->len) {
        uint8_t c = p->code[p->pos];
        if (c != ' ' && c != '\t' && c != '\r' && !(newlines && c == '\n')) {
            return;
        }
        p->pos++;
    }
}

static void skip_ws(struct parser *p)
{
    skip_spaces(p, true);
}

/* Horizontal space only, where a newline would end the statement. */
static void skip_hws(struct parser *p)
{
    skip_spaces(p, false);
}

static bool match_char(struct parser *p, uint8_t ch)
{
    skip_ws(p);
    if (p->pos < p->len && p->code[p->pos] == ch) {
        p->pos++;
        return true;
    }
    return false;
}

/* Leaves the position alone if the keyword is not there, because the newline before
 * it can be what ends the statement. */
static bool match_kw(struct parser *p, const char *kw, size_t kwlen)
{
    size_t saved = p->pos;

    skip_ws(p);
    size_t end = p->pos + kwlen;
    bool found = end <= p->len;
    for (size_t i = 0; found && i < kwlen; i++) {
        found = p->code[p->pos + i] == (uint8_t)kw[i];
    }
    if (found && end < p->len && (is_alpha(p->code[end]) || is_digit(p->code[end]))) {
        found = false;
    }
    p->pos = found ? end : saved;
    return found;
}

static bool match_ident(struct parser *p, size_t *idx)
{
    skip_ws(p);
    if (p->pos >= p->len) {
        return false;
    }
    uint8_t c = p->code[p->pos];
    if (c < 'a' || c > 'z') {
        return false;
    }
    if (p->pos + 1 < p->len && (is_alpha(p->code[p->pos + 1]) || is_digit(p->code[p->pos + 1]))) {
        return false;
    }
    *idx = (size_t)(c - 'a');
    p->pos++;
    return true;
}

static bool parse_expr(struct parser *p, int64_t *out);
static bool parse_stmt_list(struct parser *p, bool stop_brace);

static bool parse_primary(struct parser *p, int64_t *out)
{
    size_t idx = 0;

    if (!tick(p)) {
        return false;
    }
    skip_ws(p);
    if (p->pos >= p->len) {
        return fail_exec(p, EXEC_REFUSED);
    }
    if (p->code[p->pos] == '(') {
        if (p->depth >= MAX_DEPTH) {
            return fail_exec(p, EXEC_REFUSED);
        }
        p->pos++;
        p->depth++;
        bool ok = parse_expr(p, out) && match_char(p, ')');
        p->depth--;
        return ok ? true : fail_exec(p, EXEC_REFUSED);
    }
    if (is_digit(p->code[p->pos])) {
        uint64_t val = 0;
        while (p->pos < p->len && is_digit(p->code[p->pos])) {
            uint64_t digit = (uint64_t)(p->code[p->pos] - '0');
            if (val > ((uint64_t)INT64_MAX - digit) / 10u) {
                return fail_exec(p, EXEC_REFUSED);
            }
            val = val * 10u + digit;
            p->pos++;
        }
        *out = (int64_t)val;
        return true;
    }
    if (match_ident(p, &idx)) {
        *out = p->vars[idx];
        return true;
    }
    return fail_exec(p, EXEC_REFUSED);
}

static bool parse_unary(struct parser *p, int64_t *out)
{
    if (!tick(p)) {
        return false;
    }
    skip_ws(p);
    if (p->pos < p->len && (p->code[p->pos] == '-' || p->code[p->pos] == '!')) {
        if (p->depth >= MAX_DEPTH) {
            return fail_exec(p, EXEC_REFUSED);
        }
        uint8_t op = p->code[p->pos++];
        int64_t val = 0;
        p->depth++;
        bool ok = parse_unary(p, &val);
        p->depth--;
        if (!ok) {
            return false;
        }
        if (op == '-') {
            *out = (int64_t)(0u - (uint64_t)val);
        } else {
            *out = val == 0 ? 1 : 0;
        }
        return true;
    }
    return parse_primary(p, out);
}

/* Take the next character if it is one of these operators, or return 0. */
static uint8_t match_operator(struct parser *p, const char *operators)
{
    skip_hws(p);
    if (p->pos >= p->len) {
        return 0;
    }
    for (size_t i = 0; operators[i] != '\0'; i++) {
        if (p->code[p->pos] == (uint8_t)operators[i]) {
            p->pos++;
            return (uint8_t)operators[i];
        }
    }
    return 0;
}

static bool parse_mul(struct parser *p, int64_t *out)
{
    int64_t left = 0;
    int64_t right = 0;

    if (!parse_unary(p, &left)) {
        return false;
    }
    for (uint8_t op = match_operator(p, "*/%"); op != 0; op = match_operator(p, "*/%")) {
        if (!tick(p) || !parse_unary(p, &right)) {
            return false;
        }
        if (op == '*') {
            left = (int64_t)((uint64_t)left * (uint64_t)right);
        } else if (right == 0 || (left == INT64_MIN && right == -1)) {
            return fail_exec(p, EXEC_FAILED);
        } else {
            left = op == '/' ? left / right : left % right;
        }
    }
    *out = left;
    return true;
}

static bool parse_add(struct parser *p, int64_t *out)
{
    int64_t left = 0;
    int64_t right = 0;

    if (!parse_mul(p, &left)) {
        return false;
    }
    for (uint8_t op = match_operator(p, "+-"); op != 0; op = match_operator(p, "+-")) {
        if (!tick(p) || !parse_mul(p, &right)) {
            return false;
        }
        if (op == '+') {
            left = (int64_t)((uint64_t)left + (uint64_t)right);
        } else {
            left = (int64_t)((uint64_t)left - (uint64_t)right);
        }
    }
    *out = left;
    return true;
}

enum comparison { NONE, EQUAL, NOT_EQUAL, LESS, LESS_OR_EQUAL, GREATER, GREATER_OR_EQUAL };

/* Take the next comparison operator, if there is one. */
static enum comparison match_comparison(struct parser *p)
{
    skip_hws(p);
    if (p->pos >= p->len) {
        return NONE;
    }
    uint8_t first = p->code[p->pos];
    bool equals = p->pos + 1 < p->len && p->code[p->pos + 1] == '=';
    enum comparison found = NONE;

    if (first == '<') {
        found = equals ? LESS_OR_EQUAL : LESS;
    } else if (first == '>') {
        found = equals ? GREATER_OR_EQUAL : GREATER;
    } else if (first == '=' && equals) {
        found = EQUAL;
    } else if (first == '!' && equals) {
        found = NOT_EQUAL;
    }
    if (found != NONE) {
        p->pos += equals ? 2 : 1;
    }
    return found;
}

static bool compare(enum comparison op, int64_t left, int64_t right)
{
    switch (op) {
    case EQUAL:
        return left == right;
    case NOT_EQUAL:
        return left != right;
    case LESS:
        return left < right;
    case LESS_OR_EQUAL:
        return left <= right;
    case GREATER:
        return left > right;
    case GREATER_OR_EQUAL:
        return left >= right;
    case NONE:
        break;
    }
    return false;
}

static bool parse_cmp(struct parser *p, int64_t *out)
{
    int64_t left = 0;
    int64_t right = 0;

    if (!parse_add(p, &left)) {
        return false;
    }
    for (enum comparison op = match_comparison(p); op != NONE; op = match_comparison(p)) {
        if (!tick(p) || !parse_add(p, &right)) {
            return false;
        }
        left = compare(op, left, right);
    }
    *out = left;
    return true;
}

static bool parse_expr(struct parser *p, int64_t *out)
{
    return parse_cmp(p, out);
}

static bool skip_block(struct parser *p)
{
    if (!match_char(p, '{')) {
        return fail_exec(p, EXEC_REFUSED);
    }
    uint32_t nest = 1;
    while (p->pos < p->len && nest > 0) {
        if (!tick(p)) {
            return false;
        }
        uint8_t c = p->code[p->pos++];
        if (c == '{') {
            nest++;
            if (p->depth + nest > MAX_DEPTH) {
                return fail_exec(p, EXEC_REFUSED);
            }
        } else if (c == '}') {
            nest--;
        }
    }
    return nest == 0 ? true : fail_exec(p, EXEC_REFUSED);
}

static bool run_block(struct parser *p)
{
    if (p->depth >= MAX_DEPTH || !match_char(p, '{')) {
        return fail_exec(p, EXEC_REFUSED);
    }
    p->depth++;
    bool ok = parse_stmt_list(p, true) && match_char(p, '}');
    p->depth--;
    return ok;
}

static bool parse_if(struct parser *p)
{
    int64_t cond = 0;
    if (!match_char(p, '(') || !parse_expr(p, &cond) || !match_char(p, ')')) {
        return fail_exec(p, EXEC_REFUSED);
    }
    if (cond != 0) {
        if (!run_block(p)) {
            return false;
        }
        if (match_kw(p, "else", 4)) {
            return skip_block(p);
        }
    } else {
        if (!skip_block(p)) {
            return false;
        }
        if (match_kw(p, "else", 4)) {
            return run_block(p);
        }
    }
    return true;
}

static bool parse_while(struct parser *p)
{
    size_t cond_pos;

    if (!match_char(p, '(')) {
        return fail_exec(p, EXEC_REFUSED);
    }
    cond_pos = p->pos;
    for (;;) {
        int64_t cond = 0;
        if (!tick(p)) {
            return false;
        }
        p->pos = cond_pos;
        if (!parse_expr(p, &cond) || !match_char(p, ')')) {
            return fail_exec(p, EXEC_REFUSED);
        }
        if (cond == 0) {
            return skip_block(p);
        }
        if (!run_block(p)) {
            return false;
        }
    }
}

static bool parse_stmt(struct parser *p)
{
    if (!tick(p)) {
        return false;
    }
    if (match_kw(p, "if", 2)) {
        return parse_if(p);
    }
    if (match_kw(p, "while", 5)) {
        return parse_while(p);
    }
    size_t saved = p->pos;
    size_t idx = 0;
    if (match_ident(p, &idx)) {
        skip_ws(p);
        if (p->pos < p->len && p->code[p->pos] == '='
            && (p->pos + 1 >= p->len || p->code[p->pos + 1] != '=')) {
            p->pos++;
            int64_t val = 0;
            if (!parse_expr(p, &val)) {
                return false;
            }
            p->vars[idx] = val;
            p->last = val;
            return true;
        }
    }
    p->pos = saved;
    int64_t val = 0;
    if (!parse_expr(p, &val)) {
        return false;
    }
    p->last = val;
    return true;
}

static bool consume_seps(struct parser *p)
{
    bool saw = false;
    for (;;) {
        skip_hws(p);
        if (p->pos < p->len && (p->code[p->pos] == ';' || p->code[p->pos] == '\n')) {
            p->pos++;
            saw = true;
        } else {
            break;
        }
    }
    return saw;
}

static bool parse_stmt_list(struct parser *p, bool stop_brace)
{
    (void)consume_seps(p);
    for (;;) {
        skip_hws(p);
        if (p->pos >= p->len) {
            return true;
        }
        if (stop_brace && p->code[p->pos] == '}') {
            return true;
        }
        if (!parse_stmt(p)) {
            return false;
        }
        bool saw_sep = consume_seps(p);
        skip_hws(p);
        if (p->pos >= p->len || (stop_brace && p->code[p->pos] == '}')) {
            return true;
        }
        if (!saw_sep) {
            return fail_exec(p, EXEC_REFUSED);
        }
    }
}

static size_t format_i64(int64_t val, uint8_t *out)
{
    uint8_t tmp[24];
    size_t n = 0;
    size_t len = 0;
    uint64_t mag;

    if (val < 0) {
        out[len++] = '-';
        mag = 0u - (uint64_t)val;
    } else {
        mag = (uint64_t)val;
    }
    if (mag == 0) {
        out[len++] = '0';
        return len;
    }
    while (mag > 0) {
        tmp[n++] = (uint8_t)('0' + (mag % 10u));
        mag /= 10u;
    }
    while (n > 0) {
        out[len++] = tmp[--n];
    }
    return len;
}

static struct agentic_tool_reply eval_and_write(uint64_t badge, const uint8_t *code, size_t len)
{
    struct parser p = {.code = code, .len = len, .fuel = AGENTIC_EXEC_MAX_STEPS};
    struct agentic_tool_reply r = {AGENTIC_TOOL_REFUSED, 0, 0, 0};
    uint8_t text[RESULT_BYTES];

    if (!parse_stmt_list(&p, false) || p.pos != p.len) {
        r.status = p.err == EXEC_FAILED ? AGENTIC_TOOL_FAILED : AGENTIC_TOOL_REFUSED;
        return r;
    }
    size_t text_len = format_i64(p.last, text);
    if (agentic_tool_put(badge, text, text_len, sizeof text)) {
        r.status = AGENTIC_TOOL_OK;
        r.length = text_len;
        r.value = (uint64_t)p.last;
    }
    return r;
}

static void release(struct held_exec *h)
{
    agentic_tool_wipe(h->code, h->len);
    h->len = 0;
    h->badge = 0;
    h->active = false;
}

static void handle_run(uint64_t badge, uint64_t len, struct agentic_tool_reply *reply)
{
    uint8_t code[AGENTIC_EXEC_MAX_CODE];

    if (agentic_tool_take(badge, code, len)) {
        *reply = eval_and_write(badge, code, len);
        agentic_tool_wipe(code, len);
    }
}

static void handle_run_wait(uint64_t badge, uint64_t len, struct agentic_tool_reply *reply)
{
    if (!agentic_tool_has_buffer(badge)) {
        return;
    }
    reply->status = AGENTIC_TOOL_FAILED; /* unless there is room to hold it */
    for (size_t i = 0; i < MAX_HELD_EXEC; i++) {
        struct held_exec *h = &held_pool[i];
        if (!h->active && agentic_tool_take(badge, h->code, len)) {
            h->badge = badge;
            h->len = len;
            h->active = true;
            reply->status = AGENTIC_TOOL_HELD;
            return;
        }
    }
}

static void handle_step(struct agentic_tool_reply *reply)
{
    uint64_t executed = 0;

    for (size_t i = 0; i < MAX_HELD_EXEC; i++) {
        struct held_exec *h = &held_pool[i];
        if (!h->active) {
            continue;
        }
        if (agentic_tool_holds(h->badge)) {
            agentic_tool_answer(h->badge, eval_and_write(h->badge, h->code, h->len));
            executed++;
        }
        release(h);
    }
    reply->status = AGENTIC_TOOL_OK;
    reply->value = executed;
}

static void handle_waiting(struct agentic_tool_reply *reply)
{
    reply->status = AGENTIC_TOOL_OK;
    for (size_t i = 0; i < MAX_HELD_EXEC; i++) {
        reply->value += held_pool[i].active;
    }
}

/* The status stays `refused` unless a request is carried out. */
static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    uint64_t op = arg & ((1u << AGENTIC_EXEC_OP_BITS) - 1u);
    uint64_t len = arg >> AGENTIC_EXEC_OP_BITS;
    bool valid_length = len != 0 && len <= AGENTIC_EXEC_MAX_CODE;

    reply->status = AGENTIC_TOOL_REFUSED;
    if (op == AGENTIC_EXEC_RUN && valid_length) {
        handle_run(badge, len, reply);
    } else if (op == AGENTIC_EXEC_RUN_WAIT && valid_length) {
        handle_run_wait(badge, len, reply);
    } else if (op == AGENTIC_EXEC_STEP) {
        handle_step(reply);
    } else if (op == AGENTIC_EXEC_WAITING) {
        handle_waiting(reply);
    }
}

static bool drain(uint64_t badge)
{
    (void)badge;
    return true;
}

static bool abort_client(uint64_t badge)
{
    for (size_t i = 0; i < MAX_HELD_EXEC; i++) {
        if (held_pool[i].active && held_pool[i].badge == badge) {
            release(&held_pool[i]);
        }
    }
    return true;
}

const struct agentic_tool agentic_this_tool = {
    .name = "code-exec",
    .handle = handle,
    .drain = drain,
    .abort = abort_client,
};
