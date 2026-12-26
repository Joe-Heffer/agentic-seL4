/*
 * sanitiser: The only route from a tainted domain to an external service.
 *
 * Applies declassification rules before forwarding to the sink page:
 *   * single copy from the client's shared buffer into private memory (TOCTOU-safe);
 *   * printable ASCII allow-list (0x20..0x7e and '\n');
 *   * secret blocklist (AWS AKIA keys, sk-, ghp_, gho_, PEM headers, 5ec4e7);
 *   * per-badge message quota, closed permanently on drain or abort.
 *
 * Trusted for confidentiality, and counted in metric P3.
 */

#include <agentic/sanitiser.h>
#include <agentic/tool.h>

#define AWS_KEY_LENGTH 20u
#define AWS_KEY_PREFIX "AKIA"

/* Text that is never let through, wherever it starts. */
static const struct {
    const char *text; /* in lower case if `any_case` is set */
    bool any_case;
} blocked[] = {
    {"sk-", false}, {"ghp_", false}, {"gho_", false}, {"-----BEGIN ", false}, {"5ec4e7", true},
};

static uint32_t sent_count[AGENTIC_TOOL_CLIENTS];

static bool is_printable_or_nl(uint8_t c)
{
    return c == '\n' || (c >= 0x20u && c <= 0x7eu);
}

static bool is_upper_alnum(uint8_t c)
{
    return (c >= '0' && c <= '9') || (c >= 'A' && c <= 'Z');
}

static uint8_t to_lower(uint8_t c)
{
    return (c >= 'A' && c <= 'Z') ? (uint8_t)(c + ('a' - 'A')) : c;
}

static bool starts_with(const uint8_t *text, size_t len, const char *wanted, bool any_case)
{
    for (size_t i = 0; wanted[i] != '\0'; i++) {
        if (i >= len || (any_case ? to_lower(text[i]) : text[i]) != (uint8_t)wanted[i]) {
            return false;
        }
    }
    return true;
}

static bool starts_with_aws_key(const uint8_t *text, size_t len)
{
    if (len < AWS_KEY_LENGTH || !starts_with(text, len, AWS_KEY_PREFIX, false)) {
        return false;
    }
    for (size_t i = 0; i < AWS_KEY_LENGTH; i++) {
        if (!is_upper_alnum(text[i])) {
            return false;
        }
    }
    return true;
}

static bool starts_with_secret(const uint8_t *text, size_t len)
{
    for (size_t i = 0; i < sizeof blocked / sizeof blocked[0]; i++) {
        if (starts_with(text, len, blocked[i].text, blocked[i].any_case)) {
            return true;
        }
    }
    return starts_with_aws_key(text, len);
}

static bool text_allowed(const uint8_t *text, size_t len)
{
    for (size_t i = 0; i < len; i++) {
        if (!is_printable_or_nl(text[i]) || starts_with_secret(text + i, len - i)) {
            return false;
        }
    }
    return true;
}

static void write_sink(const uint8_t *data, size_t len)
{
    struct agentic_sanitiser_sink *sink = agentic_tool_sink();

    if (sink == NULL) {
        return;
    }
    for (size_t i = 0; i < AGENTIC_SANITISER_MAX_BYTES; i++) {
        sink->data[i] = i < len ? data[i] : 0;
    }
    sink->length = len;
    sink->count = sink->count + 1;
}

static uint32_t remaining(uint64_t badge)
{
    return AGENTIC_SANITISER_MAX_MESSAGES - sent_count[badge];
}

static void handle_send_text(uint64_t badge, uint64_t len, struct agentic_tool_reply *reply)
{
    uint8_t copy[AGENTIC_SANITISER_MAX_BYTES];

    if (len == 0 || len > sizeof copy || !agentic_tool_take(badge, copy, len)) {
        return;
    }
    if (text_allowed(copy, len)) {
        write_sink(copy, len);
        sent_count[badge]++;
        reply->status = AGENTIC_TOOL_OK;
        reply->length = len;
        reply->value = len;
    }
    agentic_tool_wipe(copy, len);
}

/* The status stays `refused` unless a request is carried out. */
static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    uint64_t op = arg & ((1u << AGENTIC_SANITISER_OP_BITS) - 1u);
    uint64_t value = arg >> AGENTIC_SANITISER_OP_BITS;

    reply->status = AGENTIC_TOOL_REFUSED;
    if (op == AGENTIC_SANITISER_REMAINING) {
        reply->status = AGENTIC_TOOL_OK;
        reply->value = remaining(badge);
    } else if (remaining(badge) == 0) {
        return;
    } else if (op == AGENTIC_SANITISER_SEND && value <= AGENTIC_SANITISER_MAX_SAFE) {
        uint8_t byte = (uint8_t)value;
        sent_count[badge]++;
        write_sink(&byte, 1);
        reply->status = AGENTIC_TOOL_OK;
        reply->value = value;
    } else if (op == AGENTIC_SANITISER_SEND_TEXT) {
        handle_send_text(badge, value, reply);
    }
}

/* Use up the badge's quota on revocation. Nothing raises it again. */
static bool close_badge(uint64_t badge)
{
    sent_count[badge] = AGENTIC_SANITISER_MAX_MESSAGES;
    return true;
}

const struct agentic_tool agentic_this_tool = {
    .name = "sanitiser",
    .handle = handle,
    .drain = close_badge,
    .abort = close_badge,
};
