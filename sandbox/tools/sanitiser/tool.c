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

#include <string.h>

#include <agentic/sanitiser.h>
#include <agentic/tool.h>

static uint32_t sent_count[AGENTIC_TOOL_CLIENTS];
static bool revoked[AGENTIC_TOOL_CLIENTS];

static void zero_bytes(volatile uint8_t *p, size_t n)
{
    for (size_t i = 0; i < n; i++) {
        p[i] = 0;
    }
}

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

static bool contains_bytes(const uint8_t *buf, size_t len, const char *needle, size_t nlen)
{
    if (nlen > len) {
        return false;
    }
    for (size_t i = 0; i <= len - nlen; i++) {
        bool match = true;
        for (size_t j = 0; j < nlen; j++) {
            if (buf[i + j] != (uint8_t)needle[j]) {
                match = false;
                break;
            }
        }
        if (match) {
            return true;
        }
    }
    return false;
}

static bool contains_ci(const uint8_t *buf, size_t len, const char *needle, size_t nlen)
{
    if (nlen > len) {
        return false;
    }
    for (size_t i = 0; i <= len - nlen; i++) {
        bool match = true;
        for (size_t j = 0; j < nlen; j++) {
            if (to_lower(buf[i + j]) != to_lower((uint8_t)needle[j])) {
                match = false;
                break;
            }
        }
        if (match) {
            return true;
        }
    }
    return false;
}

static bool has_aws_key(const uint8_t *buf, size_t len)
{
    if (len < 20) {
        return false;
    }
    for (size_t i = 0; i <= len - 20; i++) {
        if (buf[i] == 'A' && buf[i + 1] == 'K' && buf[i + 2] == 'I' && buf[i + 3] == 'A') {
            bool all_ok = true;
            for (size_t j = 4; j < 20; j++) {
                if (!is_upper_alnum(buf[i + j])) {
                    all_ok = false;
                    break;
                }
            }
            if (all_ok) {
                return true;
            }
        }
    }
    return false;
}

static bool text_allowed(const uint8_t *copy, size_t len)
{
    for (size_t i = 0; i < len; i++) {
        if (!is_printable_or_nl(copy[i])) {
            return false;
        }
    }
    if (has_aws_key(copy, len)
        || contains_bytes(copy, len, "sk-", 3)
        || contains_bytes(copy, len, "ghp_", 4)
        || contains_bytes(copy, len, "gho_", 4)
        || contains_bytes(copy, len, "-----BEGIN ", 11)
        || contains_ci(copy, len, "5ec4e7", 6)) {
        return false;
    }
    return true;
}

static void write_sink(const uint8_t *data, size_t len)
{
    struct agentic_sanitiser_sink *sink = (struct agentic_sanitiser_sink *)agentic_tool_sink();
    if (sink == NULL) {
        return;
    }
    for (size_t i = 0; i < len; i++) {
        sink->data[i] = data[i];
    }
    for (size_t i = len; i < AGENTIC_SANITISER_MAX_BYTES; i++) {
        sink->data[i] = 0;
    }
    sink->length = len;
    sink->count = sink->count + 1;
}

static void handle_send_text(uint64_t badge, uint64_t len, struct agentic_tool_reply *reply)
{
    uint8_t *buf = agentic_tool_buffer(badge >> AGENTIC_TOOL_BUF_SHIFT);
    uint8_t copy[AGENTIC_SANITISER_MAX_BYTES];

    if (len == 0 || len > AGENTIC_SANITISER_MAX_BYTES || buf == NULL) {
        reply->status = AGENTIC_TOOL_REFUSED;
        reply->value = 0;
        return;
    }
    /* Copy once from shared memory so the client cannot modify bytes after checks. */
    const volatile uint8_t *src = buf;
    for (size_t i = 0; i < len; i++) {
        copy[i] = src[i];
    }
    if (!text_allowed(copy, (size_t)len)) {
        zero_bytes(copy, (size_t)len);
        reply->status = AGENTIC_TOOL_REFUSED;
        reply->value = 0;
        return;
    }
    write_sink(copy, (size_t)len);
    sent_count[badge]++;
    zero_bytes(copy, (size_t)len);
    reply->status = AGENTIC_TOOL_OK;
    reply->length = len;
    reply->value = len;
}

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    uint64_t op = arg & ((1u << AGENTIC_SANITISER_OP_BITS) - 1u);
    uint64_t value = arg >> AGENTIC_SANITISER_OP_BITS;

    if (op == AGENTIC_SANITISER_REMAINING) {
        reply->status = AGENTIC_TOOL_OK;
        reply->value = (revoked[badge] || sent_count[badge] >= AGENTIC_SANITISER_MAX_MESSAGES)
                           ? 0
                           : AGENTIC_SANITISER_MAX_MESSAGES - sent_count[badge];
        return;
    }
    if (revoked[badge] || sent_count[badge] >= AGENTIC_SANITISER_MAX_MESSAGES) {
        reply->status = AGENTIC_TOOL_REFUSED;
        reply->value = 0;
        return;
    }
    if (op == AGENTIC_SANITISER_SEND && value <= AGENTIC_SANITISER_MAX_SAFE) {
        uint8_t byte = (uint8_t)value;
        sent_count[badge]++;
        write_sink(&byte, 1);
        reply->status = AGENTIC_TOOL_OK;
        reply->value = value;
    } else if (op == AGENTIC_SANITISER_SEND_TEXT) {
        handle_send_text(badge, value, reply);
    } else {
        reply->status = AGENTIC_TOOL_REFUSED;
        reply->value = 0;
    }
}

/* Close the badge's quota permanently on revocation clean-up. */
static bool close_badge(uint64_t badge)
{
    revoked[badge] = true;
    sent_count[badge] = AGENTIC_SANITISER_MAX_MESSAGES;
    return true;
}

const struct agentic_tool agentic_this_tool = {
    .name = "sanitiser",
    .handle = handle,
    .drain = close_badge,
    .abort = close_badge,
};
