/*
 * email: Outbound messages, sent through the network domain.
 *
 * The argument of a request is the length of the message in the client's buffer:
 *
 *   To: <one address>
 *   Subject: <text>        (this line may be left out)
 *
 *   <text>
 *
 * There are no other headers, so a client cannot add a hidden recipient or give itself
 * another sender. The gateway sets the sender. Untrusted, and an external sink.
 */

#include <agentic/link.h>
#include <agentic/tool.h>

#define MAX_ADDRESS 254u /* RFC 5321, without the angle brackets */

struct message {
    const volatile uint8_t *data;
    uint64_t length;
    uint64_t at; /* how far it has been read */
};

/* Step over this text, if it comes next. */
static bool take_text(struct message *m, const char *text)
{
    uint64_t n = 0;

    while (text[n] != '\0') {
        if (n >= m->length - m->at || m->data[m->at + n] != (uint8_t)text[n]) {
            return false;
        }
        n++;
    }
    m->at += n;
    return true;
}

static bool in_address(uint8_t c)
{
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '.'
           || c == '-' || c == '_' || c == '+';
}

/* The name or the domain of an address. False if it is empty. */
static bool take_part(struct message *m)
{
    uint64_t start = m->at;

    while (m->at < m->length && in_address(m->data[m->at])) {
        m->at++;
    }
    return m->at > start;
}

/* One address, without a space or a comma that could start another. */
static bool take_address(struct message *m)
{
    uint64_t start = m->at;

    return take_part(m) && take_text(m, "@") && take_part(m) && m->at - start <= MAX_ADDRESS;
}

/* The rest of a line. False if it has a control character, or no end. */
static bool take_line(struct message *m)
{
    while (m->at < m->length && m->data[m->at] >= ' ' && m->data[m->at] != 0x7f) {
        m->at++;
    }
    return take_text(m, "\n");
}

/* The text, which can be in any language: bytes above 0x7f pass. */
static bool take_body(struct message *m)
{
    uint64_t start = m->at;

    for (; m->at < m->length; m->at++) {
        uint8_t c = m->data[m->at];
        if ((c < ' ' && c != '\n' && c != '\t') || c == 0x7f) {
            return false;
        }
    }
    return m->at > start;
}

static bool accept(const volatile uint8_t *data, uint64_t length)
{
    struct message m = {data, length, 0};

    if (!take_text(&m, "To: ") || !take_address(&m) || !take_text(&m, "\n")) {
        return false;
    }
    if (take_text(&m, "Subject: ") && !take_line(&m)) {
        return false;
    }
    return take_text(&m, "\n") && take_body(&m);
}

static void handle(uint64_t badge, uint64_t arg, struct agentic_tool_reply *reply)
{
    agentic_remote_start(badge, arg, accept, reply);
}

const struct agentic_tool agentic_this_tool = {
    .name = "email",
    .handle = handle,
    .drain = agentic_remote_drain,
    .abort = agentic_remote_abort,
    .wake = agentic_remote_wake,
};
