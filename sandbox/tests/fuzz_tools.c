/*
 * Random hostile requests to one tool server, for a build with the address and
 * undefined-behaviour sanitisers. test_attacks.py compiles and runs it.
 *
 * Arguments: a seed and the number of requests. Prints how many were carried out.
 */

#include <stdio.h>
#include <stdlib.h>

#include <agentic/link.h>
#include <agentic/tool.h>

#define BUFFERS 2u
#define MAX_TEXT 600u

static uint64_t state;
static struct agentic_link_page request_page;
static struct agentic_link_page answer_page;
static uint64_t numbers[AGENTIC_TOOL_CLIENTS];
/* Of the exact size, so that the sanitiser sees an overrun. */
static uint8_t buffers[BUFFERS * AGENTIC_TOOL_BUF_SIZE];
static uint8_t sink[AGENTIC_TOOL_BUF_SIZE];

static const char *const pieces[] = {
    "while",  "if",          "else",
    "(",      ")",           "{",
    "}",      "a",           "b",
    "=",      "==",          "<=",
    "-",      "!",           "*",
    "/",      "%",           "+",
    ";",      "\n",          " ",
    "0",      "1",           "a@b\n",
    "\n\n",   "AKIA",        "sk-",
    "5ec4e7", "-----BEGIN ", "\xc2\x85",
    "To: ",   "\r",          ",",
    "@",      "<c@d>",       "Cc: ",
    "ghp_",   "Subject: ",   "9223372036854775807",
};
/* So that the parsers accept some requests. The first leaves it to the pieces. */
static const char *const starts[] = {
    "", "To: a@b\n\n", "To: a@b\nSubject: ", "https://", "http://a.b/", "i=0;while(i<9){i=i+1};",
};
#define COUNT(array) (sizeof(array) / sizeof(array)[0])

static uint64_t draw(uint64_t limit)
{
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return limit == 0 ? state : state % limit;
}

static size_t append(uint8_t *to, size_t length, const char *text)
{
    for (size_t i = 0; text[i] != '\0'; i++) {
        to[length++] = (uint8_t)text[i];
    }
    return length;
}

/* Returns the length of the text, which fits in a buffer. */
static size_t fill(uint8_t *buffer)
{
    size_t wanted = draw(4) == 0 ? draw(MAX_TEXT) : draw(40);
    size_t length = append(buffer, 0, starts[draw(COUNT(starts))]);

    while (length < wanted) {
        length = append(buffer, length, pieces[draw(COUNT(pieces))]);
    }
    if (draw(4) == 0) {
        buffer[draw(length + 1)] = (uint8_t)draw(256);
    }
    return length;
}

static uint64_t argument(uint64_t length)
{
    switch (draw(4)) {
    case 0:
        return draw(0);
    case 1:
        return length;
    case 2:
        return draw(9) | draw(6) << 8 | length << 16;
    default:
        return draw(6) | (draw(3) == 0 ? draw(6) : length) << 8;
    }
}

static bool send(uint64_t badge, uint64_t length)
{
    uint64_t number = draw(0);

    if (badge < AGENTIC_TOOL_CLIENTS) {
        number = draw(10) != 0 ? ++numbers[badge] : draw(numbers[badge] + 2);
    }
    struct agentic_tool_reply r = agentic_tool_dispatch(
        &agentic_this_tool, badge, draw(50) != 0 ? AGENTIC_TOOL_REQUEST : draw(5), argument(length),
        number);
    return r.status == AGENTIC_TOOL_OK || r.status == AGENTIC_TOOL_HELD;
}

/* The network domain is not trusted either. */
static void answer_link(void)
{
    if (agentic_this_tool.wake == NULL || draw(3) != 0) {
        return;
    }
    answer_page.number = draw(4) != 0 ? request_page.number : (uint32_t)draw(0);
    answer_page.length = (uint32_t)(draw(4) != 0 ? draw(AGENTIC_LINK_DATA + 1) : draw(0));
    answer_page.status = (uint32_t)draw(3);
    agentic_this_tool.wake();
}

static void take_answers(void)
{
    uint64_t badge;
    struct agentic_tool_reply reply;

    while (agentic_tool_next_answer(&badge, &reply)) {
    }
}

static void notify(void)
{
}

int main(int argc, char **argv)
{
    uint64_t carried_out = 0;

    if (argc != 3) {
        return 2;
    }
    state = strtoull(argv[1], NULL, 10) * 2654435761u + 1;
    uint64_t requests = strtoull(argv[2], NULL, 10);
    agentic_tool_set_buffers(buffers, BUFFERS);
    agentic_tool_set_sink(sink);
    agentic_tool_set_link((struct agentic_tool_link){&request_page, &answer_page, notify});
    for (uint64_t i = 0; i < requests; i++) {
        uint64_t buffer = draw(BUFFERS);
        size_t length = fill(buffers + buffer * AGENTIC_TOOL_BUF_SIZE);
        uint64_t badge =
            draw(8) != 0 ? (buffer << AGENTIC_TOOL_BUF_SHIFT) + 1 + draw(60) : draw(300);
        carried_out += send(badge, length);
        if (draw(6) == 0) {
            (void)agentic_tool_clean_up(&agentic_this_tool, draw(5),
                                        draw(8) != 0 ? badge : draw(0));
        }
        answer_link();
        take_answers();
    }
    printf("%llu\n", (unsigned long long)carried_out);
    return 0;
}
