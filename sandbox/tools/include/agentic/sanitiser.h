/* Requests to the sanitiser: the first argument of AGENTIC_TOOL_REQUEST. The
 * result is in `value` (and `length` for text forwarding). */

#ifndef AGENTIC_SANITISER_H
#define AGENTIC_SANITISER_H

#include <stdint.h>

typedef enum agentic_sanitiser_op {
    AGENTIC_SANITISER_SEND = 1,      /* summary code -> echoed if allow-listed */
    AGENTIC_SANITISER_SEND_TEXT = 2, /* text length in caller's buffer -> forwarded */
    AGENTIC_SANITISER_REMAINING = 3, /* -> remaining message quota for badge   */
} agentic_sanitiser_op_t;

#define AGENTIC_SANITISER_OP_BITS 8
#define AGENTIC_SANITISER_MAX_SAFE 0xffu
#define AGENTIC_SANITISER_MAX_BYTES 256u
#define AGENTIC_SANITISER_MAX_MESSAGES 8u

#define AGENTIC_SANITISER_REQUEST(op, value) \
    ((uint64_t)(op) | (uint64_t)(value) << AGENTIC_SANITISER_OP_BITS)

/* Shared sink page that receives approved outputs only. `count` is incremented
 * after `data` and `length` are written. */
struct agentic_sanitiser_sink {
    volatile uint64_t count;
    volatile uint64_t length;
    volatile uint8_t data[AGENTIC_SANITISER_MAX_BYTES];
};

#endif /* AGENTIC_SANITISER_H */
