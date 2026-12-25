/* Requests to the sanitiser: the first argument of AGENTIC_TOOL_REQUEST. The
 * result is in `value`. */

#ifndef AGENTIC_SANITISER_H
#define AGENTIC_SANITISER_H

typedef enum agentic_sanitiser_op {
    AGENTIC_SANITISER_SEND = 1, /* summary code -> echoed if allow-listed */
} agentic_sanitiser_op_t;

#define AGENTIC_SANITISER_OP_BITS 8
#define AGENTIC_SANITISER_MAX_SAFE 0xffu
#define AGENTIC_SANITISER_REQUEST(op, value) \
    ((uint64_t)(op) | (uint64_t)(value) << AGENTIC_SANITISER_OP_BITS)

#endif /* AGENTIC_SANITISER_H */
