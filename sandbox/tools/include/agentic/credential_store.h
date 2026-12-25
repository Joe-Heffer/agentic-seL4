/* Requests to credential-store: the first argument of AGENTIC_TOOL_REQUEST.
 * Results are written only to the caller's labelled per-client buffer; `label` is
 * set in the reply and `value` is always 0. */

#ifndef AGENTIC_CREDENTIAL_STORE_H
#define AGENTIC_CREDENTIAL_STORE_H

#include <stdint.h>

typedef enum agentic_cred_op {
    AGENTIC_CRED_GET = 1,     /* cred id -> copies secret to caller's buffer      */
    AGENTIC_CRED_HOLD = 2,    /* cred id -> held until abort, to test the clean-up */
    AGENTIC_CRED_WAITING = 3, /* -> number of held calls, one byte in the buffer  */
} agentic_cred_op_t;

#define AGENTIC_CRED_OP_BITS 8
#define AGENTIC_CRED_LABEL 1u
#define AGENTIC_CRED_LEN 20u
#define AGENTIC_CRED_REQUEST(op, id) ((uint64_t)(op) | ((uint64_t)(id) << AGENTIC_CRED_OP_BITS))

#endif /* AGENTIC_CREDENTIAL_STORE_H */
