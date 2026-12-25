/* Requests to credential-store: the first argument of AGENTIC_TOOL_REQUEST.
 * Secret bytes are written only to the caller's labelled per-client buffer;
 * `label` is set in the reply and `value` is always 0 for secret reads. */

#ifndef AGENTIC_CREDENTIAL_STORE_H
#define AGENTIC_CREDENTIAL_STORE_H

#include <stdint.h>

typedef enum agentic_cred_op {
    AGENTIC_CRED_GET = 1,      /* cred id -> copies secret to caller's buffer */
    AGENTIC_CRED_GET_WAIT = 2, /* cred id -> held until release or abort      */
    AGENTIC_CRED_RELEASE = 3,  /* -> answers all held calls, returns count    */
    AGENTIC_CRED_WAITING = 4,  /* -> number of held calls                     */
} agentic_cred_op_t;

#define AGENTIC_CRED_OP_BITS 8
#define AGENTIC_CRED_LABEL 1u
#define AGENTIC_CRED_LEN 20u
#define AGENTIC_CRED_REQUEST(op, id) ((uint64_t)(op) | ((uint64_t)(id) << AGENTIC_CRED_OP_BITS))

#endif /* AGENTIC_CREDENTIAL_STORE_H */
