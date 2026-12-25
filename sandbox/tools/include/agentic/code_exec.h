/* Requests to code-exec: the first argument of AGENTIC_TOOL_REQUEST. Program
 * text and formatted output travel through the caller's per-client buffer. */

#ifndef AGENTIC_CODE_EXEC_H
#define AGENTIC_CODE_EXEC_H

#include <stdint.h>

typedef enum agentic_exec_op {
    AGENTIC_EXEC_RUN = 1,      /* code length -> run program, result in buf & value */
    AGENTIC_EXEC_RUN_WAIT = 2, /* code length -> hold program until step or abort   */
    AGENTIC_EXEC_STEP = 3,     /* -> run all held programs, return count            */
    AGENTIC_EXEC_WAITING = 4,  /* -> number of held programs                        */
} agentic_exec_op_t;

#define AGENTIC_EXEC_OP_BITS 8
#define AGENTIC_EXEC_MAX_CODE 512u
#define AGENTIC_EXEC_MAX_STEPS 1024u

#define AGENTIC_EXEC_REQUEST(op, len) ((uint64_t)(op) | ((uint64_t)(len) << AGENTIC_EXEC_OP_BITS))

#endif /* AGENTIC_CODE_EXEC_H */
