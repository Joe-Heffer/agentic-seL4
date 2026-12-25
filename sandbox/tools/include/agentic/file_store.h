/* Requests to the file store: the first argument of AGENTIC_TOOL_REQUEST. The
 * result is in `value`. */

#ifndef AGENTIC_FILE_STORE_H
#define AGENTIC_FILE_STORE_H

typedef enum agentic_file_op {
    AGENTIC_FILE_READ = 1,     /* file number -> its contents, one word         */
    AGENTIC_FILE_APPEND = 2,   /* add an entry to the log -> its length         */
    AGENTIC_FILE_APPEND_WAIT = 3, /* the same, answered when another entry is added */
    AGENTIC_FILE_WAITING = 4,  /* -> how many calls are waiting                 */
} agentic_file_op_t;

#define AGENTIC_FILE_OP_BITS 8
#define AGENTIC_FILE_REQUEST(op, file) ((uint64_t)(op) | (uint64_t)(file) << AGENTIC_FILE_OP_BITS)

#endif /* AGENTIC_FILE_STORE_H */
