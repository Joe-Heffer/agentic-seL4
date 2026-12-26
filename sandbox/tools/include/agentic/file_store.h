/* Requests to the file store: the first argument of AGENTIC_TOOL_REQUEST. The
 * result is in `value` (and `length` for buffer operations). */

#ifndef AGENTIC_FILE_STORE_H
#define AGENTIC_FILE_STORE_H

#include <stdint.h>

typedef enum agentic_file_op {
    AGENTIC_FILE_READ = 1,        /* file number -> its contents, one word         */
    AGENTIC_FILE_APPEND = 2,      /* add an entry to the log -> its length         */
    AGENTIC_FILE_APPEND_WAIT = 3, /* the same, answered when another entry is added */
    AGENTIC_FILE_WAITING = 4,     /* -> how many calls are waiting                 */
    AGENTIC_FILE_BUF_READ = 5,    /* file id -> copy bytes into caller's buffer    */
    AGENTIC_FILE_BUF_WRITE = 6,   /* (file id, len) -> copy bytes from buffer      */
    AGENTIC_FILE_BUF_SIZE = 7,    /* file id -> byte length of file                */
} agentic_file_op_t;

#define AGENTIC_FILE_OP_BITS 8
#define AGENTIC_FILE_ID_BITS 8
#define AGENTIC_FILE_MAX_FILES 4u
#define AGENTIC_FILE_MAX_BYTES 512u

#define AGENTIC_FILE_REQUEST(op, file) ((uint64_t)(op) | (uint64_t)(file) << AGENTIC_FILE_OP_BITS)
#define AGENTIC_FILE_BUF_WRITE_REQ(file, len)                                                \
    ((uint64_t)AGENTIC_FILE_BUF_WRITE | (((uint64_t)(file) & 0xffu) << AGENTIC_FILE_OP_BITS) \
     | ((uint64_t)(len) << (AGENTIC_FILE_OP_BITS + AGENTIC_FILE_ID_BITS)))

#endif /* AGENTIC_FILE_STORE_H */
