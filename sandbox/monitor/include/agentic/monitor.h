/*
 * Control interface of the Agentic-seL4 capability monitor.
 *
 * The supervisor (policy engine) sends these requests to the monitor over an
 * seL4 endpoint. Agents and tool servers hold no capability to this endpoint.
 * The label of the IPC message is the operation; arguments travel in message
 * registers in the order given beside each operation.
 *
 * This header is the contract between the seL4 implementation and the
 * reference model in sandbox/model. The operation names must match
 * agentic_model.OPERATIONS; scripts/test.sh checks this and compiles the
 * header with -Wall -Werror.
 *
 * Status: draft. src/core.c implements the policy; the kernel calls it needs
 * are partly written (src/platform_sel4.c).
 */

#ifndef AGENTIC_MONITOR_H
#define AGENTIC_MONITOR_H

#include <stdint.h>

/* Request labels. A slot number is counted for its holder alone. A refused
 * GRANT still takes a buffer from its last client, and a refused MINT still
 * uses up its badge, so that other domains cannot tell that it was refused.
 * GRANT with read, and MINT with call, taint the holder with the object's label
 * before the reply. If the cut-off that follows fails, the status is
 * CLEANUP_FAILED and the capability exists, with its slot in the reply. */
typedef enum agentic_op {
    AGENTIC_OP_GRANT = 1,      /* holder, object, rights           -> slot  */
    AGENTIC_OP_MINT = 2,       /* holder, object, rights, badge    -> slot  */
    AGENTIC_OP_NARROW = 3,     /* holder, slot, rights                      */
    AGENTIC_OP_REVOKE = 4,     /* holder, slot                              */
    AGENTIC_OP_TAINT = 5,      /* holder, label set                -> taint */
    AGENTIC_OP_DECLASSIFY = 6, /* holder, sanitiser, badge         -> slot  */
} agentic_op_t;

/* Abstract rights, as in the reference model. The implementation maps them
 * onto seL4_CapRights_t for the object type concerned. */
typedef enum agentic_right {
    AGENTIC_RIGHT_READ = 1u << 0,
    AGENTIC_RIGHT_WRITE = 1u << 1,
    AGENTIC_RIGHT_CALL = 1u << 2,
    AGENTIC_RIGHT_GRANT = 1u << 3,
} agentic_right_t;

/* Reply status, returned in the first message register. */
typedef enum agentic_status {
    AGENTIC_OK = 0,
    AGENTIC_DENIED = 1,         /* policy refused the request               */
    AGENTIC_NO_SUCH_OBJECT = 2,
    AGENTIC_NO_SUCH_SLOT = 3,
    AGENTIC_BAD_RIGHTS = 4,     /* unknown bits, or narrow adding rights     */
    AGENTIC_BADGE_IN_USE = 5,   /* requested before; badges are not reused  */
    AGENTIC_CLEANUP_FAILED = 6, /* revocation could not restore a clean state */
    AGENTIC_KERNEL_ERROR = 7,   /* a kernel call failed; nothing was issued  */
    AGENTIC_NO_SPACE = 8,       /* a table in the monitor is full            */
    AGENTIC_BAD_REQUEST = 9,    /* unknown operation or malformed message    */
} agentic_status_t;

/* A label set: one bit per confidentiality category. Join is bitwise OR. */
typedef uint64_t agentic_label_t;

/* Identifiers the system description assigns to protection domains and
 * objects. */
typedef uint32_t agentic_pd_id_t;
typedef uint32_t agentic_object_id_t;

#endif /* AGENTIC_MONITOR_H */
