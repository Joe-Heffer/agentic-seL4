/* What the root task (experiment.c) and the test process (probe.c) share. */

#pragma once

#include <sel4/sel4.h>

/* The probe's CSpace has 2^6 slots. sel4utils fixes slot 2 as the fault
 * endpoint on kernels without MCS; the rest is ours. */
#define PROBE_CNODE_BITS 6
#define SLOT_FAULT 2
#define SLOT_HARNESS 8
#define SLOT_A 16
#define SLOT_B 17
#define SLOT_RECEIVE 20

/* Clear of the addresses that sel4utils hands out, which start at 0x10000000.
 * On x86-64
 * and AArch64, Page_Map replaces a page already mapped there without an error. */
#define BUFFER_VADDR 0x60000000ul

enum command {
    CMD_NOTHING,
    CMD_COUNT_CAPS,  /* how many slots are not empty */
    CMD_COPY,        /* a: root, b: source slot. Copy to SLOT_RECEIVE */
    CMD_READ,        /* a: address */
    CMD_WRITE,       /* a: address, b: value */
    CMD_SEND,        /* a: slot, b: value */
    CMD_CALL,        /* a: slot, b: value */
    CMD_RECV,        /* a: slot */
    CMD_RECEIVE_CAP, /* does a capability in this very reply arrive? */
    CMD_SPIN,        /* a: address. Count there until the next word is not 0 */
};
