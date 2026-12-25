/* The monitor's seL4 half: its request loop and what set-up tells it. */

#ifndef AGENTIC_SERVE_H
#define AGENTIC_SERVE_H

#include <sel4/sel4.h>

#include <agentic/core.h>
#include <agentic/tool.h>

/* Priorities. The core relies on the monitor's being the highest, and on one core
 * (must_wait in core.c). While the monitor waits for a tool server it runs at the
 * servers' priority, which agents must be below. The supervisor is between the two. */
#define AGENTIC_PRIORITY_MONITOR seL4_MaxPrio
#define AGENTIC_PRIORITY_TOOL (seL4_MaxPrio - 2)

/* The thread of a protection domain, for clean-up steps 1 and 6. */
void agentic_plat_set_tcb(agentic_pd_id_t pd, seL4_CPtr tcb);

/* Where a domain's capabilities go: grant n uses slot `first` + n for `call` and
 * `first` + AGENTIC_MAX_SLOTS + n for `write` (`send`) in its CNode, which has
 * 2^`bits` slots (`first` + 2 * AGENTIC_MAX_SLOTS < 2^`bits`). A domain for which
 * this is not called can never be given a capability to an endpoint. */
void agentic_plat_set_cspace(agentic_pd_id_t pd, seL4_CPtr cnode, seL4_Uint8 bits,
                             seL4_Word first);

/* An empty slot in the monitor's own CSpace. Each live endpoint capability needs
 * one, for the monitor's intermediate copy. */
void agentic_plat_add_slot(seL4_CPtr slot);

/* A tool's endpoint, without a badge and with all rights. `signal` is a capability,
 * with the badge AGENTIC_TOOL_MONITOR_BADGE, to a notification bound to the server's
 * thread. `box` is the monitor's mapping of a page that it shares with the server. */
void agentic_plat_set_endpoint(agentic_object_id_t object, seL4_CPtr endpoint, seL4_CPtr signal,
                               struct agentic_tool_mailbox *box);

/* A buffer is one frame. `view` is the monitor's own mapping of it. */
void agentic_plat_set_buffer(agentic_object_id_t object, void *view);

/* A store is a persistent monitor-owned frame mapped per domain without
 * single-client eviction or wipe on revocation. */
void agentic_plat_set_store(agentic_object_id_t object);

/* The monitor's capability to the buffer's or store's frame for one domain, and
 * where that domain sees it. The page tables for the address must exist already.
 * A domain for which this is not called can never be given the object. */
void agentic_plat_set_frame(agentic_object_id_t object, agentic_pd_id_t pd, seL4_CPtr frame,
                            seL4_CPtr vspace, seL4_Word vaddr);

/* Answer requests on the control endpoint. Does not return. */
void agentic_serve(struct agentic_monitor *m, seL4_CPtr control);

#endif /* AGENTIC_SERVE_H */
