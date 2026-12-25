/* The monitor's seL4 half: its request loop and what set-up tells it. */

#ifndef AGENTIC_SERVE_H
#define AGENTIC_SERVE_H

#include <sel4/sel4.h>

#include <agentic/core.h>

/* The thread of a protection domain, for clean-up steps 1 and 6. */
void agentic_plat_set_tcb(agentic_pd_id_t pd, seL4_CPtr tcb);

/* A buffer is one frame. `view` is the monitor's own mapping of it. */
void agentic_plat_set_buffer(agentic_object_id_t object, void *view);

/* The monitor's capability to the buffer's frame for one domain, and where that
 * domain sees it. The page tables for the address must exist already. A domain
 * for which this is not called can never be given the buffer. */
void agentic_plat_set_frame(agentic_object_id_t object, agentic_pd_id_t pd, seL4_CPtr frame,
                            seL4_CPtr vspace, seL4_Word vaddr);

/* Answer requests on the control endpoint. Does not return. */
void agentic_serve(struct agentic_monitor *m, seL4_CPtr control);

#endif /* AGENTIC_SERVE_H */
