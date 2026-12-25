/* The monitor's seL4 half: its request loop and what set-up tells it. */

#ifndef AGENTIC_SERVE_H
#define AGENTIC_SERVE_H

#include <sel4/sel4.h>

#include <agentic/core.h>

/* The thread of a protection domain, for clean-up steps 1 and 6. */
void agentic_plat_set_tcb(agentic_pd_id_t pd, seL4_CPtr tcb);

/* Answer requests on the control endpoint. Does not return. */
void agentic_serve(struct agentic_monitor *m, seL4_CPtr control);

#endif /* AGENTIC_SERVE_H */
