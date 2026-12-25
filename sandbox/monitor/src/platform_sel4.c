/*
 * Kernel calls for the monitor core.
 *
 * SKELETON. Only suspend and resume are implemented. The rest report failure,
 * so the core refuses to issue a capability and leaves a domain suspended
 * rather than claiming a clean-up that did not happen. Several depend on the
 * open questions in docs/spec/sandbox.md; do not guess at those.
 */

#include <agentic/platform.h>
#include <agentic/serve.h>

/* One thread for each domain for now. */
static seL4_CPtr tcbs[AGENTIC_MAX_PDS];

void agentic_plat_set_tcb(agentic_pd_id_t pd, seL4_CPtr tcb)
{
    if (pd < AGENTIC_MAX_PDS) {
        tcbs[pd] = tcb;
    }
}

bool agentic_plat_suspend(agentic_pd_id_t pd)
{
    return tcbs[pd] != seL4_CapNull && seL4_TCB_Suspend(tcbs[pd]) == seL4_NoError;
}

bool agentic_plat_resume(agentic_pd_id_t pd)
{
    return tcbs[pd] != seL4_CapNull && seL4_TCB_Resume(tcbs[pd]) == seL4_NoError;
}

/* TODO(#65): seL4_CNode_Copy or seL4_CNode_Mint into the monitor's own slot for
 * this grant, then again from there into the holder's CSpace. */
bool agentic_plat_install(agentic_pd_id_t holder, uint32_t slot, agentic_object_id_t object,
                          uint32_t rights, uint32_t badge)
{
    (void)holder, (void)slot, (void)object, (void)rights, (void)badge;
    return false;
}

/* TODO(#66): seL4_CNode_Revoke on the intermediate copy, then delete it. */
bool agentic_plat_revoke(agentic_pd_id_t holder, uint32_t slot)
{
    (void)holder, (void)slot;
    return false;
}

/* TODO(#62, #66): the sequence of kernel calls is an open question. */
bool agentic_plat_narrow(agentic_pd_id_t holder, uint32_t slot, uint32_t rights)
{
    (void)holder, (void)slot, (void)rights;
    return false;
}

/* TODO(#62, #66): replacing one capability while keeping those derived from it
 * is an open question. */
bool agentic_plat_cut_off(agentic_pd_id_t holder, uint32_t slot, uint32_t rights)
{
    (void)holder, (void)slot, (void)rights;
    return false;
}

/* TODO(#65): map and unmap the buffer's frames in the domain's VSpace. */
bool agentic_plat_map(agentic_pd_id_t pd, agentic_object_id_t object, uint32_t rights)
{
    (void)pd, (void)object, (void)rights;
    return false;
}

bool agentic_plat_unmap(agentic_pd_id_t pd, agentic_object_id_t object)
{
    (void)pd, (void)object;
    return false;
}

/* TODO(#66): zero the frames through the monitor's own mapping. */
bool agentic_plat_wipe(agentic_object_id_t object)
{
    (void)object;
    return false;
}

/* TODO(#66): AGENTIC_TOOL_DRAIN and AGENTIC_TOOL_ABORT to the server, with a
 * time limit. For senders still blocked on the endpoint, look at
 * seL4_CNode_CancelBadgedSends, which needs no help from the server. */
bool agentic_plat_drain(agentic_object_id_t endpoint, uint32_t badge)
{
    (void)endpoint, (void)badge;
    return false;
}

bool agentic_plat_abort(agentic_object_id_t endpoint, uint32_t badge)
{
    (void)endpoint, (void)badge;
    return false;
}
