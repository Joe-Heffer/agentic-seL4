/*
 * Kernel calls for the monitor core.
 *
 * SKELETON. Buffers can be granted and revoked. Everything for stores, tools
 * and sanitisers reports failure, and so do narrow and cut-off, so the core
 * refuses to issue a capability and leaves a domain suspended rather than
 * claiming a clean-up that did not happen. Several depend on the open questions
 * in docs/spec/sandbox.md; do not guess at those.
 */

#include <stddef.h>

#include <utils/util.h>

#include <agentic/platform.h>
#include <agentic/serve.h>

/* One thread for each domain for now. */
static seL4_CPtr tcbs[AGENTIC_MAX_PDS];

/* Buffers. No other domain ever holds a capability to a frame, so removing the
 * mapping removes all access. */
struct mapping {
    seL4_CPtr frame; /* seL4_CapNull if the domain may not have the buffer */
    seL4_CPtr vspace;
    seL4_Word vaddr;
};
static struct mapping mappings[AGENTIC_MAX_OBJECTS][AGENTIC_MAX_PDS];
static volatile seL4_Word *views[AGENTIC_MAX_OBJECTS];

/* Slots that name a grant of a buffer. There is no capability behind them. */
static bool buffer_slots[AGENTIC_MAX_PDS][AGENTIC_MAX_SLOTS + 1u];

void agentic_plat_set_tcb(agentic_pd_id_t pd, seL4_CPtr tcb)
{
    if (pd < AGENTIC_MAX_PDS) {
        tcbs[pd] = tcb;
    }
}

void agentic_plat_set_buffer(agentic_object_id_t object, void *view)
{
    if (object < AGENTIC_MAX_OBJECTS) {
        views[object] = view;
    }
}

void agentic_plat_set_frame(agentic_object_id_t object, agentic_pd_id_t pd, seL4_CPtr frame,
                            seL4_CPtr vspace, seL4_Word vaddr)
{
    if (object < AGENTIC_MAX_OBJECTS && pd < AGENTIC_MAX_PDS) {
        mappings[object][pd] = (struct mapping){frame, vspace, vaddr};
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

/* A buffer needs no kernel call: `map` gives the access.
 * TODO(#65): for an endpoint, seL4_CNode_Mint into the monitor's own slot for
 * this grant, then seL4_CNode_Copy from there into the holder's CSpace. */
bool agentic_plat_install(agentic_pd_id_t holder, uint32_t slot, agentic_object_id_t object,
                          uint32_t rights, uint32_t badge)
{
    (void)rights, (void)badge;
    if (views[object] == NULL || mappings[object][holder].frame == seL4_CapNull) {
        return false;
    }
    buffer_slots[holder][slot] = true;
    return true;
}

/* The core calls `unmap` or `map` next for a buffer, to take the access away.
 * TODO(#66): for an endpoint, seL4_CNode_Revoke on the intermediate copy, then
 * delete it. */
bool agentic_plat_revoke(agentic_pd_id_t holder, uint32_t slot)
{
    bool found = buffer_slots[holder][slot];

    buffer_slots[holder][slot] = false;
    return found;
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

/* Mapping a frame again at the same address replaces its rights in one step
 * ("Mapping Attributes" in the manual's chapter on address spaces). The mapping
 * is cacheable, as the monitor's own is, so that a wipe is seen everywhere. */
bool agentic_plat_map(agentic_pd_id_t pd, agentic_object_id_t object, uint32_t rights)
{
    const struct mapping *m = &mappings[object][pd];
    bool write = (rights & AGENTIC_RIGHT_WRITE) != 0;

    if (m->frame == seL4_CapNull || (rights & AGENTIC_RIGHT_READ) == 0) {
        return false;
    }
    return seL4_X86_Page_Map(m->frame, m->vspace, m->vaddr,
                             write ? seL4_ReadWrite : seL4_CanRead,
                             seL4_X86_Default_VMAttributes) == seL4_NoError;
}

bool agentic_plat_unmap(agentic_pd_id_t pd, agentic_object_id_t object)
{
    seL4_CPtr frame = mappings[object][pd].frame;

    return frame != seL4_CapNull && seL4_X86_Page_Unmap(frame) == seL4_NoError;
}

bool agentic_plat_wipe(agentic_object_id_t object)
{
    volatile seL4_Word *view = views[object];

    if (view == NULL) {
        return false;
    }
    for (seL4_Word i = 0; i < BIT(seL4_PageBits) / sizeof(seL4_Word); i++) {
        view[i] = 0;
    }
    return true;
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
