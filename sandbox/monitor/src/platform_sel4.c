/*
 * Kernel calls for the monitor core.
 *
 * Buffers, stores, tool and sanitiser endpoints, narrow and cut-off are
 * implemented.
 */

#include <stddef.h>

#include <utils/util.h>

#include <agentic/platform.h>
#include <agentic/serve.h>
#include <agentic/tool.h>

/* One thread for each domain for now. */
static seL4_CPtr tcbs[AGENTIC_MAX_PDS];

/* Buffers and stores. No other domain ever holds a capability to a frame, so
 * removing the mapping removes all access. */
struct mapping {
    seL4_CPtr frame; /* seL4_CapNull if the domain may not have the object */
    seL4_CPtr vspace;
    seL4_Word vaddr;
};
static struct mapping mappings[AGENTIC_MAX_OBJECTS][AGENTIC_MAX_PDS];
static volatile seL4_Word *views[AGENTIC_MAX_OBJECTS]; /* buffers only */
static bool stores[AGENTIC_MAX_OBJECTS];

/* Slots that name a grant of a buffer. There is no capability behind them. */
static bool buffer_slots[AGENTIC_MAX_PDS][AGENTIC_MAX_SLOTS + 1u];

/* Slots that name a grant of a store, with their live memory rights so the
 * platform layer can map the union of live grants for each (domain, store). */
struct store_slot {
    bool live;
    agentic_object_id_t object;
    uint32_t rights;
};
static struct store_slot store_slots[AGENTIC_MAX_PDS][AGENTIC_MAX_SLOTS + 1u];

/* Endpoints. The monitor's intermediate copy for each grant is the capability
 * that first carries the badge, which makes the holder's capability its child in
 * the kernel's derivation tree. It never leaves this CSpace. */
static seL4_CPtr intermediates[AGENTIC_MAX_PDS][AGENTIC_MAX_SLOTS + 1u];

struct cspace {
    seL4_CPtr cnode;
    seL4_Uint8 bits;
    seL4_Word first;
};
static struct cspace cspaces[AGENTIC_MAX_PDS];

#define MAX_FREE_SLOTS 64u
static seL4_CPtr free_slots[MAX_FREE_SLOTS];
static uint32_t free_count;

struct endpoint {
    seL4_CPtr cptr;
    seL4_CPtr signal;                 /* wakes the server, with the monitor's badge */
    struct agentic_tool_mailbox *box; /* the server can write to it as well */
    uint64_t number;                  /* of the last message, kept out of its reach */
};
static struct endpoint endpoints[AGENTIC_MAX_OBJECTS];

/* How often the monitor lets the servers run while it waits. A server that never
 * blocks uses one time slice in each turn, 10 ms by default. This bounds how much
 * processor time a server gets, and not elapsed time: a server that blocks on a
 * device uses none and is given up on at once. No server may do that. The networked
 * tools hold the call instead (network/src/remote.c). */
#define MAX_TURNS 100u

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

void agentic_plat_set_store(agentic_object_id_t object)
{
    if (object < AGENTIC_MAX_OBJECTS) {
        stores[object] = true;
    }
}

void agentic_plat_set_frame(agentic_object_id_t object, agentic_pd_id_t pd, seL4_CPtr frame,
                            seL4_CPtr vspace, seL4_Word vaddr)
{
    if (object < AGENTIC_MAX_OBJECTS && pd < AGENTIC_MAX_PDS) {
        mappings[object][pd] = (struct mapping){frame, vspace, vaddr};
    }
}

void agentic_plat_set_cspace(agentic_pd_id_t pd, seL4_CPtr cnode, seL4_Uint8 bits,
                             seL4_Word first)
{
    if (pd < AGENTIC_MAX_PDS && first + 2u * AGENTIC_MAX_SLOTS < BIT(bits)) {
        cspaces[pd] = (struct cspace){cnode, bits, first};
    }
}

void agentic_plat_add_slot(seL4_CPtr slot)
{
    if (free_count < MAX_FREE_SLOTS) {
        free_slots[free_count++] = slot;
    }
}

void agentic_plat_set_endpoint(agentic_object_id_t object, seL4_CPtr endpoint, seL4_CPtr signal,
                               struct agentic_tool_mailbox *box)
{
    if (object < AGENTIC_MAX_OBJECTS) {
        endpoints[object] = (struct endpoint){endpoint, signal, box, 0};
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

/* Fill the holder's slots for these rights. On failure the first may be filled. */
static bool copy_endpoint_slots(const struct cspace *c, seL4_CPtr middle, uint32_t slot,
                                uint32_t rights)
{
    /* Grant-reply lets the server answer a call. It cannot pass a capability.
     * Separate slots stop seL4_Call on a narrowed write-only capability from
     * delivering the request and leaving the caller inactive. */
    if ((rights & AGENTIC_RIGHT_CALL) != 0
        && seL4_CNode_Copy(c->cnode, c->first + slot, c->bits, seL4_CapInitThreadCNode, middle,
                           seL4_WordBits, seL4_CapRights_new(1, 0, 0, 1))
               != seL4_NoError) {
        return false;
    }
    if ((rights & AGENTIC_RIGHT_WRITE) != 0
        && seL4_CNode_Copy(c->cnode, c->first + AGENTIC_MAX_SLOTS + slot, c->bits,
                           seL4_CapInitThreadCNode, middle, seL4_WordBits, seL4_CanWrite)
               != seL4_NoError) {
        return false;
    }
    return true;
}

static bool install_endpoint(agentic_pd_id_t holder, uint32_t slot, seL4_CPtr endpoint,
                             uint32_t rights, uint32_t badge)
{
    const struct cspace *c = &cspaces[holder];
    seL4_CPtr middle;

    /* seL4's read right would let the holder receive other clients' messages. */
    if ((rights & AGENTIC_RIGHT_READ) != 0 || badge == 0 || badge >= AGENTIC_TOOL_CLIENTS
        || c->cnode == seL4_CapNull || free_count == 0) {
        return false;
    }
    middle = free_slots[free_count - 1u];
    /* All rights, which seL4_CNode_CancelBadgedSends requires. */
    if (seL4_CNode_Mint(seL4_CapInitThreadCNode, middle, seL4_WordBits, seL4_CapInitThreadCNode,
                        endpoint, seL4_WordBits, seL4_AllRights, badge) != seL4_NoError) {
        return false;
    }
    if (!copy_endpoint_slots(c, middle, slot, rights)) {
        if (seL4_CNode_Revoke(seL4_CapInitThreadCNode, middle, seL4_WordBits) != seL4_NoError
            || seL4_CNode_Delete(seL4_CapInitThreadCNode, middle, seL4_WordBits) != seL4_NoError) {
            free_count--; /* still in use, so do not hand it out again */
        }
        return false;
    }
    free_count--;
    intermediates[holder][slot] = middle;
    return true;
}

static uint32_t store_union(agentic_pd_id_t holder, agentic_object_id_t object,
                            uint32_t replace_slot, uint32_t replace_rights)
{
    uint32_t rights = 0;

    for (uint32_t s = 1; s <= AGENTIC_MAX_SLOTS; s++) {
        const struct store_slot *st = &store_slots[holder][s];
        if (!st->live || st->object != object) {
            continue;
        }
        rights |= (s == replace_slot) ? replace_rights : st->rights;
    }
    return rights;
}

static bool apply_store_mapping(agentic_pd_id_t holder, agentic_object_id_t object,
                                uint32_t union_rights)
{
    if (union_rights == 0) {
        return agentic_plat_unmap(holder, object);
    }
    if ((union_rights & AGENTIC_RIGHT_READ) == 0) {
        /* Fail safe: unmap rather than leave write-only or stale wider access. */
        (void)agentic_plat_unmap(holder, object);
        return false;
    }
    return agentic_plat_map(holder, object, union_rights);
}

static bool install_store(agentic_pd_id_t holder, uint32_t slot, agentic_object_id_t object,
                          uint32_t rights)
{
    if ((rights & (AGENTIC_RIGHT_CALL | AGENTIC_RIGHT_GRANT)) != 0
        || mappings[object][holder].frame == seL4_CapNull) {
        return false;
    }
    uint32_t mem = rights & (AGENTIC_RIGHT_READ | AGENTIC_RIGHT_WRITE);
    uint32_t next = store_union(holder, object, 0, 0) | mem;

    if (next != 0 && (next & AGENTIC_RIGHT_READ) == 0) {
        return false;
    }
    if (next != 0 && !agentic_plat_map(holder, object, next)) {
        return false;
    }
    store_slots[holder][slot] = (struct store_slot){true, object, mem};
    return true;
}

static bool replace_store(agentic_pd_id_t holder, uint32_t slot, uint32_t rights)
{
    if ((rights & (AGENTIC_RIGHT_CALL | AGENTIC_RIGHT_GRANT)) != 0) {
        return false;
    }
    agentic_object_id_t object = store_slots[holder][slot].object;
    uint32_t mem = rights & (AGENTIC_RIGHT_READ | AGENTIC_RIGHT_WRITE);
    uint32_t next = store_union(holder, object, slot, mem);

    /* Even if the mapping fails, so that a later change to another grant cannot map
     * the rights that this removes. */
    store_slots[holder][slot].rights = mem;
    return apply_store_mapping(holder, object, next);
}

static bool revoke_store(agentic_pd_id_t holder, uint32_t slot)
{
    agentic_object_id_t object = store_slots[holder][slot].object;
    uint32_t next = store_union(holder, object, slot, 0);
    bool ok = apply_store_mapping(holder, object, next);

    store_slots[holder][slot].live = false;
    store_slots[holder][slot].rights = 0;
    return ok;
}

/* A buffer needs no kernel call: `map` gives the access. A store maps the union
 * of live grants immediately. The kernel's grant right would let the holder pass
 * capabilities on, so it is refused for everything. */
bool agentic_plat_install(agentic_pd_id_t holder, uint32_t slot, agentic_object_id_t object,
                          uint32_t rights, uint32_t badge)
{
    if ((rights & AGENTIC_RIGHT_GRANT) != 0) {
        return false;
    }
    if (endpoints[object].cptr != seL4_CapNull) {
        return install_endpoint(holder, slot, endpoints[object].cptr, rights, badge);
    }
    if (stores[object]) {
        return install_store(holder, slot, object, rights);
    }
    if (views[object] == NULL || mappings[object][holder].frame == seL4_CapNull) {
        return false;
    }
    buffer_slots[holder][slot] = true;
    return true;
}

/* Revoking the intermediate copy removes the holder's capability. A sender that is
 * already blocked keeps its place in the endpoint's queue, so that is emptied
 * next, for this badge only. If a later call fails, the holder has lost its
 * capability and the core leaves it suspended. */
static bool revoke_endpoint(agentic_pd_id_t holder, uint32_t slot)
{
    seL4_CPtr middle = intermediates[holder][slot];

    if (seL4_CNode_Revoke(seL4_CapInitThreadCNode, middle, seL4_WordBits) != seL4_NoError
        || seL4_CNode_CancelBadgedSends(seL4_CapInitThreadCNode, middle, seL4_WordBits)
               != seL4_NoError
        || seL4_CNode_Delete(seL4_CapInitThreadCNode, middle, seL4_WordBits) != seL4_NoError) {
        return false;
    }
    intermediates[holder][slot] = seL4_CapNull;
    agentic_plat_add_slot(middle);
    return true;
}

/* The core calls `unmap` or `map` next for a buffer, to take the access away.
 * A store updates its mapping here and is never wiped. */
bool agentic_plat_revoke(agentic_pd_id_t holder, uint32_t slot)
{
    bool found = buffer_slots[holder][slot];

    if (intermediates[holder][slot] != seL4_CapNull) {
        return revoke_endpoint(holder, slot);
    }
    if (store_slots[holder][slot].live) {
        return revoke_store(holder, slot);
    }
    buffer_slots[holder][slot] = false;
    return found;
}

/* Replace an endpoint capability with fewer rights. `narrow` revokes the
 * intermediate copy so descendants go too; `cut_off` deletes only the holder's
 * two slots so copies stay. The core suspends the holder first when removing write
 * or call. If a Copy fails, the holder is left with less access and
 * stays suspended. */
static bool replace_endpoint(agentic_pd_id_t holder, uint32_t slot, uint32_t rights,
                             bool revoke_descendants)
{
    const struct cspace *c = &cspaces[holder];
    seL4_CPtr middle = intermediates[holder][slot];

    if ((rights & (AGENTIC_RIGHT_READ | AGENTIC_RIGHT_GRANT)) != 0
        || c->cnode == seL4_CapNull) {
        return false;
    }
    if (revoke_descendants) {
        if (seL4_CNode_Revoke(seL4_CapInitThreadCNode, middle, seL4_WordBits) != seL4_NoError) {
            return false;
        }
        if ((rights & (AGENTIC_RIGHT_WRITE | AGENTIC_RIGHT_CALL)) == 0
            && seL4_CNode_CancelBadgedSends(seL4_CapInitThreadCNode, middle, seL4_WordBits)
                   != seL4_NoError) {
            return false;
        }
    } else {
        if (seL4_CNode_Delete(c->cnode, c->first + slot, c->bits) != seL4_NoError
            || seL4_CNode_Delete(c->cnode, c->first + AGENTIC_MAX_SLOTS + slot, c->bits)
                   != seL4_NoError) {
            return false;
        }
    }
    if (rights == 0) {
        return true;
    }
    return copy_endpoint_slots(c, middle, slot, rights);
}

bool agentic_plat_narrow(agentic_pd_id_t holder, uint32_t slot, uint32_t rights)
{
    if (intermediates[holder][slot] != seL4_CapNull) {
        return replace_endpoint(holder, slot, rights, true);
    }
    if (store_slots[holder][slot].live) {
        return replace_store(holder, slot, rights);
    }
    /* The core calls `map` or `unmap` next with the union of live grants. */
    return buffer_slots[holder][slot] && (rights & (AGENTIC_RIGHT_CALL | AGENTIC_RIGHT_GRANT)) == 0;
}

bool agentic_plat_cut_off(agentic_pd_id_t holder, uint32_t slot, uint32_t rights)
{
    if (intermediates[holder][slot] != seL4_CapNull) {
        return replace_endpoint(holder, slot, rights, false);
    }
    if (store_slots[holder][slot].live) {
        return replace_store(holder, slot, rights);
    }
    /* Used by both taint cut-off and change_client; `map` or `unmap` follows. */
    return buffer_slots[holder][slot] && (rights & (AGENTIC_RIGHT_CALL | AGENTIC_RIGHT_GRANT)) == 0;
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

static bool set_own_priority(seL4_Word priority)
{
    return seL4_TCB_SetPriority(seL4_CapInitThreadTCB, seL4_CapInitThreadTCB, priority)
           == seL4_NoError;
}

/* Send a message to a server and wait for its answer, for a limited number of
 * turns. At the servers' priority seL4_Yield lets them run, and agents, which are
 * below it, still do not.
 *
 * Nothing here blocks, so a server that never answers cannot stop the monitor. One
 * that answers too late gives an old number, which is ignored. A message that was
 * not answered is replaced by the next one: its client stays suspended for good.
 * `revoke` has already removed what the kernel held. */
bool agentic_plat_ask_server(agentic_object_id_t object, uint32_t badge, bool drain, bool abort)
{
    struct endpoint *e = &endpoints[object];
    bool answered;

    if (e->cptr == seL4_CapNull) {
        return false;
    }
    e->number++;
    e->box->steps = (drain ? AGENTIC_TOOL_DRAIN : 0) | (abort ? AGENTIC_TOOL_ABORT : 0);
    e->box->badge = badge;
    e->box->number = e->number;
    if (!set_own_priority(AGENTIC_PRIORITY_TOOL)) {
        return false;
    }
    seL4_Signal(e->signal);
    answered = e->box->answered == e->number;
    for (uint32_t turn = 0; turn < MAX_TURNS && !answered; turn++) {
        seL4_Yield();
        answered = e->box->answered == e->number;
    }
    /* Below the top priority, nothing that core.c assumes holds. */
    ZF_LOGF_IF(!set_own_priority(AGENTIC_PRIORITY_MONITOR), "cannot restore the priority");
    return answered && e->box->ok != 0;
}
