/*
 * Policy core of the capability monitor. Mirrors sandbox/model, operation by
 * operation; sandbox/tests/test_core.py runs both on the same requests.
 *
 * The model lets a domain copy a capability or pass it on. On seL4 no domain can,
 * so every capability is held by the domain it was issued to
 * (docs/spec/sandbox.md, "Copies").
 */

#include <agentic/core.h>
#include <agentic/platform.h>

#define MEMORY_RIGHTS ((uint32_t)(AGENTIC_RIGHT_READ | AGENTIC_RIGHT_WRITE))
#define OUTBOUND_RIGHTS ((uint32_t)(AGENTIC_RIGHT_WRITE | AGENTIC_RIGHT_CALL))

static struct agentic_reply reply(agentic_status_t status, uint64_t value)
{
    struct agentic_reply r;
    r.status = status;
    r.value = value;
    return r;
}

static bool is_memory(const struct agentic_object *o)
{
    return o->kind == AGENTIC_KIND_BUFFER || o->kind == AGENTIC_KIND_STORE;
}

/* Invariant I5: may a domain with this taint hold write or call on the object? */
static bool admits(const struct agentic_object *o, agentic_label_t taint)
{
    if (is_memory(o) && (taint & ~o->label) != 0) {
        return false;
    }
    return (taint & ~o->clearance) == 0;
}

/* ------------------------------------------------------------------------
 * Suspension (clean-up steps 1 and 6)
 * --------------------------------------------------------------------- */

/* Returns false if the domain could still be running. */
static bool suspend(struct agentic_monitor *m, agentic_pd_id_t pd)
{
    struct agentic_pd *p = &m->pds[pd];
    bool ok = true;

    if (p->suspensions == 0 && !p->failed) {
        ok = agentic_plat_suspend(pd);
    }
    p->suspensions++;
    return ok;
}

/* With ok = false the domain stays suspended for good. */
static bool resume(struct agentic_monitor *m, agentic_pd_id_t pd, bool ok)
{
    struct agentic_pd *p = &m->pds[pd];

    if (!ok) {
        p->failed = true;
    }
    p->suspensions--;
    if (p->suspensions == 0 && !p->failed) {
        if (!agentic_plat_resume(pd)) {
            p->failed = true;
        }
    }
    return !p->failed;
}

/* The monitor runs at the highest priority on one core, so no other domain runs
 * between its kernel calls. A domain therefore has to be suspended only while
 * the monitor waits for a tool server. Suspending more often would do harm: it
 * cancels a call the domain has in flight to any tool, and the domain then makes
 * that call again. */
static bool must_wait(const struct agentic_object *o, uint32_t removed)
{
    return !is_memory(o) && (removed & OUTBOUND_RIGHTS) != 0;
}

/* The start and end of a change to a domain's access. A domain whose change
 * failed is stopped for good, whether or not it was suspended for the change. */
static bool begin(struct agentic_monitor *m, agentic_pd_id_t pd, bool wait)
{
    return !wait || suspend(m, pd);
}

static bool end(struct agentic_monitor *m, agentic_pd_id_t pd, bool wait, bool ok)
{
    if (!wait) {
        if (ok) {
            return !m->pds[pd].failed;
        }
        (void)suspend(m, pd);
    }
    return resume(m, pd, ok);
}

/* ------------------------------------------------------------------------
 * Clean-up (steps 3 to 5). The holder cannot run and the kernel has already
 * removed the rights. Later steps run even if an earlier one fails.
 * --------------------------------------------------------------------- */

static bool holder_has(const struct agentic_monitor *m, agentic_pd_id_t pd,
                       agentic_object_id_t object, uint32_t rights)
{
    for (uint32_t s = 1; s <= m->pds[pd].slots; s++) {
        const struct agentic_cap *c = &m->pds[pd].caps[s];
        if (c->live && c->object == object && (c->rights & rights) != 0) {
            return true;
        }
    }
    return false;
}

/* The access that all of a domain's live grants to a buffer give it together.
 * A domain has one mapping of a buffer, however many grants it holds. */
static uint32_t memory_rights(const struct agentic_monitor *m, agentic_pd_id_t pd,
                              agentic_object_id_t object)
{
    uint32_t rights = 0;

    for (uint32_t s = 1; s <= m->pds[pd].slots; s++) {
        const struct agentic_cap *c = &m->pds[pd].caps[s];
        if (c->live && c->object == object) {
            rights |= c->rights & MEMORY_RIGHTS;
        }
    }
    return rights;
}

static bool has_client(const struct agentic_monitor *m, const struct agentic_object *o)
{
    for (uint32_t pd = 0; pd < m->pd_count; pd++) {
        if (o->mapped[pd] && pd != o->server) {
            return true;
        }
    }
    return false;
}

/* A badge is never reused, so it identifies this capability alone. The kernel
 * lets the holder of `call` send as well, so losing the last of the two rights
 * also needs a drain. */
static bool clean_up_endpoint(agentic_object_id_t object, uint32_t badge, uint32_t removed,
                              uint32_t kept_rights)
{
    bool abort = (removed & AGENTIC_RIGHT_CALL) != 0;
    bool drain =
        (removed & AGENTIC_RIGHT_WRITE) != 0 || (abort && (kept_rights & AGENTIC_RIGHT_WRITE) == 0);

    return (!drain && !abort) || agentic_plat_ask_server(object, badge, drain, abort);
}

/* Does this capability let its holder send to or call the server? */
static bool reaches(const struct agentic_monitor *m, const struct agentic_cap *c,
                    agentic_pd_id_t server)
{
    const struct agentic_object *o = &m->objects[c->object];

    return c->live && !is_memory(o) && o->server == server && (c->rights & OUTBOUND_RIGHTS) != 0;
}

/* Remove write and call from one endpoint. The caller has suspended the holder. */
static bool cut_endpoint(struct agentic_cap *c, agentic_pd_id_t pd, uint32_t slot)
{
    uint32_t removed = c->rights & OUTBOUND_RIGHTS;
    uint32_t kept = c->rights & ~OUTBOUND_RIGHTS;

    if (!agentic_plat_cut_off(pd, slot, kept)) {
        return false;
    }
    c->rights = kept;
    return clean_up_endpoint(c->object, c->badge, removed, kept);
}

/* The same for every endpoint of the server that a domain holds. */
static bool cut_endpoints(struct agentic_monitor *m, agentic_pd_id_t pd, agentic_pd_id_t server)
{
    struct agentic_pd *p = &m->pds[pd];
    bool ok = true;

    for (uint32_t s = 1; s <= p->slots; s++) {
        if (reaches(m, &p->caps[s], server) && !cut_endpoint(&p->caps[s], pd, s)) {
            ok = false;
        }
    }
    return ok;
}

static bool reaches_server(const struct agentic_monitor *m, agentic_pd_id_t pd,
                           agentic_pd_id_t server)
{
    for (uint32_t s = 1; s <= m->pds[pd].slots; s++) {
        if (reaches(m, &m->pds[pd].caps[s], server)) {
            return true;
        }
    }
    return false;
}

/* A server finds a client's buffer from the badge of the request, so a badge that
 * outlives its buffer would reach whoever has the buffer next. A domain that has
 * lost a buffer is therefore cut off from the server too. The monitor does not
 * know which badge goes with which buffer, so this covers every endpoint of the
 * server, even if the domain has another buffer there. */
static bool leave_server(struct agentic_monitor *m, agentic_pd_id_t pd, agentic_pd_id_t server)
{
    bool failed_before = m->pds[pd].failed;
    bool ok;

    if (server == AGENTIC_NO_SERVER || pd == server || !reaches_server(m, pd, server)) {
        return true;
    }
    ok = suspend(m, pd);
    if (!cut_endpoints(m, pd, server)) {
        ok = false;
    }
    /* A domain that had already failed stays stopped, which is no new failure. */
    return resume(m, pd, ok) || (failed_before && ok);
}

static bool unmap(struct agentic_monitor *m, agentic_pd_id_t pd, agentic_object_id_t object)
{
    if (!agentic_plat_unmap(pd, object)) {
        return false;
    }
    m->objects[object].mapped[pd] = false;
    return leave_server(m, pd, m->objects[object].server);
}

static bool clean_up_buffer(struct agentic_monitor *m, agentic_pd_id_t holder,
                            agentic_object_id_t object)
{
    const struct agentic_object *o = &m->objects[object];
    uint32_t kept = memory_rights(m, holder, object);
    bool ok = true;

    if (o->mapped[holder]) {
        if (kept != 0) {
            ok = agentic_plat_map(holder, object, kept);
        } else {
            ok = unmap(m, holder, object);
        }
    }
    /* If the holder's taint is above the label, a wipe now would tell the
     * server about it. The next grant wipes the buffer instead. */
    if (holder != o->server && !has_client(m, o) && (m->pds[holder].taint & ~o->label) == 0) {
        if (!agentic_plat_wipe(object)) {
            ok = false;
        }
    }
    return ok;
}

static bool clean_up(struct agentic_monitor *m, agentic_pd_id_t holder, agentic_object_id_t object,
                     uint32_t badge, uint32_t removed, uint32_t kept_rights)
{
    const struct agentic_object *o = &m->objects[object];

    if (!is_memory(o)) {
        return clean_up_endpoint(object, badge, removed, kept_rights);
    }
    if (o->kind == AGENTIC_KIND_BUFFER && (removed & MEMORY_RIGHTS) != 0) {
        return clean_up_buffer(m, holder, object);
    }
    return true;
}

/* Reduce a capability's rights without touching its descendants. */
static bool cut_off(struct agentic_monitor *m, agentic_pd_id_t pd, uint32_t slot, uint32_t rights)
{
    struct agentic_cap *c = &m->pds[pd].caps[slot];
    uint32_t removed = c->rights & ~rights;
    bool wait = must_wait(&m->objects[c->object], removed);
    bool ok = begin(m, pd, wait);

    if (agentic_plat_cut_off(pd, slot, rights)) {
        c->rights = rights;
        if (!clean_up(m, pd, c->object, c->badge, removed, rights)) {
            ok = false;
        }
    } else {
        ok = false;
    }
    return end(m, pd, wait, ok);
}

static bool raise_taint(struct agentic_monitor *m, agentic_pd_id_t pd, agentic_label_t labels)
{
    struct agentic_pd *p = &m->pds[pd];
    bool ok = true;

    p->taint |= labels;
    for (uint32_t s = 1; s <= p->slots; s++) {
        struct agentic_cap *c = &p->caps[s];
        if (c->live && (c->rights & OUTBOUND_RIGHTS) != 0
            && !admits(&m->objects[c->object], p->taint)) {
            if (!cut_off(m, pd, s, c->rights & ~OUTBOUND_RIGHTS)) {
                ok = false;
            }
        }
    }
    return ok;
}

/* Take all access to a buffer from one domain, and with it the buffer's server. */
static bool evict(struct agentic_monitor *m, agentic_pd_id_t pd, agentic_object_id_t object)
{
    struct agentic_pd *p = &m->pds[pd];
    bool ok = true;

    for (uint32_t s = 1; s <= p->slots; s++) {
        struct agentic_cap *c = &p->caps[s];
        if (c->live && c->object == object && c->rights != 0) {
            if (agentic_plat_cut_off(pd, s, 0)) {
                c->rights = 0;
            } else {
                ok = false;
            }
        }
    }
    if (m->objects[object].mapped[pd] && !unmap(m, pd, object)) {
        ok = false;
    }
    return ok;
}

/* Take a buffer back from its previous client and wipe it. This runs for every
 * grant: skipping it would show who held the buffer before. */
static bool change_client(struct agentic_monitor *m, agentic_object_id_t object,
                          agentic_pd_id_t holder)
{
    const struct agentic_object *o = &m->objects[object];
    bool ok = true;

    for (uint32_t pd = 0; pd < m->pd_count; pd++) {
        if (pd != o->server && pd != holder
            && (o->mapped[pd] || holder_has(m, pd, object, AGENTIC_RIGHTS_ALL))) {
            bool failed_before = m->pds[pd].failed;
            bool evicted = evict(m, pd, object);
            /* A domain that had already failed stays stopped, which is no new failure. */
            if (!end(m, pd, false, evicted) && !(failed_before && evicted)) {
                ok = false;
            }
        }
    }
    if (!agentic_plat_wipe(object)) {
        ok = false;
    }
    return ok;
}

/* ------------------------------------------------------------------------
 * Issuing capabilities
 * --------------------------------------------------------------------- */

static struct agentic_reply issue(struct agentic_monitor *m, agentic_pd_id_t holder,
                                  agentic_object_id_t object, uint32_t rights, uint32_t badge)
{
    struct agentic_pd *p = &m->pds[holder];
    struct agentic_cap *c;
    uint32_t slot;

    if (p->slots >= AGENTIC_MAX_SLOTS) {
        return reply(AGENTIC_NO_SPACE, 0);
    }
    slot = p->slots + 1u;
    if (!agentic_plat_install(holder, slot, object, rights, badge)) {
        return reply(AGENTIC_KERNEL_ERROR, 0);
    }
    p->slots = slot;
    c = &p->caps[slot];
    c->live = true;
    c->object = object;
    c->rights = rights;
    c->issued = rights;
    c->badge = badge;
    return reply(AGENTIC_OK, slot);
}

static agentic_status_t use_badge(struct agentic_object *o, uint64_t badge)
{
    if (badge == 0 || badge > AGENTIC_MAX_BADGE) {
        return AGENTIC_DENIED;
    }
    if (o->badge_used[badge]) {
        return AGENTIC_BADGE_IN_USE;
    }
    o->badge_used[badge] = true;
    return AGENTIC_OK;
}

static bool valid_rights(uint32_t rights)
{
    return rights != 0 && (rights & ~AGENTIC_RIGHTS_ALL) == 0;
}

/* ------------------------------------------------------------------------
 * Operations
 * --------------------------------------------------------------------- */

/* Give a buffer's new grant its access, or remove the grant again. */
static agentic_status_t map_grant(struct agentic_monitor *m, agentic_pd_id_t holder,
                                  agentic_object_id_t object, uint32_t slot)
{
    if (agentic_plat_map(holder, object, memory_rights(m, holder, object))) {
        m->objects[object].mapped[holder] = true;
        return AGENTIC_OK;
    }
    if (!agentic_plat_revoke(holder, slot)) {
        return AGENTIC_CLEANUP_FAILED;
    }
    m->pds[holder].caps[slot].live = false;
    return AGENTIC_KERNEL_ERROR;
}

/* The part of a grant that follows the policy checks. The holder does not run, and so
 * reads nothing, until the monitor returns or a cut-off suspends it. Its taint is
 * raised before either. */
static struct agentic_reply give_memory(struct agentic_monitor *m, agentic_pd_id_t holder,
                                        agentic_object_id_t object, uint32_t rights, bool maps)
{
    struct agentic_reply r = issue(m, holder, object, rights, 0);

    if (r.status == AGENTIC_OK && maps) {
        agentic_status_t status = map_grant(m, holder, object, (uint32_t)r.value);
        if (status != AGENTIC_OK) {
            r = reply(status, 0);
        }
    }
    if (r.status == AGENTIC_OK && (rights & AGENTIC_RIGHT_READ) != 0) {
        if (!raise_taint(m, holder, m->objects[object].label)) {
            r.status = AGENTIC_CLEANUP_FAILED;
        }
    }
    if (!end(m, holder, false, r.status != AGENTIC_CLEANUP_FAILED) && r.status == AGENTIC_OK) {
        r.status = AGENTIC_CLEANUP_FAILED;
    }
    return r;
}

struct agentic_reply agentic_grant(struct agentic_monitor *m, agentic_pd_id_t holder,
                                   agentic_object_id_t object, uint32_t rights)
{
    const struct agentic_object *o;
    bool maps;

    if (holder >= m->pd_count || object >= m->object_count) {
        return reply(AGENTIC_NO_SUCH_OBJECT, 0);
    }
    if (!valid_rights(rights)) {
        return reply(AGENTIC_BAD_RIGHTS, 0);
    }
    o = &m->objects[object];
    if (!is_memory(o) || (rights & AGENTIC_RIGHT_CALL) != 0) {
        return reply(AGENTIC_DENIED, 0);
    }
    maps = o->kind == AGENTIC_KIND_BUFFER && (rights & MEMORY_RIGHTS) != 0;
    if (maps && holder != o->server) {
        if (!change_client(m, object, holder)) {
            return reply(AGENTIC_CLEANUP_FAILED, 0);
        }
    }
    if ((rights & AGENTIC_RIGHT_WRITE) != 0 && !admits(o, m->pds[holder].taint)) {
        return reply(AGENTIC_DENIED, 0);
    }
    return give_memory(m, holder, object, rights, maps);
}

struct agentic_reply agentic_mint(struct agentic_monitor *m, agentic_pd_id_t holder,
                                  agentic_object_id_t object, uint32_t rights, uint64_t badge)
{
    struct agentic_object *o;
    struct agentic_reply r;
    agentic_status_t status;

    if (holder >= m->pd_count || object >= m->object_count) {
        return reply(AGENTIC_NO_SUCH_OBJECT, 0);
    }
    if (!valid_rights(rights)) {
        return reply(AGENTIC_BAD_RIGHTS, 0);
    }
    o = &m->objects[object];
    if (o->kind != AGENTIC_KIND_TOOL) {
        return reply(AGENTIC_DENIED, 0);
    }
    status = use_badge(o, badge);
    if (status != AGENTIC_OK) {
        return reply(status, 0);
    }
    if ((rights & OUTBOUND_RIGHTS) != 0 && !admits(o, m->pds[holder].taint)) {
        return reply(AGENTIC_DENIED, 0);
    }
    r = issue(m, holder, object, rights, (uint32_t)badge);
    /* The holder does not run until this returns or a cut-off suspends it, so it
     * has made no call when its taint rises to cover the tool's replies. */
    if (r.status == AGENTIC_OK && (rights & AGENTIC_RIGHT_CALL) != 0) {
        if (!raise_taint(m, holder, o->label)) {
            r.status = AGENTIC_CLEANUP_FAILED;
        }
    }
    return r;
}

struct agentic_reply agentic_declassify(struct agentic_monitor *m, agentic_pd_id_t holder,
                                        agentic_object_id_t object, uint64_t badge)
{
    struct agentic_object *o;
    agentic_status_t status;

    if (holder >= m->pd_count || object >= m->object_count) {
        return reply(AGENTIC_NO_SUCH_OBJECT, 0);
    }
    o = &m->objects[object];
    if (o->kind != AGENTIC_KIND_SANITISER) {
        return reply(AGENTIC_DENIED, 0);
    }
    status = use_badge(o, badge);
    if (status != AGENTIC_OK) {
        return reply(status, 0);
    }
    return issue(m, holder, object, AGENTIC_RIGHT_CALL, (uint32_t)badge);
}

static bool valid_slot(const struct agentic_monitor *m, agentic_pd_id_t holder, uint32_t slot)
{
    return holder < m->pd_count && slot != 0 && slot <= m->pds[holder].slots
           && m->pds[holder].caps[slot].live;
}

struct agentic_reply agentic_narrow(struct agentic_monitor *m, agentic_pd_id_t holder,
                                    uint32_t slot, uint32_t rights)
{
    struct agentic_cap *c;
    uint32_t kept;
    uint32_t removed;
    bool wait;
    bool ok;

    if (!valid_slot(m, holder, slot)) {
        return reply(AGENTIC_NO_SUCH_SLOT, 0);
    }
    c = &m->pds[holder].caps[slot];
    /* Compared with what was issued: a refusal because of a cut-off would
     * leave the descendants in place, which their holders could see. */
    if ((rights & ~c->issued) != 0) {
        return reply(AGENTIC_BAD_RIGHTS, 0);
    }
    kept = rights & c->rights;
    removed = c->rights & ~kept;
    wait = must_wait(&m->objects[c->object], removed);
    ok = begin(m, holder, wait);
    if (agentic_plat_narrow(holder, slot, kept)) {
        c->rights = kept;
        c->issued = rights;
        if (removed != 0 && !clean_up(m, holder, c->object, c->badge, removed, kept)) {
            ok = false;
        }
    } else {
        ok = false;
    }
    ok = end(m, holder, wait, ok);
    return reply(ok ? AGENTIC_OK : AGENTIC_CLEANUP_FAILED, 0);
}

struct agentic_reply agentic_revoke(struct agentic_monitor *m, agentic_pd_id_t holder,
                                    uint32_t slot)
{
    struct agentic_cap *c;
    bool wait;
    bool ok;

    if (!valid_slot(m, holder, slot)) {
        return reply(AGENTIC_NO_SUCH_SLOT, 0);
    }
    c = &m->pds[holder].caps[slot];
    wait = must_wait(&m->objects[c->object], c->rights);
    ok = begin(m, holder, wait);
    if (agentic_plat_revoke(holder, slot)) {
        c->live = false;
        if (!clean_up(m, holder, c->object, c->badge, c->rights, 0)) {
            ok = false;
        }
    } else {
        ok = false;
    }
    ok = end(m, holder, wait, ok);
    return reply(ok ? AGENTIC_OK : AGENTIC_CLEANUP_FAILED, 0);
}

struct agentic_reply agentic_taint(struct agentic_monitor *m, agentic_pd_id_t holder,
                                   agentic_label_t labels)
{
    bool ok;

    if (holder >= m->pd_count) {
        return reply(AGENTIC_NO_SUCH_OBJECT, 0);
    }
    ok = raise_taint(m, holder, labels);
    return reply(ok ? AGENTIC_OK : AGENTIC_CLEANUP_FAILED, m->pds[holder].taint);
}

/* ------------------------------------------------------------------------
 * Set-up and requests
 * --------------------------------------------------------------------- */

void agentic_init(struct agentic_monitor *m)
{
    /* The caller provides zeroed memory, as static storage is. */
    m->pd_count = 0;
    m->object_count = 0;
}

bool agentic_add_pd(struct agentic_monitor *m)
{
    if (m->pd_count >= AGENTIC_MAX_PDS) {
        return false;
    }
    m->pd_count++;
    return true;
}

bool agentic_add_object(struct agentic_monitor *m, agentic_kind_t kind, agentic_label_t label,
                        agentic_label_t clearance, agentic_pd_id_t server)
{
    struct agentic_object *o;

    if (m->object_count >= AGENTIC_MAX_OBJECTS) {
        return false;
    }
    if (server != AGENTIC_NO_SERVER && server >= m->pd_count) {
        return false;
    }
    o = &m->objects[m->object_count];
    o->kind = kind;
    o->label = label;
    /* A sanitiser is trusted to declassify, so it admits every label. */
    o->clearance = kind == AGENTIC_KIND_SANITISER ? AGENTIC_LABEL_ALL : clearance;
    o->server = server;
    if (kind == AGENTIC_KIND_BUFFER && server != AGENTIC_NO_SERVER) {
        o->mapped[server] = true;
    }
    m->object_count++;
    return true;
}

/* How many arguments an operation takes, or 0 if there is no such operation. */
static uint32_t argument_count(uint64_t op)
{
    if (op == AGENTIC_OP_MINT) {
        return 4;
    }
    if (op == AGENTIC_OP_GRANT || op == AGENTIC_OP_NARROW || op == AGENTIC_OP_DECLASSIFY) {
        return 3;
    }
    if (op == AGENTIC_OP_REVOKE || op == AGENTIC_OP_TAINT) {
        return 2;
    }
    return 0;
}

struct agentic_reply agentic_dispatch(struct agentic_monitor *m, uint64_t op, const uint64_t *args,
                                      uint32_t count)
{
    uint32_t want = argument_count(op);

    if (want == 0 || count != want || args[0] > UINT32_MAX) {
        return reply(AGENTIC_BAD_REQUEST, 0);
    }
    if (op == AGENTIC_OP_TAINT) {
        return agentic_taint(m, (uint32_t)args[0], args[1]);
    }
    if (args[1] > UINT32_MAX) {
        return reply(AGENTIC_BAD_REQUEST, 0);
    }
    if (op == AGENTIC_OP_REVOKE) {
        return agentic_revoke(m, (uint32_t)args[0], (uint32_t)args[1]);
    }
    if (op == AGENTIC_OP_DECLASSIFY) {
        return agentic_declassify(m, (uint32_t)args[0], (uint32_t)args[1], args[2]);
    }
    if (args[2] > UINT32_MAX) {
        return reply(AGENTIC_BAD_REQUEST, 0);
    }
    if (op == AGENTIC_OP_GRANT) {
        return agentic_grant(m, (uint32_t)args[0], (uint32_t)args[1], (uint32_t)args[2]);
    }
    if (op == AGENTIC_OP_NARROW) {
        return agentic_narrow(m, (uint32_t)args[0], (uint32_t)args[1], (uint32_t)args[2]);
    }
    return agentic_mint(m, (uint32_t)args[0], (uint32_t)args[1], (uint32_t)args[2], args[3]);
}
