/*
 * Host stand-in for the kernel, used by test_core.py through ctypes. It keeps
 * just enough state to compare with the reference model, and can be told to
 * fail one call.
 */

#include <string.h>

#include <agentic/core.h>
#include <agentic/platform.h>

static struct agentic_monitor monitor;
static bool dirty[AGENTIC_MAX_OBJECTS];
static uint32_t access[AGENTIC_MAX_OBJECTS][AGENTIC_MAX_PDS]; /* what the page tables allow */
static bool running[AGENTIC_MAX_PDS];
static uint32_t queued[AGENTIC_MAX_OBJECTS][AGENTIC_MAX_BADGE + 1u];
static uint32_t inflight[AGENTIC_MAX_OBJECTS][AGENTIC_MAX_BADGE + 1u];
static uint32_t suspends;     /* calls to agentic_plat_suspend */
static uint32_t clients[AGENTIC_MAX_OBJECTS][AGENTIC_MAX_BADGE + 1u]; /* who holds a badge */
static uint32_t unsafe_waits; /* waits for a server while the client could run */
static uint32_t fail_after; /* 0: never; n: the nth call from now fails */

static bool step(void)
{
    if (fail_after == 0) {
        return true;
    }
    fail_after--;
    return fail_after != 0;
}

bool agentic_plat_suspend(agentic_pd_id_t pd)
{
    if (!step()) {
        return false;
    }
    suspends++;
    running[pd] = false;
    return true;
}

bool agentic_plat_resume(agentic_pd_id_t pd)
{
    if (!step()) {
        return false;
    }
    running[pd] = true;
    return true;
}

bool agentic_plat_install(agentic_pd_id_t holder, uint32_t slot, agentic_object_id_t object,
                          uint32_t rights, uint32_t badge)
{
    (void)slot, (void)rights;
    if (!step()) {
        return false;
    }
    clients[object][badge] = holder;
    return true;
}

bool agentic_plat_revoke(agentic_pd_id_t holder, uint32_t slot)
{
    (void)holder, (void)slot;
    return step();
}

bool agentic_plat_narrow(agentic_pd_id_t holder, uint32_t slot, uint32_t rights)
{
    (void)holder, (void)slot, (void)rights;
    return step();
}

bool agentic_plat_cut_off(agentic_pd_id_t holder, uint32_t slot, uint32_t rights)
{
    (void)holder, (void)slot, (void)rights;
    return step();
}

bool agentic_plat_map(agentic_pd_id_t pd, agentic_object_id_t object, uint32_t rights)
{
    if (!step()) {
        return false;
    }
    access[object][pd] = rights;
    return true;
}

bool agentic_plat_unmap(agentic_pd_id_t pd, agentic_object_id_t object)
{
    if (!step()) {
        return false;
    }
    access[object][pd] = 0;
    return true;
}

bool agentic_plat_wipe(agentic_object_id_t object)
{
    if (!step()) {
        return false;
    }
    dirty[object] = false;
    return true;
}

bool agentic_plat_ask_server(agentic_object_id_t endpoint, uint32_t badge, bool drain, bool abort)
{
    unsafe_waits += running[clients[endpoint][badge]];
    if (!step()) {
        return false;
    }
    if (drain) {
        queued[endpoint][badge] = 0;
    }
    if (abort) {
        inflight[endpoint][badge] = 0;
    }
    return true;
}

/* Control and observation, called from Python. */

void fake_reset(void)
{
    memset(&monitor, 0, sizeof monitor);
    memset(dirty, 0, sizeof dirty);
    memset(access, 0, sizeof access);
    memset(queued, 0, sizeof queued);
    memset(inflight, 0, sizeof inflight);
    memset(running, 1, sizeof running);
    memset(clients, 0, sizeof clients);
    suspends = 0;
    unsafe_waits = 0;
    fail_after = 0;
    agentic_init(&monitor);
}

bool fake_add_pd(void)
{
    return agentic_add_pd(&monitor);
}

bool fake_add_object(uint32_t kind, uint64_t label, uint64_t clearance, uint32_t server)
{
    return agentic_add_object(&monitor, (agentic_kind_t)kind, label, clearance, server);
}

uint32_t fake_request(uint64_t op, const uint64_t *args, uint32_t count, uint64_t *value)
{
    struct agentic_reply r = agentic_dispatch(&monitor, op, args, count);
    *value = r.value;
    return (uint32_t)r.status;
}

void fake_fail_after(uint32_t calls)
{
    fail_after = calls;
}

void fake_write(uint32_t object)
{
    dirty[object] = true;
}

void fake_queue(uint32_t object, uint32_t badge)
{
    queued[object][badge]++;
}

void fake_hold(uint32_t object, uint32_t badge)
{
    inflight[object][badge]++;
}

uint64_t fake_taint(uint32_t pd)
{
    return monitor.pds[pd].taint;
}

uint32_t fake_suspends(void)
{
    return suspends;
}

uint32_t fake_unsafe_waits(void)
{
    return unsafe_waits;
}

bool fake_running(uint32_t pd)
{
    return running[pd];
}

bool fake_failed(uint32_t pd)
{
    return monitor.pds[pd].failed;
}

uint32_t fake_slots(uint32_t pd)
{
    return monitor.pds[pd].slots;
}

bool fake_live(uint32_t pd, uint32_t slot)
{
    return monitor.pds[pd].caps[slot].live;
}

uint32_t fake_rights(uint32_t pd, uint32_t slot)
{
    return monitor.pds[pd].caps[slot].rights;
}

bool fake_mapped(uint32_t object, uint32_t pd)
{
    return monitor.objects[object].mapped[pd];
}

uint32_t fake_access(uint32_t object, uint32_t pd)
{
    return access[object][pd];
}

bool fake_dirty(uint32_t object)
{
    return dirty[object];
}

uint32_t fake_queued(uint32_t object, uint32_t badge)
{
    return queued[object][badge];
}

uint32_t fake_inflight(uint32_t object, uint32_t badge)
{
    return inflight[object][badge];
}
