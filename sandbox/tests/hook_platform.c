/*
 * Host stand-in for the kernel that passes each call on to Python. test_attacks.py
 * uses it to run the monitor core together with the real tool servers.
 */

#include <string.h>

#include <agentic/core.h>
#include <agentic/platform.h>

enum hook { SUSPEND, RESUME, INSTALL, REVOKE, REPLACE, MAP, UNMAP, WIPE, ASK };
typedef bool (*hook_t)(uint32_t what, uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint32_t e);

static struct agentic_monitor monitor;
static hook_t hook;

bool agentic_plat_suspend(agentic_pd_id_t pd)
{
    return hook(SUSPEND, pd, 0, 0, 0, 0);
}

bool agentic_plat_resume(agentic_pd_id_t pd)
{
    return hook(RESUME, pd, 0, 0, 0, 0);
}

bool agentic_plat_install(agentic_pd_id_t holder, uint32_t slot, agentic_object_id_t object,
                          uint32_t rights, uint32_t badge)
{
    return hook(INSTALL, holder, slot, object, rights, badge);
}

bool agentic_plat_revoke(agentic_pd_id_t holder, uint32_t slot)
{
    return hook(REVOKE, holder, slot, 0, 0, 0);
}

bool agentic_plat_narrow(agentic_pd_id_t holder, uint32_t slot, uint32_t rights)
{
    return hook(REPLACE, holder, slot, rights, 0, 0);
}

bool agentic_plat_cut_off(agentic_pd_id_t holder, uint32_t slot, uint32_t rights)
{
    return hook(REPLACE, holder, slot, rights, 0, 0);
}

bool agentic_plat_map(agentic_pd_id_t pd, agentic_object_id_t object, uint32_t rights)
{
    return hook(MAP, pd, object, rights, 0, 0);
}

bool agentic_plat_unmap(agentic_pd_id_t pd, agentic_object_id_t object)
{
    return hook(UNMAP, pd, object, 0, 0, 0);
}

bool agentic_plat_wipe(agentic_object_id_t object)
{
    return hook(WIPE, object, 0, 0, 0, 0);
}

bool agentic_plat_ask_server(agentic_object_id_t endpoint, uint32_t badge, bool drain, bool abort)
{
    return hook(ASK, endpoint, badge, drain, abort, 0);
}

/* Called from Python. */

void hook_reset(hook_t to)
{
    memset(&monitor, 0, sizeof monitor);
    hook = to;
    agentic_init(&monitor);
}

bool hook_add_pd(void)
{
    return agentic_add_pd(&monitor);
}

bool hook_add_object(uint32_t kind, uint64_t label, uint64_t clearance, uint32_t server)
{
    return agentic_add_object(&monitor, (agentic_kind_t)kind, label, clearance, server);
}

uint32_t hook_request(uint64_t op, const uint64_t *args, uint32_t count, uint64_t *value)
{
    struct agentic_reply r = agentic_dispatch(&monitor, op, args, count);
    *value = r.value;
    return (uint32_t)r.status;
}

uint64_t hook_taint(uint32_t pd)
{
    return monitor.pds[pd].taint;
}
