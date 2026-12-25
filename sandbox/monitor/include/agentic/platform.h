/*
 * What the monitor core needs from the kernel and from tool servers.
 *
 * Two implementations: src/platform_sel4.c, and sandbox/tests/fake_platform.c
 * for host tests. Each function returns true on success. On failure it leaves
 * the capability it was asked to change as it was, or with less access if only
 * the first of several kernel calls worked.
 */

#ifndef AGENTIC_PLATFORM_H
#define AGENTIC_PLATFORM_H

#include <stdbool.h>
#include <stdint.h>

#include <agentic/monitor.h>

/* Clean-up steps 1 and 6: every thread of the domain. */
bool agentic_plat_suspend(agentic_pd_id_t pd);
bool agentic_plat_resume(agentic_pd_id_t pd);

/* For an endpoint, make the monitor's intermediate copy for this grant and
 * derive the holder's capability from it. A buffer needs no capability in the
 * holder's CSpace: `map` gives access. `badge` is 0 for a buffer or store.
 * Fails for a right that seL4 cannot give safely: `grant` on anything, and `read`
 * on an endpoint, where it would let the holder receive other clients' messages. */
bool agentic_plat_install(agentic_pd_id_t holder, uint32_t slot, agentic_object_id_t object,
                          uint32_t rights, uint32_t badge);

/* Remove the capability, everything derived from it, and messages that the
 * kernel holds from senders still blocked on an endpoint. */
bool agentic_plat_revoke(agentic_pd_id_t holder, uint32_t slot);

/* Remove everything derived from the capability, and reduce its rights. */
bool agentic_plat_narrow(agentic_pd_id_t holder, uint32_t slot, uint32_t rights);

/* Reduce the holder's own rights and keep what was derived from them. */
bool agentic_plat_cut_off(agentic_pd_id_t holder, uint32_t slot, uint32_t rights);

/* Buffers. `map` runs after `install`, and replaces the domain's mapping with one
 * that has exactly these rights. It fails for write without read, which the
 * hardware does not offer. */
bool agentic_plat_map(agentic_pd_id_t pd, agentic_object_id_t object, uint32_t rights);
bool agentic_plat_unmap(agentic_pd_id_t pd, agentic_object_id_t object);
bool agentic_plat_wipe(agentic_object_id_t object);

/* Clean-up steps 4 (`drain`) and 5 (`abort`), or one of them: ask the server, and
 * wait a limited time for its acknowledgement (sandbox/tools/include/agentic/tool.h).
 * The core suspends the client first. No other function here lets another domain
 * run. */
bool agentic_plat_ask_server(agentic_object_id_t endpoint, uint32_t badge, bool drain,
                             bool abort);

#endif /* AGENTIC_PLATFORM_H */
