/*
 * What the monitor core needs from the kernel and from tool servers.
 *
 * Two implementations: src/platform_sel4.c, and sandbox/tests/fake_platform.c
 * for host tests. Each function returns true on success. On failure it must
 * leave the capability it was asked to change as it was.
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
 * holder's CSpace: `map` gives access. `badge` is 0 for a buffer or store. */
bool agentic_plat_install(agentic_pd_id_t holder, uint32_t slot, agentic_object_id_t object,
                          uint32_t rights, uint32_t badge);

/* Remove the capability and everything derived from it. For a buffer this only
 * forgets the grant: the core calls `unmap` or `map` next to take the access
 * away. */
bool agentic_plat_revoke(agentic_pd_id_t holder, uint32_t slot);

/* Remove everything derived from the capability, and reduce its rights. For a
 * buffer the core calls `unmap` or `map` next, as for `revoke`. */
bool agentic_plat_narrow(agentic_pd_id_t holder, uint32_t slot, uint32_t rights);

/* Reduce the holder's own rights and keep what was derived from them. For a
 * buffer the core calls `unmap` or `map` next, as for `revoke`. */
bool agentic_plat_cut_off(agentic_pd_id_t holder, uint32_t slot, uint32_t rights);

/* Buffers, through the frame capability that the monitor keeps for the domain.
 * `map` runs after `install`, and when a domain loses some of its rights. It
 * replaces the domain's mapping with one that has exactly these rights: those of
 * all its live grants together. It fails for write without read, which the
 * hardware does not offer. */
bool agentic_plat_map(agentic_pd_id_t pd, agentic_object_id_t object, uint32_t rights);
bool agentic_plat_unmap(agentic_pd_id_t pd, agentic_object_id_t object);
bool agentic_plat_wipe(agentic_object_id_t object);

/* Clean-up steps 4 and 5: ask the server, and wait a limited time for its
 * acknowledgement (sandbox/tools/include/agentic/tool.h). */
bool agentic_plat_drain(agentic_object_id_t endpoint, uint32_t badge);
bool agentic_plat_abort(agentic_object_id_t endpoint, uint32_t badge);

#endif /* AGENTIC_PLATFORM_H */
