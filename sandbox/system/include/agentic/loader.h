/*
 * What a root task uses to create the system before it becomes the monitor. Any
 * failure stops the system, since no domain has started.
 */

#ifndef AGENTIC_LOADER_H
#define AGENTIC_LOADER_H

#include <sel4/sel4.h>

#include <agentic/core.h>
#include <agentic/link.h>
#include <agentic/serve.h>

#define PRIORITY_SUPERVISOR (AGENTIC_PRIORITY_TOOL + 1)
#define PRIORITY_AGENT (AGENTIC_PRIORITY_TOOL - 1)

/* Set up the allocators. Call this first. */
void agentic_load_init(void);

/* An empty slot in the root task's CSpace, and a new endpoint in one. */
seL4_CPtr agentic_load_slot(void);
seL4_CPtr agentic_load_endpoint(void);

/* `extra_bits` is the size of a second CNode that the domain's addresses reach. */
void agentic_load_domain(agentic_pd_id_t pd, const char *name, const char *image, uint8_t priority,
                         seL4_CPtr fault, int extra_bits);
void agentic_load_give(agentic_pd_id_t pd, seL4_Word slot, seL4_CPtr cap, seL4_CapRights_t rights,
                       seL4_Word badge);
void agentic_load_accept_grants(agentic_pd_id_t pd);

/* Create a tool's endpoint, for a server that exists already, or with a new server.
 * Each returns the endpoint. */
seL4_CPtr agentic_load_tool(agentic_object_id_t object, agentic_pd_id_t server);
seL4_CPtr agentic_load_tool_server(agentic_pd_id_t pd, agentic_object_id_t object, const char *name,
                                   const char *image, seL4_CPtr reports);

/* A buffer that the domains in the bit mask can be granted. Its server has it from
 * the start. */
void agentic_load_buffer(agentic_object_id_t object, agentic_pd_id_t server, uint32_t domains,
                         seL4_Word vaddr);

/* A buffer that a tool server uses for the clients whose badges select it. Call this
 * once for each of the server's buffers, in the order that badges
 * select them (agentic/tool.h). */
void agentic_load_tool_buffer(agentic_object_id_t object, agentic_pd_id_t server, uint32_t domains,
                              seL4_Word vaddr);

/* A store that the domains in the bit mask can be granted. It has no server. Returns
 * the root task's own view of it, for longer contents. */
void *agentic_load_store(agentic_object_id_t object, uint32_t domains, seL4_Word vaddr,
                         seL4_Word first_word);

/* A page that a tool server writes and another domain reads, both from the start. */
void agentic_load_sink(agentic_pd_id_t server, agentic_pd_id_t reader);

/* The serial port that leads out of the system (agentic/uart.h), for one domain. `slot`
 * is used only where the port is a capability. The root task's own view is a `uart` as
 * the driver takes it. */
seL4_CPtr agentic_load_uart(void);
void agentic_load_give_uart(agentic_pd_id_t pd, seL4_Word slot, seL4_CPtr port);
seL4_Word agentic_load_view_uart(seL4_CPtr port);

/* Memory at a physical address that something outside the system knows, for one domain.
 * Take it before creating anything else, which could be put at that address. */
seL4_CPtr agentic_load_memory_at(seL4_Word paddr);
void agentic_load_give_memory(agentic_pd_id_t pd, seL4_CPtr frame, seL4_Word vaddr);

/* What wakes a domain that is at the far end of links. Returns the notification. */
seL4_CPtr agentic_load_events(agentic_pd_id_t pd);

/* The domain that owns the second serial port and its interrupt. Give it links to the
 * tool servers that use it, in the order of enum agentic_link_service. */
void agentic_load_network(agentic_pd_id_t pd, const char *name, const char *image,
                          seL4_CPtr reports);
void agentic_load_link(agentic_pd_id_t server, agentic_pd_id_t network,
                       enum agentic_link_service service);

seL4_CPtr agentic_load_tcb(agentic_pd_id_t pd);
void agentic_load_start(agentic_pd_id_t pd, bool tool);

#endif /* AGENTIC_LOADER_H */
