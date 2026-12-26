/*
 * The kernel calls on pages, which seL4 names differently on each architecture.
 */

#ifndef AGENTIC_ARCH_H
#define AGENTIC_ARCH_H

#include <sel4/sel4.h>

/* Map a frame as cacheable memory, as every other view of it is. On Arm nothing can
 * run code from it either. seL4 has no such attribute on x86-64. */
static inline seL4_Error agentic_arch_map(seL4_CPtr frame, seL4_CPtr vspace, seL4_Word vaddr,
                                          seL4_CapRights_t rights)
{
#ifdef CONFIG_ARCH_ARM
    return seL4_ARM_Page_Map(frame, vspace, vaddr, rights,
                             seL4_ARM_Default_VMAttributes | seL4_ARM_ExecuteNever);
#else
    return seL4_X86_Page_Map(frame, vspace, vaddr, rights, seL4_X86_Default_VMAttributes);
#endif
}

static inline seL4_Error agentic_arch_unmap(seL4_CPtr frame)
{
#ifdef CONFIG_ARCH_ARM
    return seL4_ARM_Page_Unmap(frame);
#else
    return seL4_X86_Page_Unmap(frame);
#endif
}

#endif /* AGENTIC_ARCH_H */
