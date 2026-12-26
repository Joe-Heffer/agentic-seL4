/*
 * Request loop: decode a message from the control endpoint, run it, reply.
 * Reply registers: status, then the slot or taint that monitor.h names.
 */

#include <agentic/serve.h>

#define MAX_ARGS 4u

void agentic_serve(struct agentic_monitor *m, seL4_CPtr control)
{
    seL4_Word badge;
    seL4_MessageInfo_t info = seL4_Recv(control, &badge);

    for (;;) {
        uint64_t args[MAX_ARGS] = {0};
        seL4_Word count = seL4_MessageInfo_get_length(info);
        struct agentic_reply r = {AGENTIC_BAD_REQUEST, 0};

        if (count <= MAX_ARGS) {
            for (seL4_Word i = 0; i < count; i++) {
                args[i] = seL4_GetMR((int)i);
            }
            r = agentic_dispatch(m, seL4_MessageInfo_get_label(info), args, (uint32_t)count);
        }
        seL4_SetMR(0, r.status);
        seL4_SetMR(1, r.value);
        info = seL4_ReplyRecv(control, seL4_MessageInfo_new(0, 0, 0, 2), &badge);
    }
}
