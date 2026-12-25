/*
 * Entry point shared by every tool server: one request at a time.
 *
 * SKELETON. A server that keeps calls in flight, which clean-up step 5 needs,
 * has to save the reply capability and keep receiving. How that works depends
 * on the kernel configuration (issue #62).
 */

#include <stdio.h>
#include <stdlib.h>

#include <sel4/sel4.h>

#include <agentic/tool.h>

int main(int argc, char **argv)
{
    seL4_Word badge;
    seL4_CPtr endpoint;
    seL4_MessageInfo_t info;

    if (argc < 1) {
        printf("%s: no endpoint given\n", agentic_this_tool.name);
        return 1;
    }
    endpoint = (seL4_CPtr)strtoul(argv[0], NULL, 10);
    info = seL4_Recv(endpoint, &badge);
    for (;;) {
        uint64_t arg = seL4_MessageInfo_get_length(info) > 0 ? seL4_GetMR(0) : 0;
        struct agentic_tool_reply r =
            agentic_tool_dispatch(&agentic_this_tool, badge, seL4_MessageInfo_get_label(info), arg);
        seL4_SetMR(0, r.status);
        seL4_SetMR(1, r.length);
        seL4_SetMR(2, r.label);
        info = seL4_ReplyRecv(endpoint, seL4_MessageInfo_new(0, 0, 0, 3), &badge);
    }
}
