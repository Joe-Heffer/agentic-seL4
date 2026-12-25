/*
 * agent: runs the agent loop and holds its context. Assumed fully compromised.
 *
 * SKELETON. Whether the loop is a small native program or a guest system is not
 * decided (#68). A scripted agent that carries out scenario steps comes first
 * (#64).
 */

#include <stdio.h>

#include <sel4/sel4.h>
#include <sel4utils/process.h>

int main(void)
{
    printf("agent: started\n");
    seL4_TCB_Suspend(SEL4UTILS_TCB_SLOT);
    return 0;
}
