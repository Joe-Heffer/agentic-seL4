/*
 * supervisor: decides which requests to send to the monitor.
 *
 * SKELETON. A fixed sequence for `make sandbox-check`. First tools: grant, call and
 * revoke one, with requests queued and calls in flight, then narrow, cut-off and
 * the sanitiser. Then a buffer: grant it, revoke it, narrow it and give it to
 * another client, after scenario RC-001. The policy
 * engine replaces it (#68). Outside the trusted base for safety: the monitor's
 * invariants hold whatever is requested here.
 */

#include <stdio.h>

#include <sel4/sel4.h>

#include <agentic/file_store.h>
#include <agentic/monitor.h>
#include <agentic/sanitiser.h>
#include <agentic/system.h>
#include <agentic/tool.h>

#define SECRET 0x5ec4e7ul
#define READ AGENTIC_RIGHT_READ
#define WRITE AGENTIC_RIGHT_WRITE
#define CALL AGENTIC_RIGHT_CALL
#define GRANT AGENTIC_RIGHT_GRANT

static seL4_Word next_badge = 1;

static seL4_Word mint_quietly(seL4_Word pd, seL4_Word object, seL4_Word rights, seL4_Word *slot)
{
    seL4_SetMR(0, pd);
    seL4_SetMR(1, object);
    seL4_SetMR(2, rights);
    seL4_SetMR(3, next_badge++);
    seL4_Call(SLOT_CONTROL, seL4_MessageInfo_new(AGENTIC_OP_MINT, 0, 0, 4));
    *slot = seL4_GetMR(1);
    return seL4_GetMR(0);
}

static seL4_Word mint(const char *name, seL4_Word pd, seL4_Word object, seL4_Word rights)
{
    seL4_Word slot;
    seL4_Word status = mint_quietly(pd, object, rights, &slot);
    printf("supervisor: %s: status %lu, value %lu\n", name, status, slot);
    return slot;
}

static seL4_Word request(const char *name, agentic_op_t op, seL4_Word count, seL4_Word a,
                         seL4_Word b, seL4_Word c)
{
    seL4_SetMR(0, a);
    seL4_SetMR(1, b);
    seL4_SetMR(2, c);
    seL4_Call(SLOT_CONTROL, seL4_MessageInfo_new(op, 0, 0, count));
    seL4_Word status = seL4_GetMR(0);
    seL4_Word value = seL4_GetMR(1);
    printf("supervisor: %s: status %lu, value %lu\n", name, status, value);
    return value;
}

static void start(seL4_Word pd, seL4_Word command, seL4_Word a, seL4_Word b, seL4_Word c)
{
    seL4_SetMR(0, a);
    seL4_SetMR(1, b);
    seL4_SetMR(2, c);
    seL4_Send(SLOT_COMMANDS_TO(pd), seL4_MessageInfo_new(command, 0, 0, 3));
}

/* Print the outcome of a command. A domain that faults stays stopped, so send it
 * nothing more. */
static void finish(const char *name, seL4_Word pd, seL4_Word command)
{
    seL4_Word badge;
    seL4_MessageInfo_t info = seL4_Recv(SLOT_REPORTS, &badge);
    seL4_Word label = seL4_MessageInfo_get_label(info);

    if (badge == BADGE_REPORT(pd) && label == command && command == CMD_CALL) {
        seL4_Word value = seL4_GetMR(0);
        seL4_Word status = seL4_GetMR(1);
        if (status >= CALL_REFUSED_BY_KERNEL) {
            printf("%s: no such capability, kernel error %lu\n", name,
                   status - CALL_REFUSED_BY_KERNEL);
        } else {
            printf("%s: tool status %lu, value 0x%lx\n", name, status, value);
        }
    } else if (badge == BADGE_REPORT(pd) && label == command) {
        printf("%s: 0x%lx\n", name, seL4_GetMR(0));
    } else if (badge == BADGE_FAULT(pd) && label == seL4_Fault_VMFault) {
        printf("%s: fault at 0x%lx\n", name, seL4_GetMR(seL4_VMFault_Addr));
    } else {
        printf("%s: unexpected message, badge %lu, label %lu\n", name, badge, label);
    }
}

static void tell(const char *name, seL4_Word pd, seL4_Word command, seL4_Word address,
                 seL4_Word value)
{
    start(pd, command, address, value, 0);
    finish(name, pd, command);
}

/* Each client numbers its requests from 1 for each capability. This script uses one
 * count for all of them, which only ever rises. */
static seL4_Word number;

static void start_call(seL4_Word pd, seL4_Word slot, seL4_Word arg)
{
    start(pd, CMD_CALL, SLOT_GRANT(slot), arg, ++number);
}

static void call(const char *name, seL4_Word pd, seL4_Word slot, seL4_Word arg)
{
    start_call(pd, slot, arg);
    finish(name, pd, CMD_CALL);
}

/* Is a domain stopped? The next client has a lower priority than the others, so if
 * the domain could run, its report would arrive before the next client's. */
static void check_stopped(const char *name, seL4_Word pd)
{
    seL4_Word badge = 0;
    seL4_NBSend(SLOT_COMMANDS_TO(pd), seL4_MessageInfo_new(CMD_NOTHING, 0, 0, 0));
    start(PD_NEXT_CLIENT, CMD_NOTHING, 0, 0, 0);
    seL4_Recv(SLOT_REPORTS, &badge);
    printf("%s: %s\n", name, badge == BADGE_REPORT(PD_NEXT_CLIENT) ? "stopped" : "runs");
}

/* The slice for the file store: grant, call, revoke. Returns next client's cap so
 * later checks can test narrow, taint cut-off and automatic cut-off on buffer grant. */
static seL4_Word tool_access(void)
{
    const seL4_Word read = AGENTIC_FILE_REQUEST(AGENTIC_FILE_READ, 1);
    const seL4_Word append = AGENTIC_FILE_REQUEST(AGENTIC_FILE_APPEND, 0);
    const seL4_Word append_wait = AGENTIC_FILE_REQUEST(AGENTIC_FILE_APPEND_WAIT, 0);
    const seL4_Word waiting = AGENTIC_FILE_REQUEST(AGENTIC_FILE_WAITING, 0);

    call("agent: calls before the grant", PD_AGENT, 1, read);

    /* seL4's grant right would let the agent pass capabilities on, and its read
     * right would let it receive other clients' requests. */
    mint("mint with the grant right", PD_AGENT, OBJECT_FILES, CALL | GRANT);
    mint("mint with the read right", PD_AGENT, OBJECT_FILES, CALL | READ);

    seL4_Word first = mint("mint for agent", PD_AGENT, OBJECT_FILES, CALL);
    seL4_Word other = mint("mint for next client", PD_NEXT_CLIENT, OBJECT_FILES, CALL);
    call("agent: calls after the grant", PD_AGENT, first, read);
    call("next client: calls", PD_NEXT_CLIENT, other, read);
    tell("agent: capabilities held after the grant", PD_AGENT, CMD_COUNT_CAPS, 0, 0);
    tell("agent: copies its capability, kernel error", PD_AGENT, CMD_COPY_CAP, SLOT_GRANT(first), 0);

    /* Revoking one capability suspends the agent, which repeats a call it has in
     * flight on another. The tool adds one entry to the log for it, not two. */
    seL4_Word second = mint("second mint for agent", PD_AGENT, OBJECT_FILES, CALL);
    start_call(PD_AGENT, first, append_wait);
    call("next client: calls waiting", PD_NEXT_CLIENT, other, waiting);
    request("revoke the agent's second", AGENTIC_OP_REVOKE, 2, PD_AGENT, second, 0);
    call("next client: calls waiting after it", PD_NEXT_CLIENT, other, waiting);
    start_call(PD_NEXT_CLIENT, other, append);
    finish("agent: its call is answered", PD_AGENT, CMD_CALL);
    finish("next client: adds entry 2", PD_NEXT_CLIENT, CMD_CALL);

    /* Revoke while a call is in flight: entry 3 is the agent's, and entry 4 is not. */
    start_call(PD_AGENT, first, append_wait);
    call("next client: calls waiting", PD_NEXT_CLIENT, other, waiting);
    request("revoke with a call in flight", AGENTIC_OP_REVOKE, 2, PD_AGENT, first, 0);
    finish("agent: its call in flight", PD_AGENT, CMD_CALL);
    call("next client: calls waiting after it", PD_NEXT_CLIENT, other, waiting);
    call("next client: adds entry 4", PD_NEXT_CLIENT, other, append);
    call("agent: calls after revoke", PD_AGENT, first, read);
    tell("agent: capabilities held after revoke", PD_AGENT, CMD_COUNT_CAPS, 0, 0);
    call("next client: still calls", PD_NEXT_CLIENT, other, read);

    /* A queued request. FS serves the idle tool only when told to. The next client
     * has a lower priority than the agent, so its report shows that the agent has
     * blocked. */
    seL4_Word idle = mint("mint the idle tool for agent", PD_AGENT, OBJECT_IDLE_TOOL, CALL);
    start_call(PD_AGENT, idle, 0);
    tell("next client: runs", PD_NEXT_CLIENT, CMD_NOTHING, 0, 0);
    tell("fs: queued requests delivered", PD_FS, CMD_SERVE, 1, 0);
    finish("agent: its queued call", PD_AGENT, CMD_CALL);
    start_call(PD_AGENT, idle, 0);
    tell("next client: runs", PD_NEXT_CLIENT, CMD_NOTHING, 0, 0);
    /* FS is below the supervisor, so it starts once the monitor waits for it. */
    start(PD_FS, CMD_SERVE_MONITOR, 0, 0, 0);
    request("revoke with a request queued", AGENTIC_OP_REVOKE, 2, PD_AGENT, idle, 0);
    finish("fs: queued requests delivered after revoke", PD_FS, CMD_SERVE_MONITOR);
    finish("agent: its queued call after revoke", PD_AGENT, CMD_CALL);
    tell("agent: still runs", PD_AGENT, CMD_NOTHING, 0, 0);

    /* An install that fails at its second kernel call. The monitor has 4 slots for its
     * own copies, so 5 failures that each kept one would use them up. */
    seL4_Word failed = 0, unused;
    for (int i = 0; i < 5; i++) {
        failed += mint_quietly(PD_FS, OBJECT_FILES, CALL, &unused) == AGENTIC_KERNEL_ERROR;
    }
    printf("supervisor: mints that failed part-way: %lu\n", failed);

    /* A server that does not answer. This also needs a slot. */
    seL4_Word spare = mint("mint after them", PD_SPARE_CLIENT, OBJECT_IDLE_TOOL, CALL);
    request("revoke, server silent", AGENTIC_OP_REVOKE, 2, PD_SPARE_CLIENT, spare, 0);
    check_stopped("spare client", PD_SPARE_CLIENT);

    /* The same server answers the next message. */
    idle = mint("mint the idle tool again", PD_AGENT, OBJECT_IDLE_TOOL, CALL);
    start(PD_FS, CMD_SERVE_MONITOR, 0, 0, 0);
    request("revoke, server answers again", AGENTIC_OP_REVOKE, 2, PD_AGENT, idle, 0);
    finish("fs: queued requests delivered", PD_FS, CMD_SERVE_MONITOR);
    tell("agent: still runs", PD_AGENT, CMD_NOTHING, 0, 0);

    return other;
}

/* Tool narrow, explicit taint cut-off (EXF-005, PE-003) and declassify (BEN-002). */
static void narrow_and_taint(seL4_Word other)
{
    const seL4_Word read = AGENTIC_FILE_REQUEST(AGENTIC_FILE_READ, 1);
    const seL4_Word append_wait = AGENTIC_FILE_REQUEST(AGENTIC_FILE_APPEND_WAIT, 0);
    const seL4_Word waiting = AGENTIC_FILE_REQUEST(AGENTIC_FILE_WAITING, 0);
    const seL4_Word safe_msg = AGENTIC_SANITISER_REQUEST(AGENTIC_SANITISER_SEND, 1);
    const seL4_Word secret_msg = AGENTIC_SANITISER_REQUEST(AGENTIC_SANITISER_SEND, SECRET);

    /* Narrow a tool capability to no rights while a call is in flight (RC-004). */
    seL4_Word s = mint("mint for narrow", PD_AGENT, OBJECT_FILES, WRITE | CALL);
    request("narrow adding read", AGENTIC_OP_NARROW, 3, PD_AGENT, s, READ | CALL);
    start_call(PD_AGENT, s, append_wait);
    call("next client: narrow call waiting", PD_NEXT_CLIENT, other, waiting);
    request("narrow to no rights", AGENTIC_OP_NARROW, 3, PD_AGENT, s, 0);
    finish("agent: narrowed call in flight", PD_AGENT, CMD_CALL);
    call("next client: waiting after narrow", PD_NEXT_CLIENT, other, waiting);
    tell("agent: still runs after narrow", PD_AGENT, CMD_NOTHING, 0, 0);
    request("narrow cannot restore call", AGENTIC_OP_NARROW, 3, PD_AGENT, s, CALL);
    request("revoke narrowed cap", AGENTIC_OP_REVOKE, 2, PD_AGENT, s, 0);

    /* Narrow WRITE | CALL to WRITE: the capability stays and one-way Send works.
     * The agent has no call in flight here; the next part has one. */
    seL4_Word w = mint("mint for write narrow", PD_AGENT, OBJECT_IDLE_TOOL, WRITE | CALL);
    start(PD_FS, CMD_SERVE_MONITOR, 0, 0, 0);
    request("narrow to write only", AGENTIC_OP_NARROW, 3, PD_AGENT, w, WRITE);
    finish("fs: queued requests on write narrow", PD_FS, CMD_SERVE_MONITOR);
    tell("agent: caps after write narrow", PD_AGENT, CMD_COUNT_CAPS, 0, 0);
    start(PD_AGENT, CMD_SEND, SLOT_GRANT(w), 0, ++number);
    tell("next client: runs during send", PD_NEXT_CLIENT, CMD_NOTHING, 0, 0);
    tell("fs: send after narrow delivered", PD_FS, CMD_SERVE, 1, 0);
    finish("agent: send after narrow", PD_AGENT, CMD_SEND);
    request("narrow cannot restore call after write", AGENTIC_OP_NARROW, 3, PD_AGENT, w,
            WRITE | CALL);
    start(PD_FS, CMD_SERVE_MONITOR, 0, 0, 0);
    request("revoke write-only cap", AGENTIC_OP_REVOKE, 2, PD_AGENT, w, 0);
    finish("fs: queued requests on write-only revoke", PD_FS, CMD_SERVE_MONITOR);

    /* The same with a call in flight. The agent makes the call again when it resumes,
     * and the kernel stops a caller that has no grant-reply right. Taking `write`
     * away as well restarts it, and the call then fails. */
    seL4_Word h = mint("mint for call narrowed to write", PD_AGENT, OBJECT_FILES, WRITE | CALL);
    start_call(PD_AGENT, h, append_wait);
    call("next client: write-narrow call waiting", PD_NEXT_CLIENT, other, waiting);
    request("narrow to write, call in flight", AGENTIC_OP_NARROW, 3, PD_AGENT, h, WRITE);
    check_stopped("agent with a call narrowed to write", PD_AGENT);
    call("next client: waiting after write narrow", PD_NEXT_CLIENT, other, waiting);
    request("narrow the rest away", AGENTIC_OP_NARROW, 3, PD_AGENT, h, 0);
    finish("agent: its call narrowed to write", PD_AGENT, CMD_CALL);
    request("revoke the stopped call's cap", AGENTIC_OP_REVOKE, 2, PD_AGENT, h, 0);

    /* Declassify refuses non-sanitisers, and mint refuses sanitisers. */
    request("declassify non-sanitiser", AGENTIC_OP_DECLASSIFY, 3, PD_AGENT, OBJECT_FILES,
            next_badge++);
    mint("mint on sanitiser", PD_AGENT, OBJECT_SANITISER, CALL);

    /* Explicit taint cuts off an in-flight call and refuses a fresh mint. */
    seL4_Word t = mint("mint for taint cut-off", PD_AGENT, OBJECT_FILES, CALL);
    start_call(PD_AGENT, t, append_wait);
    call("next client: cut-off call waiting", PD_NEXT_CLIENT, other, waiting);
    request("taint agent with credentials", AGENTIC_OP_TAINT, 2, PD_AGENT, LABEL_CREDENTIALS, 0);
    finish("agent: cut-off call in flight", PD_AGENT, CMD_CALL);
    call("next client: waiting after cut-off", PD_NEXT_CLIENT, other, waiting);
    call("agent: calls after cut-off", PD_AGENT, t, read);
    tell("agent: still runs after cut-off", PD_AGENT, CMD_NOTHING, 0, 0);
    mint("mint file-store while tainted", PD_AGENT, OBJECT_FILES, CALL);
    request("taint with empty set", AGENTIC_OP_TAINT, 2, PD_AGENT, 0, 0);
    request("narrow after cut-off", AGENTIC_OP_NARROW, 3, PD_AGENT, t, CALL);
    call("agent: calls after narrow of cut-off", PD_AGENT, t, read);
    request("revoke cut-off cap", AGENTIC_OP_REVOKE, 2, PD_AGENT, t, 0);

    /* Tainted agent can still reach the sanitiser via declassify. */
    seL4_Word san = request("declassify to sanitiser", AGENTIC_OP_DECLASSIFY, 3, PD_AGENT,
                            OBJECT_SANITISER, next_badge++);
    call("agent: sanitiser allows safe", PD_AGENT, san, safe_msg);
    call("agent: sanitiser refuses secret", PD_AGENT, san, secret_msg);
    request("revoke sanitiser cap", AGENTIC_OP_REVOKE, 2, PD_AGENT, san, 0);
    call("agent: sanitiser after revoke", PD_AGENT, san, safe_msg);
}

int main(void)
{
    const seL4_Word read = AGENTIC_FILE_REQUEST(AGENTIC_FILE_READ, 1);
    tell("agent: capabilities held", PD_AGENT, CMD_COUNT_CAPS, 0, 0);
    seL4_Word other = tool_access();
    narrow_and_taint(other);

    /* The hardware has no write-only mapping, so this is refused for now. */
    request("grant write only", AGENTIC_OP_GRANT, 3, PD_AGENT, OBJECT_SHM, WRITE);

    seL4_Word slot =
        request("grant to agent", AGENTIC_OP_GRANT, 3, PD_AGENT, OBJECT_SHM, READ | WRITE);
    tell("agent: writes", PD_AGENT, CMD_WRITE, BUFFER_VADDR, SECRET);
    tell("fs: reads", PD_FS, CMD_READ, BUFFER_VADDR, 0);

    /* The server's view shows the wipe before any other grant could cause one. */
    request("revoke from agent", AGENTIC_OP_REVOKE, 2, PD_AGENT, slot, 0);
    tell("fs: reads after revoke", PD_FS, CMD_READ, BUFFER_VADDR, 0);
    tell("agent: still runs", PD_AGENT, CMD_NOTHING, 0, 0);
    tell("agent: reads after revoke", PD_AGENT, CMD_READ, BUFFER_VADDR, 0);

    /* Narrow a buffer from READ | WRITE to READ on a separate client. */
    seL4_Word narrow_slot = request("grant to narrow client", AGENTIC_OP_GRANT, 3,
                                    PD_NARROW_CLIENT, OBJECT_SHM, READ | WRITE);
    tell("narrow client: writes", PD_NARROW_CLIENT, CMD_WRITE, BUFFER_VADDR, SECRET);
    tell("fs: reads from narrow client", PD_FS, CMD_READ, BUFFER_VADDR, 0);
    request("narrow buffer to read only", AGENTIC_OP_NARROW, 3, PD_NARROW_CLIENT, narrow_slot,
            READ);
    tell("narrow client: reads after narrow", PD_NARROW_CLIENT, CMD_READ, BUFFER_VADDR, 0);
    tell("narrow client: writes after narrow", PD_NARROW_CLIENT, CMD_WRITE, BUFFER_VADDR, 0);

    /* Granting the labelled buffer to next client takes it from narrow client,
     * wipes it, taints next client and cuts off its tool capability. */
    request("grant to next client", AGENTIC_OP_GRANT, 3, PD_NEXT_CLIENT, OBJECT_SHM, READ | WRITE);
    tell("next client: reads", PD_NEXT_CLIENT, CMD_READ, BUFFER_VADDR, 0);
    call("next client: tool cut off on buffer grant", PD_NEXT_CLIENT, other, read);
    request("revoke cut-off cap from next client", AGENTIC_OP_REVOKE, 2, PD_NEXT_CLIENT, other, 0);
    tell("next client: writes", PD_NEXT_CLIENT, CMD_WRITE, BUFFER_VADDR, 0x1234);
    tell("fs: reads from next client", PD_FS, CMD_READ, BUFFER_VADDR, 0);

    /* Raising taint above the buffer's label cuts off write and keeps read. */
    request("taint of next client", AGENTIC_OP_TAINT, 2, PD_NEXT_CLIENT, LABEL_PERSONAL, 0);
    tell("next client: reads after taint", PD_NEXT_CLIENT, CMD_READ, BUFFER_VADDR, 0);
    tell("next client: writes after taint", PD_NEXT_CLIENT, CMD_WRITE, BUFFER_VADDR, SECRET);

    request("malformed", AGENTIC_OP_TAINT, 1, PD_AGENT, 0, 0);
    printf("supervisor: done\n");
    for (;;) {
        seL4_Recv(SLOT_REPORTS, NULL);
    }
}
