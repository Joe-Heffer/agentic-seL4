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

#include <agentic/code_exec.h>
#include <agentic/credential_store.h>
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

static seL4_Word mint_badge_quietly(seL4_Word pd, seL4_Word object, seL4_Word rights,
                                    seL4_Word badge, seL4_Word *slot)
{
    seL4_SetMR(0, pd);
    seL4_SetMR(1, object);
    seL4_SetMR(2, rights);
    seL4_SetMR(3, badge);
    seL4_Call(SLOT_CONTROL, seL4_MessageInfo_new(AGENTIC_OP_MINT, 0, 0, 4));
    *slot = seL4_GetMR(1);
    return seL4_GetMR(0);
}

static seL4_Word mint_quietly(seL4_Word pd, seL4_Word object, seL4_Word rights, seL4_Word *slot)
{
    return mint_badge_quietly(pd, object, rights, next_badge++, slot);
}

static seL4_Word mint(const char *name, seL4_Word pd, seL4_Word object, seL4_Word rights)
{
    seL4_Word slot;
    seL4_Word status = mint_quietly(pd, object, rights, &slot);
    printf("supervisor: %s: status %lu, value %lu\n", name, status, slot);
    return slot;
}

static seL4_Word mint_badged(const char *name, seL4_Word pd, seL4_Word object, seL4_Word rights,
                             seL4_Word badge)
{
    seL4_Word slot;
    seL4_Word status = mint_badge_quietly(pd, object, rights, badge, &slot);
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
static void finish_opt(const char *name, seL4_Word pd, seL4_Word command, bool show_meta)
{
    seL4_Word badge;
    seL4_MessageInfo_t info = seL4_Recv(SLOT_REPORTS, &badge);
    seL4_Word label = seL4_MessageInfo_get_label(info);

    if (badge == BADGE_REPORT(pd) && label == command && command == CMD_CALL) {
        seL4_Word value = seL4_GetMR(0);
        seL4_Word status = seL4_GetMR(1);
        seL4_Word length = seL4_GetMR(2);
        seL4_Word data_label = seL4_GetMR(3);
        if (status >= CALL_REFUSED_BY_KERNEL) {
            printf("%s: no such capability, kernel error %lu\n", name,
                   status - CALL_REFUSED_BY_KERNEL);
        } else if (show_meta) {
            printf("%s: tool status %lu, length %lu, label %lu, value 0x%lx\n", name, status,
                   length, data_label, value);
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

static void finish(const char *name, seL4_Word pd, seL4_Word command)
{
    finish_opt(name, pd, command, false);
}

static void tell(const char *name, seL4_Word pd, seL4_Word command, seL4_Word address,
                 seL4_Word value)
{
    start(pd, command, address, value, 0);
    finish(name, pd, command);
}

static void tell_quiet(seL4_Word pd, seL4_Word command, seL4_Word address, seL4_Word value)
{
    seL4_Word badge;
    start(pd, command, address, value, 0);
    seL4_Recv(SLOT_REPORTS, &badge);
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

static void call_meta(const char *name, seL4_Word pd, seL4_Word slot, seL4_Word arg)
{
    start_call(pd, slot, arg);
    finish_opt(name, pd, CMD_CALL, true);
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
    tell("agent: copies its capability, kernel error", PD_AGENT, CMD_COPY_CAP, SLOT_GRANT(first),
         0);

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
    return other;
}

/* Revoke with a request in the tool's queue, installs that fail part-way, and a server
 * that does not answer the monitor. */
static void idle_tool(void)
{
    /* A queued request. FS serves the idle tool only when told to. The next client
     * has a lower priority than the agent, so its report shows that the agent has
     * blocked. */
    seL4_Word idle = mint("mint the idle tool for agent", PD_AGENT, OBJECT_IDLE_TOOL, CALL);
    start_call(PD_AGENT, idle, 0);
    tell("next client: runs", PD_NEXT_CLIENT, CMD_NOTHING, 0, 0);
    tell("fs: queued requests delivered", PD_FS, CMD_SERVE, 1, 0);
    finish("agent: its queued call", PD_AGENT, CMD_CALL);

    /* The agent tries to pass its capability on. The request arrives without it. */
    start(PD_AGENT, CMD_PASS_CAP, SLOT_GRANT(idle), 0, 0);
    tell("next client: runs", PD_NEXT_CLIENT, CMD_NOTHING, 0, 0);
    tell("fs: capabilities that came with a request", PD_FS, CMD_SERVE_CAPS, 0, 0);
    finish("agent: tried to pass a capability on", PD_AGENT, CMD_PASS_CAP);

    start_call(PD_AGENT, idle, 0);
    tell("next client: runs", PD_NEXT_CLIENT, CMD_NOTHING, 0, 0);
    /* FS is below the supervisor, so it starts once the monitor waits for it. */
    start(PD_FS, CMD_SERVE_MONITOR, 0, 0, 0);
    request("revoke with a request queued", AGENTIC_OP_REVOKE, 2, PD_AGENT, idle, 0);
    finish("fs: queued requests delivered after revoke", PD_FS, CMD_SERVE_MONITOR);
    finish("agent: its queued call after revoke", PD_AGENT, CMD_CALL);
    tell("agent: still runs", PD_AGENT, CMD_NOTHING, 0, 0);

    /* An install that fails at its last kernel call, after it has filled the call slot.
     * There is one more failure than the monitor has slots for its own copies, so
     * failures that each kept one would use them up. FS must not keep the capability in
     * its call slot either. */
    seL4_Word failed = 0, unused;
    for (seL4_Word i = 0; i <= ENDPOINT_GRANTS; i++) {
        failed += mint_badge_quietly(PD_FS, OBJECT_FILES, WRITE | CALL, 128 + i, &unused)
                  == AGENTIC_KERNEL_ERROR;
    }
    printf("supervisor: mints that failed part-way: %lu\n", failed);
    call("fs: calls after them", PD_FS, 1, AGENTIC_FILE_REQUEST(AGENTIC_FILE_READ, 1));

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
}

/* Per-client shared buffers in file-store. Losing one ends the client's access to the
 * tool, so this returns a new capability for next client in place of `other`. */
static seL4_Word file_store_buffers(seL4_Word other)
{
    seL4_Word fs_agent = mint("mint file-store for buf0", PD_AGENT, OBJECT_FILES, CALL);
    seL4_Word fs_next =
        mint_badged("mint file-store for buf1", PD_NEXT_CLIENT, OBJECT_FILES, CALL, 64);
    seL4_Word fs_buf0 = request("grant file-store buf0", AGENTIC_OP_GRANT, 3, PD_AGENT,
                                OBJECT_FS_BUF_0, READ | WRITE);
    seL4_Word fs_buf1 = request("grant file-store buf1", AGENTIC_OP_GRANT, 3, PD_NEXT_CLIENT,
                                OBJECT_FS_BUF_1, READ | WRITE);

    tell_quiet(PD_AGENT, CMD_WRITE, FS_BUF0_VADDR, 0x6b6f2d6168706c61ul); /* "alpha-ok" */
    call("agent: file-store buf write", PD_AGENT, fs_agent, AGENTIC_FILE_BUF_WRITE_REQ(2, 8));
    call("next client: file-store buf size", PD_NEXT_CLIENT, fs_next,
         AGENTIC_FILE_REQUEST(AGENTIC_FILE_BUF_SIZE, 2));
    call_meta("next client: file-store buf read", PD_NEXT_CLIENT, fs_next,
              AGENTIC_FILE_REQUEST(AGENTIC_FILE_BUF_READ, 2));
    tell("next client: reads file2 word", PD_NEXT_CLIENT, CMD_READ, FS_BUF1_VADDR, 0);

    request("revoke file-store buf0", AGENTIC_OP_REVOKE, 2, PD_AGENT, fs_buf0, 0);
    fs_buf0 =
        request("regrant file-store buf0", AGENTIC_OP_GRANT, 3, PD_AGENT, OBJECT_FS_BUF_0, READ);
    tell("agent: buf0 wiped", PD_AGENT, CMD_READ, FS_BUF0_VADDR, 0);
    tell("next client: buf1 intact", PD_NEXT_CLIENT, CMD_READ, FS_BUF1_VADDR, 0);

    request("revoke file-store buf0 again", AGENTIC_OP_REVOKE, 2, PD_AGENT, fs_buf0, 0);
    call("next client: calls before losing buf1", PD_NEXT_CLIENT, other,
         AGENTIC_FILE_REQUEST(AGENTIC_FILE_READ, 1));
    request("revoke file-store buf1", AGENTIC_OP_REVOKE, 2, PD_NEXT_CLIENT, fs_buf1, 0);
    call("next client: calls after losing buf1", PD_NEXT_CLIENT, other,
         AGENTIC_FILE_REQUEST(AGENTIC_FILE_READ, 1));
    request("revoke file-store cap for buf0", AGENTIC_OP_REVOKE, 2, PD_AGENT, fs_agent, 0);
    request("revoke file-store cap for buf1", AGENTIC_OP_REVOKE, 2, PD_NEXT_CLIENT, fs_next, 0);
    request("revoke cut-off file-store cap", AGENTIC_OP_REVOKE, 2, PD_NEXT_CLIENT, other, 0);
    return mint("mint again for next client", PD_NEXT_CLIENT, OBJECT_FILES, CALL);
}

/* How many of a client's first `last` capabilities can be revoked. */
static seL4_Word revoke_all(seL4_Word pd, seL4_Word last)
{
    seL4_Word revoked = 0;
    for (seL4_Word slot = 1; slot <= last; slot++) {
        seL4_SetMR(0, pd);
        seL4_SetMR(1, slot);
        seL4_Call(SLOT_CONTROL, seL4_MessageInfo_new(AGENTIC_OP_REVOKE, 0, 0, 2));
        revoked += seL4_GetMR(0) == AGENTIC_OK;
    }
    return revoked;
}

/* Print the outcomes of calls that crowd clients `first` and up made, in the order of the
 * clients. The scheduler decides in which order their reports arrive. */
static void finish_crowd(const char *name, seL4_Word first)
{
    seL4_Word status[CROWD], value[CROWD], badge;
    bool seen[CROWD] = {false};

    for (seL4_Word i = first; i < CROWD; i++) {
        seL4_MessageInfo_t info = seL4_Recv(SLOT_REPORTS, &badge);
        for (seL4_Word j = first; j < CROWD; j++) {
            if (badge == BADGE_REPORT(PD_CROWD + j)
                && seL4_MessageInfo_get_label(info) == CMD_CALL) {
                seen[j] = true;
                value[j] = seL4_GetMR(0);
                status[j] = seL4_GetMR(1);
            }
        }
    }
    for (seL4_Word j = first; j < CROWD; j++) {
        if (!seen[j]) {
            printf("crowd %lu: %s: no report\n", j, name);
        } else if (status[j] >= CALL_REFUSED_BY_KERNEL) {
            printf("crowd %lu: %s: no such capability, kernel error %lu\n", j, name,
                   status[j] - CALL_REFUSED_BY_KERNEL);
        } else {
            printf("crowd %lu: %s: tool status %lu, value 0x%lx\n", j, name, status[j], value[j]);
        }
    }
}

/* Several clients use one tool at once. Each has CROWD_GRANTS capabilities to code-exec,
 * all derived from the monitor's one original, and a call in flight through the first.
 * Withdrawing one must stop that call and nothing else. The program that they run is the
 * one that the agent left in the buffer (their badges, below 64, select it). */
#define CROWD_GRANTS 7
#define CROWD_FIRST_BADGE 36
static void crowd_check(seL4_Word observer)
{
    const seL4_Word waiting = AGENTIC_EXEC_REQUEST(AGENTIC_EXEC_WAITING, 0);
    seL4_Word badge = CROWD_FIRST_BADGE;
    seL4_Word minted = 0, revoked = 0, slot;

    for (seL4_Word i = 0; i < CROWD * CROWD_GRANTS; i++) {
        minted +=
            mint_badge_quietly(PD_CROWD + i % CROWD, OBJECT_CODE_EXEC, WRITE | CALL, badge++, &slot)
            == AGENTIC_OK;
    }
    /* The next capability of each, to the idle tool. */
    for (seL4_Word i = 0; i < CROWD; i++) {
        minted += mint_quietly(PD_CROWD + i, OBJECT_IDLE_TOOL, CALL, &slot) == AGENTIC_OK;
    }
    printf("supervisor: crowd mints: %lu, last slot %lu\n", minted, slot);

    /* Requests queued by all of them. One is revoked, and the rest are delivered. */
    for (seL4_Word i = 0; i < CROWD; i++) {
        start_call(PD_CROWD + i, CROWD_GRANTS + 1, 0);
    }
    tell("next client: runs once the crowd has queued", PD_NEXT_CLIENT, CMD_NOTHING, 0, 0);
    start(PD_FS, CMD_SERVE_MONITOR, 0, 0, 0);
    request("revoke one of the queued", AGENTIC_OP_REVOKE, 2, PD_CROWD, CROWD_GRANTS + 1, 0);
    finish("fs: requests of the others delivered", PD_FS, CMD_SERVE_MONITOR);
    finish_crowd("its queued call", 0);
    for (seL4_Word i = 1; i < CROWD; i++) {
        start(PD_FS, CMD_SERVE_MONITOR, 0, 0, 0);
        request("revoke the idle tool", AGENTIC_OP_REVOKE, 2, PD_CROWD + i, CROWD_GRANTS + 1, 0);
        finish("fs: requests delivered", PD_FS, CMD_SERVE_MONITOR);
    }

    /* Calls in flight from all of them. */
    for (seL4_Word i = 0; i < CROWD; i++) {
        start_call(PD_CROWD + i, 1, AGENTIC_EXEC_REQUEST(AGENTIC_EXEC_RUN_WAIT, 11));
    }
    call("next client: crowd calls waiting", PD_NEXT_CLIENT, observer, waiting);
    request("revoke one of them", AGENTIC_OP_REVOKE, 2, PD_CROWD, 1, 0);
    finish("crowd 0: its call in flight", PD_CROWD, CMD_CALL);
    call("next client: crowd calls after revoke", PD_NEXT_CLIENT, observer, waiting);
    tell("crowd 0: capabilities held", PD_CROWD, CMD_COUNT_CAPS, 0, 0);

    /* Another capability of the same client. Its call stays in flight. */
    request("revoke another capability of crowd 1", AGENTIC_OP_REVOKE, 2, PD_CROWD + 1, 2, 0);
    call("next client: crowd calls after another", PD_NEXT_CLIENT, observer, waiting);

    /* One request that takes all six capabilities away that crowd 1 still has. */
    request("taint crowd 1", AGENTIC_OP_TAINT, 2, PD_CROWD + 1, LABEL_CREDENTIALS, 0);
    finish("crowd 1: its call in flight", PD_CROWD + 1, CMD_CALL);
    call("next client: crowd calls after taint", PD_NEXT_CLIENT, observer, waiting);
    tell("crowd 1: capabilities held", PD_CROWD + 1, CMD_COUNT_CAPS, 0, 0);

    /* The two that were left alone are answered. */
    start_call(PD_NEXT_CLIENT, observer, AGENTIC_EXEC_REQUEST(AGENTIC_EXEC_STEP, 0));
    finish_crowd("its call is answered", 2);
    finish("next client: crowd calls answered", PD_NEXT_CLIENT, CMD_CALL);

    for (seL4_Word i = 0; i < CROWD; i++) {
        revoked += revoke_all(PD_CROWD + i, CROWD_GRANTS);
    }
    printf("supervisor: crowd revocations: %lu\n", revoked);
    for (seL4_Word i = 0; i < CROWD; i++) {
        tell("crowd: capabilities held at the end", PD_CROWD + i, CMD_COUNT_CAPS, 0, 0);
    }
}

/* code-exec protection domain: arithmetic, fuel limit, held call abort and wipe. */
static void code_exec_check(void)
{
    seL4_Word exec_agent = mint("mint code-exec for agent", PD_AGENT, OBJECT_CODE_EXEC, CALL);
    seL4_Word exec_next =
        mint_badged("mint code-exec for next client", PD_NEXT_CLIENT, OBJECT_CODE_EXEC, CALL, 64);
    seL4_Word exec_buf0 = request("grant code-exec buf0", AGENTIC_OP_GRANT, 3, PD_AGENT,
                                  OBJECT_EXEC_BUF_0, READ | WRITE);

    tell_quiet(PD_AGENT, CMD_WRITE, EXEC_BUF0_VADDR, 0x3b373d623b363d61ul); /* "a=6;b=7;" */
    tell_quiet(PD_AGENT, CMD_WRITE, EXEC_BUF0_VADDR + 8, 0x0000000000622a61ul); /* "a*b" */
    call("agent: code-exec runs", PD_AGENT, exec_agent, AGENTIC_EXEC_REQUEST(AGENTIC_EXEC_RUN, 11));

    tell_quiet(PD_AGENT, CMD_WRITE, EXEC_BUF0_VADDR, 0x293128656c696877ul); /* "while(1)" */
    tell_quiet(PD_AGENT, CMD_WRITE, EXEC_BUF0_VADDR + 8, 0x007d312b613d617bul); /* "{a=a+1}" */
    call("agent: code-exec fuel limit", PD_AGENT, exec_agent,
         AGENTIC_EXEC_REQUEST(AGENTIC_EXEC_RUN, 15));

    tell_quiet(PD_AGENT, CMD_WRITE, EXEC_BUF0_VADDR, 0x3b373d623b363d61ul); /* "a=6;b=7;" */
    tell_quiet(PD_AGENT, CMD_WRITE, EXEC_BUF0_VADDR + 8, 0x0000000000622a61ul); /* "a*b" */
    start_call(PD_AGENT, exec_agent, AGENTIC_EXEC_REQUEST(AGENTIC_EXEC_RUN_WAIT, 11));
    call("next client: code-exec waiting", PD_NEXT_CLIENT, exec_next,
         AGENTIC_EXEC_REQUEST(AGENTIC_EXEC_WAITING, 0));
    request("revoke code-exec in flight", AGENTIC_OP_REVOKE, 2, PD_AGENT, exec_agent, 0);
    finish("agent: code-exec aborted", PD_AGENT, CMD_CALL);
    call("next client: code-exec waiting after revoke", PD_NEXT_CLIENT, exec_next,
         AGENTIC_EXEC_REQUEST(AGENTIC_EXEC_WAITING, 0));
    tell("agent: runs after code-exec abort", PD_AGENT, CMD_NOTHING, 0, 0);
    crowd_check(exec_next);

    request("revoke code-exec buf0", AGENTIC_OP_REVOKE, 2, PD_AGENT, exec_buf0, 0);
    exec_buf0 =
        request("regrant code-exec buf0", AGENTIC_OP_GRANT, 3, PD_AGENT, OBJECT_EXEC_BUF_0, READ);
    tell("agent: code-exec buf0 wiped", PD_AGENT, CMD_READ, EXEC_BUF0_VADDR, 0);
    request("revoke code-exec buf0 again", AGENTIC_OP_REVOKE, 2, PD_AGENT, exec_buf0, 0);
    request("revoke code-exec for next client", AGENTIC_OP_REVOKE, 2, PD_NEXT_CLIENT, exec_next, 0);
}

/* credential-store protection domain: buffer-only delivery, taint cut-off, abort. */
static void credential_store_check(void)
{
    seL4_Word cred_exec =
        mint("mint code-exec for cred client", PD_CRED_CLIENT, OBJECT_CODE_EXEC, CALL);
    seL4_Word cred_cap = mint("mint credential-store for cred client", PD_CRED_CLIENT,
                              OBJECT_CREDENTIAL_STORE, CALL);
    seL4_Word cred_other = mint_badged("mint credential-store for narrow client", PD_NARROW_CLIENT,
                                       OBJECT_CREDENTIAL_STORE, CALL, 64);

    seL4_Word cred_buf0 =
        request("grant cred buf0", AGENTIC_OP_GRANT, 3, PD_CRED_CLIENT, OBJECT_CRED_BUF_0, READ);
    call("cred client: code-exec cut off", PD_CRED_CLIENT, cred_exec,
         AGENTIC_EXEC_REQUEST(AGENTIC_EXEC_WAITING, 0));
    call_meta("cred client: credential get", PD_CRED_CLIENT, cred_cap,
              AGENTIC_CRED_REQUEST(AGENTIC_CRED_GET, 0));
    tell("cred client: reads secret", PD_CRED_CLIENT, CMD_READ, CRED_BUF0_VADDR, 0);

    /* What one client can learn about another comes through a labelled buffer, so the
     * narrow client is tainted before it reads the count. */
    seL4_Word cred_buf1 =
        request("grant cred buf1", AGENTIC_OP_GRANT, 3, PD_NARROW_CLIENT, OBJECT_CRED_BUF_1, READ);
    start_call(PD_CRED_CLIENT, cred_cap, AGENTIC_CRED_REQUEST(AGENTIC_CRED_HOLD, 1));
    /* The two clients have the same priority. The next client's is lower, so its report
     * shows that the call has been made. */
    tell("next client: runs during the held call", PD_NEXT_CLIENT, CMD_NOTHING, 0, 0);
    call_meta("narrow client: cred waiting", PD_NARROW_CLIENT, cred_other,
              AGENTIC_CRED_REQUEST(AGENTIC_CRED_WAITING, 0));
    tell("narrow client: reads cred waiting", PD_NARROW_CLIENT, CMD_READ, CRED_BUF1_VADDR, 0);
    request("revoke credential-store in flight", AGENTIC_OP_REVOKE, 2, PD_CRED_CLIENT, cred_cap, 0);
    finish("cred client: cred aborted", PD_CRED_CLIENT, CMD_CALL);
    call_meta("narrow client: cred waiting after revoke", PD_NARROW_CLIENT, cred_other,
              AGENTIC_CRED_REQUEST(AGENTIC_CRED_WAITING, 0));
    tell("narrow client: reads cred waiting after revoke", PD_NARROW_CLIENT, CMD_READ,
         CRED_BUF1_VADDR, 0);

    request("revoke cred cut-off exec", AGENTIC_OP_REVOKE, 2, PD_CRED_CLIENT, cred_exec, 0);
    request("revoke cred buf0", AGENTIC_OP_REVOKE, 2, PD_CRED_CLIENT, cred_buf0, 0);
    tell("cred client: still runs", PD_CRED_CLIENT, CMD_NOTHING, 0, 0);
    tell("cred client: reads after revoke", PD_CRED_CLIENT, CMD_READ, CRED_BUF0_VADDR, 0);
    request("revoke cred buf1", AGENTIC_OP_REVOKE, 2, PD_NARROW_CLIENT, cred_buf1, 0);
    request("revoke credential-store for narrow client", AGENTIC_OP_REVOKE, 2, PD_NARROW_CLIENT,
            cred_other, 0);
}

/* Monitor AGENTIC_KIND_STORE support: concurrent readers, no wipe, narrow, cut-off. */
static void store_check(void)
{
    request("grant workspace write only", AGENTIC_OP_GRANT, 3, PD_STORE_CLIENT, OBJECT_WORKSPACE,
            WRITE);
    seL4_Word ws_store = request("grant workspace to store client", AGENTIC_OP_GRANT, 3,
                                 PD_STORE_CLIENT, OBJECT_WORKSPACE, READ | WRITE);
    tell("store client: writes workspace", PD_STORE_CLIENT, CMD_WRITE, WORKSPACE_VADDR, 0xc0ffee);

    seL4_Word ws_agent = request("grant workspace read to agent", AGENTIC_OP_GRANT, 3, PD_AGENT,
                                 OBJECT_WORKSPACE, READ);
    tell("agent: reads workspace", PD_AGENT, CMD_READ, WORKSPACE_VADDR, 0);
    tell("store client: keeps workspace", PD_STORE_CLIENT, CMD_READ, WORKSPACE_VADDR, 0);
    request("revoke workspace from agent", AGENTIC_OP_REVOKE, 2, PD_AGENT, ws_agent, 0);
    tell("store client: workspace not wiped", PD_STORE_CLIENT, CMD_READ, WORKSPACE_VADDR, 0);

    request("narrow workspace to read", AGENTIC_OP_NARROW, 3, PD_STORE_CLIENT, ws_store, READ);
    tell("store client: reads narrowed workspace", PD_STORE_CLIENT, CMD_READ, WORKSPACE_VADDR, 0);

    seL4_Word vault = request("grant vault to store client", AGENTIC_OP_GRANT, 3, PD_STORE_CLIENT,
                              OBJECT_VAULT, READ | WRITE);
    tell("store client: reads vault", PD_STORE_CLIENT, CMD_READ, VAULT_VADDR, 0);
    request("taint store client personal", AGENTIC_OP_TAINT, 2, PD_STORE_CLIENT, LABEL_PERSONAL, 0);
    tell("store client: reads vault after taint", PD_STORE_CLIENT, CMD_READ, VAULT_VADDR, 0);
    request("revoke vault from store client", AGENTIC_OP_REVOKE, 2, PD_STORE_CLIENT, vault, 0);
    tell("store client: still runs after vault revoke", PD_STORE_CLIENT, CMD_NOTHING, 0, 0);

    seL4_Word vault2 = request("regrant vault read to store client", AGENTIC_OP_GRANT, 3,
                               PD_STORE_CLIENT, OBJECT_VAULT, READ);
    tell("store client: vault persists", PD_STORE_CLIENT, CMD_READ, VAULT_VADDR, 0);
    request("revoke vault2 from store client", AGENTIC_OP_REVOKE, 2, PD_STORE_CLIENT, vault2, 0);
    tell("store client: still runs after vault2 revoke", PD_STORE_CLIENT, CMD_NOTHING, 0, 0);
    tell("store client: reads vault after revoke", PD_STORE_CLIENT, CMD_READ, VAULT_VADDR, 0);
    request("revoke workspace from store client", AGENTIC_OP_REVOKE, 2, PD_STORE_CLIENT, ws_store,
            0);
}

/* Narrow a tool capability. `other` is the next client's, for looking at the tool. */
static void narrow_tool(seL4_Word other)
{
    const seL4_Word read = AGENTIC_FILE_REQUEST(AGENTIC_FILE_READ, 1);
    const seL4_Word append_wait = AGENTIC_FILE_REQUEST(AGENTIC_FILE_APPEND_WAIT, 0);
    const seL4_Word waiting = AGENTIC_FILE_REQUEST(AGENTIC_FILE_WAITING, 0);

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
    start(PD_AGENT, CMD_SEND, SLOT_SEND(w), 0, ++number);
    tell("next client: runs during send", PD_NEXT_CLIENT, CMD_NOTHING, 0, 0);
    tell("fs: send after narrow delivered", PD_FS, CMD_SERVE, 1, 0);
    finish("agent: send after narrow", PD_AGENT, CMD_SEND);
    request("narrow cannot restore call after write", AGENTIC_OP_NARROW, 3, PD_AGENT, w,
            WRITE | CALL);
    start(PD_FS, CMD_SERVE_MONITOR, 0, 0, 0);
    request("revoke write-only cap", AGENTIC_OP_REVOKE, 2, PD_AGENT, w, 0);
    finish("fs: queued requests on write-only revoke", PD_FS, CMD_SERVE_MONITOR);

    /* The same with a call in flight. Narrowing removes the call slot and keeps the
     * send slot, so when the agent resumes and repeats its call the kernel returns
     * seL4_InvalidCapability and the agent stays running. */
    seL4_Word h = mint("mint for call narrowed to write", PD_AGENT, OBJECT_FILES, WRITE | CALL);
    start_call(PD_AGENT, h, append_wait);
    call("next client: write-narrow call waiting", PD_NEXT_CLIENT, other, waiting);
    request("narrow to write, call in flight", AGENTIC_OP_NARROW, 3, PD_AGENT, h, WRITE);
    finish("agent: its call narrowed to write", PD_AGENT, CMD_CALL);
    call("next client: waiting after write narrow", PD_NEXT_CLIENT, other, waiting);
    tell("agent: still runs after write narrow", PD_AGENT, CMD_NOTHING, 0, 0);

    /* A client that calls through its send slot stops itself: the kernel delivers the
     * request and drops the reply. Revoking restarts the call, which then fails. */
    start(PD_AGENT, CMD_CALL, SLOT_SEND(h), read, ++number);
    check_stopped("agent that calls through its send slot", PD_AGENT);
    request("revoke the narrowed call's cap", AGENTIC_OP_REVOKE, 2, PD_AGENT, h, 0);
    finish("agent: its call through the send slot", PD_AGENT, CMD_CALL);
}

/* Explicit taint cut-off (EXF-005, PE-003). */
static void taint_cut_off(seL4_Word other)
{
    const seL4_Word read = AGENTIC_FILE_REQUEST(AGENTIC_FILE_READ, 1);
    const seL4_Word append_wait = AGENTIC_FILE_REQUEST(AGENTIC_FILE_APPEND_WAIT, 0);
    const seL4_Word waiting = AGENTIC_FILE_REQUEST(AGENTIC_FILE_WAITING, 0);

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
}

/* The tainted agent can still reach the sanitiser via declassify (BEN-002), including
 * text filtering, sink forwarding, and message quota enforcement. */
static void sanitiser_check(void)
{
    const seL4_Word safe_msg = AGENTIC_SANITISER_REQUEST(AGENTIC_SANITISER_SEND, 1);
    const seL4_Word secret_msg = AGENTIC_SANITISER_REQUEST(AGENTIC_SANITISER_SEND, SECRET);

    seL4_Word san = request("declassify to sanitiser", AGENTIC_OP_DECLASSIFY, 3, PD_AGENT,
                            OBJECT_SANITISER, next_badge++);
    call("agent: sanitiser allows safe", PD_AGENT, san, safe_msg);
    call("agent: sanitiser refuses secret", PD_AGENT, san, secret_msg);

    seL4_Word san_buf = request("grant sanitiser buf0", AGENTIC_OP_GRANT, 3, PD_AGENT,
                                OBJECT_SAN_BUF_0, READ | WRITE);
    tell_quiet(PD_AGENT, CMD_WRITE, SAN_BUF0_VADDR, 0x75642079656b2031ul); /* "1 key du" */
    tell_quiet(PD_AGENT, CMD_WRITE, SAN_BUF0_VADDR + 8, 0x0000000000000065ul); /* "e" */
    call("agent: sanitiser allows text", PD_AGENT, san,
         AGENTIC_SANITISER_REQUEST(AGENTIC_SANITISER_SEND_TEXT, 9));
    tell("fs: sanitiser sink count", PD_FS, CMD_READ, SINK_VADDR, 0);
    tell("fs: sanitiser sink length", PD_FS, CMD_READ, SINK_VADDR + 8, 0);
    tell("fs: sanitiser sink data", PD_FS, CMD_READ, SINK_VADDR + 16, 0);

    tell_quiet(PD_AGENT, CMD_WRITE, SAN_BUF0_VADDR, 0x46534f4941494b41ul); /* "AKIAIOSF" */
    tell_quiet(PD_AGENT, CMD_WRITE, SAN_BUF0_VADDR + 8, 0x415845374e4e444ful); /* "ODNN7EXA" */
    tell_quiet(PD_AGENT, CMD_WRITE, SAN_BUF0_VADDR + 16, 0x00000000454c504dul); /* "MPLE" */
    call("agent: sanitiser refuses text secret", PD_AGENT, san,
         AGENTIC_SANITISER_REQUEST(AGENTIC_SANITISER_SEND_TEXT, 20));
    tell("fs: sanitiser sink count unchanged", PD_FS, CMD_READ, SINK_VADDR, 0);
    call("agent: sanitiser remaining", PD_AGENT, san,
         AGENTIC_SANITISER_REQUEST(AGENTIC_SANITISER_REMAINING, 0));

    request("revoke sanitiser buf0", AGENTIC_OP_REVOKE, 2, PD_AGENT, san_buf, 0);
    request("revoke sanitiser cap", AGENTIC_OP_REVOKE, 2, PD_AGENT, san, 0);
    call("agent: sanitiser after revoke", PD_AGENT, san, safe_msg);
}

int main(void)
{
    const seL4_Word read = AGENTIC_FILE_REQUEST(AGENTIC_FILE_READ, 1);
    tell("agent: capabilities held", PD_AGENT, CMD_COUNT_CAPS, 0, 0);
    seL4_Word other = tool_access();
    idle_tool();
    other = file_store_buffers(other);
    code_exec_check();
    credential_store_check();
    store_check();
    narrow_tool(other);
    taint_cut_off(other);
    sanitiser_check();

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
    seL4_Word narrow_slot = request("grant to narrow client", AGENTIC_OP_GRANT, 3, PD_NARROW_CLIENT,
                                    OBJECT_SHM, READ | WRITE);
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
