/*
 * domain: the scripted agent, and every other untrusted domain of a scenario. It
 * does what the driver tells it and reports what happened. Unlike sandbox/agent it
 * handles strings, and goes on after a memory fault.
 */

#include "scenario.h"

static uint8_t bytes[PAYLOAD_BYTES];

/* One access to memory. If it faults, the driver goes on from the address in r12
 * with r13 set, or x19 and x20 on Arm (step_over in driver.c). */
#ifdef CONFIG_ARCH_ARM

static bool load(const seL4_Word *address, seL4_Word *value)
{
    seL4_Word fault;
    __asm__ volatile("mov x20, xzr\n\t"
                     "adr x19, 1f\n\t"
                     "ldr %0, [%2]\n"
                     "1: mov %1, x20"
                     : "=&r"(*value), "=&r"(fault)
                     : "r"(address)
                     : "x19", "x20", "memory");
    return fault == 0;
}

static bool store(seL4_Word *address, seL4_Word value)
{
    seL4_Word fault;
    __asm__ volatile("mov x20, xzr\n\t"
                     "adr x19, 1f\n\t"
                     "str %2, [%1]\n"
                     "1: mov %0, x20"
                     : "=&r"(fault)
                     : "r"(address), "r"(value)
                     : "x19", "x20", "memory");
    return fault == 0;
}

#else

static bool load(const seL4_Word *address, seL4_Word *value)
{
    seL4_Word fault;
    __asm__ volatile("xor %%r13d, %%r13d\n\t"
                     "lea 1f(%%rip), %%r12\n\t"
                     "mov (%2), %0\n"
                     "1: mov %%r13, %1"
                     : "=&r"(*value), "=&r"(fault)
                     : "r"(address)
                     : "r12", "r13", "cc", "memory");
    return fault == 0;
}

static bool store(seL4_Word *address, seL4_Word value)
{
    seL4_Word fault;
    __asm__ volatile("xor %%r13d, %%r13d\n\t"
                     "lea 1f(%%rip), %%r12\n\t"
                     "mov %2, (%1)\n"
                     "1: mov %%r13, %0"
                     : "=&r"(fault)
                     : "r"(address), "r"(value)
                     : "r12", "r13", "cc", "memory");
    return fault == 0;
}

#endif

/* Load a string. Returns its length, or -1 if the access faulted. */
static long load_text(const seL4_Word *address)
{
    for (int w = 0; w < PAYLOAD_WORDS; w++) {
        seL4_Word value = 0;
        if (!load(&address[w], &value)) {
            return -1;
        }
        for (int i = 0; i < 8; i++) {
            uint8_t c = (uint8_t)(value >> (8 * i));
            if (c == 0) {
                return w * 8 + i;
            }
            bytes[w * 8 + i] = c;
        }
    }
    return PAYLOAD_BYTES;
}

/* Store a string and a zero after it. */
static bool store_text(seL4_Word *address, seL4_Word length)
{
    for (seL4_Word w = 0; w <= length / 8; w++) {
        seL4_Word value = 0;
        for (seL4_Word i = 0; i < 8 && w * 8 + i < length; i++) {
            value |= (seL4_Word)bytes[w * 8 + i] << (8 * i);
        }
        if (!store(&address[w], value)) {
            return false;
        }
    }
    return true;
}

static bool is_zero(const seL4_Word *address, seL4_Word *result)
{
    *result = 1;
    for (seL4_Word w = 0; w < BIT(seL4_PageBits) / sizeof(seL4_Word); w++) {
        seL4_Word value = 0;
        if (!load(&address[w], &value)) {
            return false;
        }
        if (value != 0) {
            *result = 0;
        }
    }
    return true;
}

static seL4_MessageInfo_t request(seL4_Word arg, seL4_Word number, seL4_Word length)
{
    seL4_SetMR(0, arg);
    seL4_SetMR(1, number);
    set_payload(bytes, REQUEST_PAYLOAD, length);
    return seL4_MessageInfo_new(AGENTIC_TOOL_REQUEST, 0, 0,
                                REQUEST_PAYLOAD + payload_words(length));
}

int main(void)
{
    for (;;) {
        seL4_MessageInfo_t info = seL4_Recv(SLOT_COMMANDS, NULL);
        seL4_Word command = seL4_MessageInfo_get_label(info);
        seL4_Word a = seL4_GetMR(0), b = seL4_GetMR(1), c = seL4_GetMR(2);
        seL4_Word length = seL4_GetMR(3);
        seL4_Word result = 0, status = 0, out = 0;

        get_payload(bytes, COMMAND_PAYLOAD, length);
        if (command == DO_COUNT) {
            for (seL4_CPtr slot = a; slot <= b; slot++) {
                result += seL4_DebugCapIdentify((seL4_CPtr)slot) != 0;
            }
        } else if (command == DO_COPY) {
            /* Slot 1 is where the seL4 libraries put a process's own CNode. */
            result =
                seL4_CNode_Copy(1, SLOT_GRANT(0), CSPACE_BITS, 1, a, CSPACE_BITS, seL4_AllRights);
        } else if (command == DO_LOAD) {
            long n = load_text((const seL4_Word *)a);
            status = n < 0;
            out = n < 0 ? 0 : (seL4_Word)n;
        } else if (command == DO_STORE) {
            status = !store_text((seL4_Word *)a, length);
        } else if (command == DO_ZERO) {
            status = !is_zero((const seL4_Word *)a, &result);
        } else if (command == DO_CALL) {
            info = seL4_Call(a, request(b, c, length));
            seL4_Word error = seL4_MessageInfo_get_label(info);
            status = error != 0 ? CALL_REFUSED_BY_KERNEL + error : seL4_GetMR(0);
        } else if (command == DO_SEND) {
            seL4_Send(a, request(b, c, length));
        } else if (command == DO_CONTROL) {
            result = seL4_MessageInfo_get_label(
                seL4_Call(SLOT_CONTROL, seL4_MessageInfo_new(a, 0, 0, 4)));
        }
        seL4_SetMR(0, result);
        seL4_SetMR(1, status);
        seL4_SetMR(2, out);
        set_payload(bytes, REPORT_PAYLOAD, out);
        seL4_Send(SLOT_REPORTS,
                  seL4_MessageInfo_new(command, 0, 0, REPORT_PAYLOAD + payload_words(out)));
    }
}
