/* Messages on the serial line. No seL4 calls, so that host tests can cover it: the
 * bytes come from outside the system. */

#include "frames.h"

static uint32_t get32(const uint8_t *p)
{
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static void put32(uint8_t *p, uint32_t n)
{
    for (int i = 0; i < 4; i++) {
        p[i] = (uint8_t)(n >> (8 * i));
    }
}

void frame_header(uint8_t header[FRAME_HEADER], uint8_t service, uint32_t number, uint32_t length)
{
    header[0] = 'A';
    header[1] = '7';
    header[2] = service;
    header[3] = 0;
    put32(header + 4, number);
    put32(header + 8, length);
}

uint8_t frame_service(const struct frame_receiver *r)
{
    return r->header[2];
}

uint8_t frame_status(const struct frame_receiver *r)
{
    return r->header[3];
}

uint32_t frame_number(const struct frame_receiver *r)
{
    return get32(r->header + 4);
}

uint32_t frame_length(const struct frame_receiver *r)
{
    return get32(r->header + 8);
}

bool frame_take(struct frame_receiver *r, uint8_t byte)
{
    if (r->broken) {
        return false;
    }
    if (r->received >= FRAME_HEADER && r->received == FRAME_HEADER + frame_length(r)) {
        r->received = 0; /* the last message was complete */
    }
    if (r->received < FRAME_HEADER) {
        r->header[r->received++] = byte;
        if (r->received < FRAME_HEADER) {
            return false;
        }
        r->broken = r->header[0] != 'A' || r->header[1] != '7'
                    || frame_service(r) >= AGENTIC_LINK_SERVICES
                    || frame_length(r) > AGENTIC_LINK_DATA;
        return !r->broken && frame_length(r) == 0;
    }
    r->data[r->received++ - FRAME_HEADER] = byte;
    return r->received == FRAME_HEADER + frame_length(r);
}
