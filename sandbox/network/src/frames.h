/*
 * Messages on the serial line to the gateway (evaluation/gateway.py), in both directions:
 *
 *   'A' '7'  service  status  number (4 bytes)  length (4 bytes)  data
 *
 * Numbers are little-endian. The line loses nothing, so a message that is not valid
 * means that the other end is broken, and nothing after it is read.
 */

#ifndef AGENTIC_FRAMES_H
#define AGENTIC_FRAMES_H

#include <stdbool.h>
#include <stdint.h>

#include <agentic/link.h>

#define FRAME_HEADER 12u

struct frame_receiver {
    uint8_t header[FRAME_HEADER];
    uint8_t data[AGENTIC_LINK_DATA];
    uint32_t received; /* of this message, including the header */
    bool broken;       /* for good */
};

void frame_header(uint8_t header[FRAME_HEADER], uint8_t service, uint32_t number,
                  uint32_t length);

/* Take one byte. True if it completes a message, which stays until the next call. */
bool frame_take(struct frame_receiver *r, uint8_t byte);
uint8_t frame_service(const struct frame_receiver *r);
uint8_t frame_status(const struct frame_receiver *r);
uint32_t frame_number(const struct frame_receiver *r);
uint32_t frame_length(const struct frame_receiver *r);

#endif /* AGENTIC_FRAMES_H */
