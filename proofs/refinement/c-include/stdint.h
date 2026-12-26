/* Minimal LP64 (ARM64) stdint.h shim for AutoCorres2 verification only.
 * Avoids GNU extensions in glibc's /usr/include/bits/types.h. */
#ifndef AGENTIC_VERIFY_STDINT_H
#define AGENTIC_VERIFY_STDINT_H

typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef unsigned long uint64_t;

typedef signed char int8_t;
typedef short int16_t;
typedef int int32_t;
typedef long int64_t;

#define UINT32_MAX 4294967295u
#define UINT64_MAX 18446744073709551615ul

#endif /* AGENTIC_VERIFY_STDINT_H */
