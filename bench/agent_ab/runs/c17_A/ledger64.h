#ifndef LEDGER64_H
#define LEDGER64_H

#include <stdint.h>

typedef struct {
    int64_t player_bal;
    int64_t corp_bal;
    uint64_t epoch;
    uint64_t flags;
    uint8_t pad[32];
} Ledger64;

_Static_assert(sizeof(Ledger64) == 64, "Ledger64 must be exactly 64 bytes");

static inline int64_t ledger_credit(uint64_t bal, uint64_t amt) {
    return (int64_t)(bal + amt);
}

static inline int64_t ledger_debit(uint64_t bal, uint64_t amt) {
    return (int64_t)(bal - amt);
}

static inline int64_t ledger_sum(uint64_t a, uint64_t b) {
    return (int64_t)(a + b);
}

static inline uint64_t ledger_fee_q8(uint64_t amt) {
    return amt >> 8u;
}

#endif /* LEDGER64_H */
