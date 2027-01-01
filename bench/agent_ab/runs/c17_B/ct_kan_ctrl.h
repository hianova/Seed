#ifndef CT_KAN_CTRL_H
#define CT_KAN_CTRL_H

#include <stdint.h>

static inline uint64_t ct_value_barrier(uint64_t x) {
    __asm__ volatile("" : "+r"(x));
    return x;
}

static inline uint64_t ct_select(uint64_t secret_cond, uint64_t val) {
    uint64_t c = ct_value_barrier(secret_cond);
    uint64_t neg = ct_value_barrier(UINT64_C(0) - c);
    uint64_t nz = ct_value_barrier((c | neg) >> 63);
    uint64_t mask = ct_value_barrier(UINT64_C(0) - nz);
    return val & mask;
}

static inline uint64_t kan_project(uint64_t req, uint64_t cur, uint64_t lock) {
    return (req & (~lock)) | (cur & lock);
}

static inline uint64_t ct_ult_u64(uint64_t a, uint64_t b) {
    uint64_t diff = ct_value_barrier(a - b);
    uint64_t not_a = ~a;
    return ((not_a & b) | ((not_a | b) & diff)) >> 63;
}

static inline int64_t schmitt_zone(uint64_t x, uint64_t lo, uint64_t hi) {
    const uint64_t sign_bit = UINT64_C(0x8000000000000000);
    uint64_t sx = x ^ sign_bit;
    uint64_t slo = lo ^ sign_bit;
    uint64_t shi = hi ^ sign_bit;

    uint64_t lt = ct_value_barrier(ct_ult_u64(sx, slo));
    uint64_t gt = ct_value_barrier(ct_ult_u64(shi, sx));

    uint64_t keep = ct_value_barrier(lt - UINT64_C(1));
    uint64_t res = (UINT64_C(1) + gt) & keep;
    return (int64_t)res;
}

#endif /* CT_KAN_CTRL_H */
