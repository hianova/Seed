#ifndef SCALED_FILTER_H
#define SCALED_FILTER_H

#include <stdint.h>

static inline int64_t mix_q24_q36(uint64_t a_q24, uint64_t b_q36) {
    uint64_t res = (a_q24 << 12) + b_q36;
    return (int64_t)res;
}

static inline int64_t round_sym(uint64_t x, uint64_t sh) {
    if (sh == 0u) {
        return (int64_t)x;
    }
    uint64_t sign_mask = UINT64_C(0) - (x >> 63);
    uint64_t mag = (x ^ sign_mask) - sign_mask;
    if (sh >= 64u) {
        uint64_t rounded = (uint64_t)(sh == 64u && mag == (UINT64_C(1) << 63));
        uint64_t out = (rounded ^ sign_mask) - sign_mask;
        return (int64_t)out;
    }
    uint64_t half = UINT64_C(1) << (sh - 1u);
    uint64_t q = (mag + half) >> sh;
    uint64_t out = (q ^ sign_mask) - sign_mask;
    return (int64_t)out;
}

static inline uint64_t scaled_filter_shear_delta(uint64_t y, uint64_t p_q16) {
    uint64_t y_neg = y >> 63;
    uint64_t p_neg = p_q16 >> 63;

    uint64_t y_mask = UINT64_C(0) - y_neg;
    uint64_t p_mask = UINT64_C(0) - p_neg;

    uint64_t y_abs = (y ^ y_mask) - y_mask;
    uint64_t p_abs = (p_q16 ^ p_mask) - p_mask;

    uint64_t a0 = p_abs & UINT64_C(0xFFFFFFFF);
    uint64_t a1 = p_abs >> 32;
    uint64_t b0 = y_abs & UINT64_C(0xFFFFFFFF);
    uint64_t b1 = y_abs >> 32;

    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;

    uint64_t mid = (p00 >> 32) + (p01 & UINT64_C(0xFFFFFFFF)) + (p10 & UINT64_C(0xFFFFFFFF));
    uint64_t lo = (p00 & UINT64_C(0xFFFFFFFF)) | (mid << 32);
    uint64_t hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);

    uint64_t mag = (lo >> 16) | (hi << 48);
    uint64_t sign_mask = UINT64_C(0) - (y_neg ^ p_neg);
    return (mag ^ sign_mask) - sign_mask;
}

static inline int64_t lift_shear_fwd(uint64_t x, uint64_t y, uint64_t p_q16) {
    uint64_t delta = scaled_filter_shear_delta(y, p_q16);
    return (int64_t)(x + delta);
}

static inline int64_t lift_shear_inv(uint64_t x1, uint64_t y, uint64_t p_q16) {
    uint64_t delta = scaled_filter_shear_delta(y, p_q16);
    return (int64_t)(x1 - delta);
}

#endif /* SCALED_FILTER_H */
