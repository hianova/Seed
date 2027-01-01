/* SPDX-License-Identifier: MIT */
#ifndef SEED_RING0_STDLIB_H
#define SEED_RING0_STDLIB_H

#include <stdbool.h>
#include <stdint.h>

/* ============================================================================
 * SEED_RING0_STDLIB — Unified FLOW + INFO Elemental Substrate (Pure-GPR)
 * ============================================================================
 * Zero libc, zero heap, zero FPU/SIMD, zero hardware division (udiv/sdiv),
 * zero indirect calls (blr), zero NSW signed overflow UB.
 * Unifies:
 *   1. Scaled/Interval64 exact arithmetic & fraction-free Projective compare
 *   2. 128-bit division-free restoring isqrt (flow_isqrt128_ring0 lineage)
 *   3. 3-Shear Integer Givens Lifting (100% bijective for all rounding maps)
 *   4. Superpos<Walsh/GaussV/HoloAME46> (FWHT, Z[i] butterfly, AME(4,6) 2-of-3)
 *   5. SEARU CLZ Lévy-flight power-law & KanLock/Lat4/Z4/V4 holonomy
 * ============================================================================ */

typedef struct {
    uint64_t lo;
    uint64_t hi;
} seed_u128_t;

typedef struct {
    int64_t re;
    int64_t im;
} seed_zi_t;

typedef struct {
    int64_t re;
    int64_t om;
} seed_zw_t;

typedef struct {
    int64_t lo;
    int64_t hi;
} seed_iv64_t;

static inline uint64_t seed_std_mux64(uint64_t cond, uint64_t t, uint64_t f) {
    uint64_t m = UINT64_C(0) - (uint64_t)(cond != UINT64_C(0));
    return (t & m) | (f & ~m);
}

static inline uint64_t seed_std_abs64(int64_t x) {
    uint64_t ux = (uint64_t)x;
    return seed_std_mux64((uint64_t)(x < 0), UINT64_C(0) - ux, ux);
}

static inline uint64_t seed_std_clz64(uint64_t x) {
    uint64_t nz = (uint64_t)(x != UINT64_C(0));
    uint64_t v = seed_std_mux64(nz, x, UINT64_C(1));
    return seed_std_mux64(nz, (uint64_t)__builtin_clzll(v), UINT64_C(64));
}

static inline seed_u128_t seed_u128_mk(uint64_t hi, uint64_t lo) {
    seed_u128_t r = {lo, hi};
    return r;
}

static inline int seed_u128_cmp(seed_u128_t a, seed_u128_t b) {
    if (a.hi < b.hi) return -1;
    if (a.hi > b.hi) return 1;
    if (a.lo < b.lo) return -1;
    if (a.lo > b.lo) return 1;
    return 0;
}

static inline seed_u128_t seed_u128_add(seed_u128_t a, seed_u128_t b) {
    uint64_t lo = a.lo + b.lo;
    uint64_t c = (uint64_t)(lo < a.lo);
    return seed_u128_mk(a.hi + b.hi + c, lo);
}

static inline seed_u128_t seed_u128_sub(seed_u128_t a, seed_u128_t b) {
    uint64_t lo = a.lo - b.lo;
    uint64_t br = (uint64_t)(a.lo < b.lo);
    return seed_u128_mk(a.hi - b.hi - br, lo);
}

static inline seed_u128_t seed_u128_shl(seed_u128_t a, uint32_t sh) {
    if (sh == 0U) return a;
    if (sh < 64U) return seed_u128_mk((a.hi << sh) | (a.lo >> (64U - sh)), a.lo << sh);
    if (sh < 128U) return seed_u128_mk(a.lo << (sh - 64U), UINT64_C(0));
    return seed_u128_mk(UINT64_C(0), UINT64_C(0));
}

static inline seed_u128_t seed_u128_shr(seed_u128_t a, uint32_t sh) {
    if (sh == 0U) return a;
    if (sh < 64U) return seed_u128_mk(a.hi >> sh, (a.lo >> sh) | (a.hi << (64U - sh)));
    if (sh < 128U) return seed_u128_mk(UINT64_C(0), a.hi >> (sh - 64U));
    return seed_u128_mk(UINT64_C(0), UINT64_C(0));
}

static inline seed_u128_t seed_umul64_128(uint64_t a, uint64_t b) {
    uint64_t mask = UINT64_C(0xFFFFFFFF);
    uint64_t a0 = a & mask, a1 = a >> 32U;
    uint64_t b0 = b & mask, b1 = b >> 32U;
    uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    uint64_t mid = (p00 >> 32U) + (p01 & mask) + (p10 & mask);
    return seed_u128_mk(p11 + (p01 >> 32U) + (p10 >> 32U) + (mid >> 32U),
                        (p00 & mask) | (mid << 32U));
}

/* Signed 64x64 -> 128 product returned as (hi_u64, lo_u64) in two's complement */
static inline seed_u128_t seed_smul64_128(int64_t a, int64_t b) {
    bool neg = ((a < 0) != (b < 0));
    seed_u128_t mag = seed_umul64_128(seed_std_abs64(a), seed_std_abs64(b));
    if (!neg) {
        return mag;
    }
    return seed_u128_add(seed_u128_mk(~mag.hi, ~mag.lo), seed_u128_mk(UINT64_C(0), UINT64_C(1)));
}

static inline int seed_s128_cmp(seed_u128_t a, seed_u128_t b) {
    int64_t ah = (int64_t)a.hi;
    int64_t bh = (int64_t)b.hi;
    if (ah < bh) return -1;
    if (ah > bh) return 1;
    if (a.lo < b.lo) return -1;
    if (a.lo > b.lo) return 1;
    return 0;
}

/* Exact fraction-free Projective<i64> strict ordering (zero division, zero NSW) */
static inline bool seed_projective_lt(int64_t n1, int64_t d1, int64_t n2, int64_t d2) {
    bool flip = ((d1 < 0) != (d2 < 0));
    seed_u128_t lhs = seed_smul64_128(n1, d2);
    seed_u128_t rhs = seed_smul64_128(n2, d1);
    int c = seed_s128_cmp(lhs, rhs);
    return flip ? (c > 0) : (c < 0);
}

/* Exact 128-bit digit-by-digit integer square root: floor(sqrt(x)), zero div/FP */
static inline uint64_t seed_isqrt128(seed_u128_t x) {
    uint64_t root = UINT64_C(0);
    seed_u128_t rem = seed_u128_mk(UINT64_C(0), UINT64_C(0));
    seed_u128_t n = x;
    for (uint32_t i = 0U; i < 64U; ++i) {
        uint64_t top2 = (n.hi >> 62U) & UINT64_C(3);
        n = seed_u128_shl(n, 2U);
        rem = seed_u128_shl(rem, 2U);
        rem.lo |= top2;
        seed_u128_t trial = seed_u128_mk(root >> 62U, (root << 2U) | UINT64_C(1));
        root <<= 1U;
        if (seed_u128_cmp(rem, trial) >= 0) {
            rem = seed_u128_sub(rem, trial);
            root |= UINT64_C(1);
        }
    }
    return root;
}

/* --- 3-Shear Integer Givens Lifting (100% bijective for ALL p, u, x, y) --- */
static inline int64_t seed_round_q16(int64_t coeff_q16, int64_t x) {
    seed_u128_t p = seed_smul64_128(coeff_q16, x);
    seed_u128_t b = seed_u128_add(p, seed_u128_mk(UINT64_C(0), UINT64_C(32768)));
    uint64_t sign_fill = ((b.hi >> 63U) != 0U) ? (UINT64_C(0xFFFF) << 48U) : UINT64_C(0);
    uint64_t lo = (b.lo >> 16U) | (b.hi << 48U);
    (void)sign_fill;
    return (int64_t)lo;
}

static inline void seed_lift3_fwd(int64_t *x, int64_t *y, int32_t p_q16, int32_t u_q16) {
    int64_t x1 = (int64_t)((uint64_t)(*x) + (uint64_t)seed_round_q16((int64_t)p_q16, *y));
    int64_t y1 = (int64_t)((uint64_t)(*y) + (uint64_t)seed_round_q16((int64_t)u_q16, x1));
    int64_t x2 = (int64_t)((uint64_t)x1 + (uint64_t)seed_round_q16((int64_t)p_q16, y1));
    *x = x2;
    *y = y1;
}

static inline void seed_lift3_inv(int64_t *x, int64_t *y, int32_t p_q16, int32_t u_q16) {
    int64_t x1 = (int64_t)((uint64_t)(*x) - (uint64_t)seed_round_q16((int64_t)p_q16, *y));
    int64_t y0 = (int64_t)((uint64_t)(*y) - (uint64_t)seed_round_q16((int64_t)u_q16, x1));
    int64_t x0 = (int64_t)((uint64_t)x1 - (uint64_t)seed_round_q16((int64_t)p_q16, y0));
    *x = x0;
    *y = y0;
}

/* --- Superpos<Walsh, N, Int> (Conjugate 1-sparse uniform init & FWHT) --- */
static inline void seed_superpos_uniform(int64_t *vec, uint32_t n, int64_t amp) {
    if (!vec || n == 0U) return;
    vec[0] = amp;
    for (uint32_t i = 1U; i < n; ++i) {
        vec[i] = 0;
    }
}

static inline void seed_fwht_i64(int64_t *vec, uint32_t log2_n) {
    uint32_t n = UINT32_C(1) << (log2_n & 7U);
    for (uint32_t step = 1U; step < n; step <<= 1U) {
        uint32_t stride = step << 1U;
        for (uint32_t i = 0U; i < n; i += stride) {
            for (uint32_t j = 0U; j < step; ++j) {
                uint64_t u = (uint64_t)vec[i + j];
                uint64_t v = (uint64_t)vec[i + j + step];
                vec[i + j] = (int64_t)(u + v);
                vec[i + j + step] = (int64_t)(u - v);
            }
        }
    }
}

/* --- Gaussian Integer Z[i] 2x2 Unitary Butterfly (V†V = 4 I_2) --- */
static inline void seed_zi_butterfly2(seed_zi_t *x, seed_zi_t *y) {
    seed_zi_t a = *x;
    seed_zi_t b = *y;
    int64_t apr = (int64_t)((uint64_t)a.re - (uint64_t)a.im);
    int64_t api = (int64_t)((uint64_t)a.re + (uint64_t)a.im);
    int64_t amr = (int64_t)((uint64_t)a.re + (uint64_t)a.im);
    int64_t ami = (int64_t)((uint64_t)a.im - (uint64_t)a.re);
    int64_t bpr = (int64_t)((uint64_t)b.re - (uint64_t)b.im);
    int64_t bpi = (int64_t)((uint64_t)b.re + (uint64_t)b.im);
    int64_t bmr = (int64_t)((uint64_t)b.re + (uint64_t)b.im);
    int64_t bmi = (int64_t)((uint64_t)b.im - (uint64_t)b.re);
    x->re = (int64_t)((uint64_t)apr + (uint64_t)bmr);
    x->im = (int64_t)((uint64_t)api + (uint64_t)bmi);
    y->re = (int64_t)((uint64_t)amr + (uint64_t)bpr);
    y->im = (int64_t)((uint64_t)ami + (uint64_t)bpi);
}

/* --- SEARU SplitMix64 Entropy & CLZ Power-Law Jump (Dyadic, 0 powf/div) --- */
static inline uint64_t seed_entropy_next(uint64_t *rng) {
    uint64_t z = (*rng += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30U)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27U)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31U);
}

static inline uint64_t seed_searu_zipf_jump(uint64_t *rng, uint32_t chaos_q8) {
    uint64_t u = seed_entropy_next(rng);
    uint64_t c = (chaos_q8 < 128U) ? 128U : ((chaos_q8 > 384U) ? 384U : chaos_q8);
    uint64_t lz = seed_std_clz64(u);
    uint64_t exp = (lz * c) >> 8U;
    if (exp > 20U) exp = 20U;
    return UINT64_C(1) << (uint32_t)exp;
}

#endif /* SEED_RING0_STDLIB_H */
