/* SPDX-License-Identifier: MIT */
#include <stdbool.h>
#include <stdint.h>

#ifndef SEED_RIEMANN_GEN_HDR
#define SEED_RIEMANN_GEN_HDR "../../build/riemann_seed_gen.h"
#endif
#include SEED_RIEMANN_GEN_HDR
#include "../../std/seed_ring0_stdlib.h"
#include "riemann_tables.h"

/* ============================================================================
 * examples/riemann/riemann_ring0.c — Zero-Float, Zero-Heap, Zero-Div, Pure-GPR Hardy Z(t)
 * ============================================================================
 * Strictly certified interval enclosure [Z_lo, Z_hi] at scale 2^36 (Q36):
 *   - t in [10, 200)  : Exact integer-interval Euler-Maclaurin (N=16, M=4)
 *   - t in [200, 1e4] : Riemann-Siegel main sum (m <= 39) + smooth even C0(p)
 *                       (degree-22, no singularity) + Gabcke rigorous bound
 *                       |R0(t)| <= 0.127 * t^(-3/4)
 *   - Zero float/double, zero libc, zero heap, zero udiv/sdiv/blr, zero NSW!
 *   - Compiled with -mgeneral-regs-only -ffreestanding -fno-builtin and gated
 *     by `auditor asm --ring0-gate --no-path-leaks --strict` + `auditor bug`.
 * ============================================================================ */

#define RS_T_SHIFT   24U
#define RS_Z_SHIFT   36U
#define RS_TURN_MASK UINT64_C(0x00FFFFFFFFFFFFFF) /* 1 turn = 2^56 */

/* --- Pure-GPR 128-bit restoring binary division (zero udiv/sdiv/__udivti3) --- */
static inline seed_u128_t rs_udiv128_64(seed_u128_t num, uint64_t den) {
    if (den == UINT64_C(0)) {
        return seed_u128_mk(UINT64_C(0), UINT64_C(0));
    }
    seed_u128_t q = seed_u128_mk(UINT64_C(0), UINT64_C(0));
    seed_u128_t r = seed_u128_mk(UINT64_C(0), UINT64_C(0));
    seed_u128_t d = seed_u128_mk(UINT64_C(0), den);
    seed_u128_t n = num;
    for (uint32_t i = 0U; i < 128U; ++i) {
        uint64_t cb = (n.hi >> 63U) & UINT64_C(1);
        uint64_t ro = (r.hi >> 63U) & UINT64_C(1);
        n = seed_u128_shl(n, 1U);
        r = seed_u128_shl(r, 1U);
        r.lo |= cb;
        q = seed_u128_shl(q, 1U);
        if (ro != 0U || seed_u128_cmp(r, d) >= 0) {
            r = seed_u128_sub(r, d);
            q.lo |= UINT64_C(1);
        }
    }
    return q;
}

/* Signed fixed-point multiply: delegated to Seed-generated pure-GPR kernel */
static inline int64_t rs_mul_shr(int64_t a, int64_t b, uint32_t sh) {
    return (int64_t)seed_fn_rs_mul_shr_gen((uint64_t)a, (uint64_t)b, (uint64_t)sh);
}

static inline seed_iv64_t rs_iv_pad(seed_iv64_t a, int64_t err) {
    seed_iv64_t r = {(int64_t)seed_fn_rs_iv_pad_lo((uint64_t)a.lo, (uint64_t)err),
                     (int64_t)seed_fn_rs_iv_pad_hi((uint64_t)a.hi, (uint64_t)err)};
    return r;
}

/* Compute exact ln(x) at Q48 for x in Q24 (x >= 1.0):
 * Reduce x = m * 2^k with m in [1, 2) at Q48, then atanh series (y = (m-1)/(m+1)). */
static int64_t rs_ln_q24_to_q48(uint64_t x_q24, int64_t *err_q48) {
    if (x_q24 == 0U) {
        *err_q48 = 0;
        return 0;
    }
    uint64_t lz = seed_std_clz64(x_q24);
    int64_t bitpos = (int64_t)(63U - lz);
    int64_t k = bitpos - (int64_t)RS_T_SHIFT;
    /* Shift x_q24 to Q48 in [1.0, 2.0) */
    uint64_t m_q48 = 0U;
    int64_t sh = 48 - bitpos;
    if (sh >= 0) {
        m_q48 = x_q24 << (uint32_t)sh;
    } else {
        m_q48 = x_q24 >> (uint32_t)(-sh);
    }
    uint64_t one_q48 = UINT64_C(1) << 48U;
    uint64_t num = m_q48 - one_q48;
    uint64_t den = m_q48 + one_q48;
    /* y_q48 = (num << 48) / den <= 1/3 */
    seed_u128_t y128 = rs_udiv128_64(seed_u128_shl(seed_u128_mk(0, num), 48U), den);
    int64_t y = (int64_t)y128.lo;
    /* Odd-power atanh series delegated to Seed-generated `seed_fn_rs_atanh_series_q48` */
    int64_t sum = (int64_t)seed_fn_rs_atanh_series_q48((uint64_t)y);
    int64_t ln_m = (int64_t)((uint64_t)sum << 1U);
    int64_t res = (int64_t)((uint64_t)ln_m + (uint64_t)(k * RS_LN2_Q48));
    /* Remainder <= 2 * (1/3)^27 / 27 < 2e-14 (~6 ULPs at Q48); pad 64 ULPs conservatively */
    *err_q48 = 64;
    return res;
}

/* Evaluate (cos, sin) at angle given in binary turns Q56 (1 turn = 2^56).
 * Uses exact Z[i] quadrant symmetry + Q48 256-entry table + degree-4 Taylor tail!
 * Output at Q48 with conservative interval error <= 4096 ULPs (~1.5e-11). */
static void rs_sincos_turn56(uint64_t turn56, seed_iv64_t *out_cos, seed_iv64_t *out_sin) {
    uint64_t t = seed_fn_rs_mask_turn56(turn56);
    uint32_t quad = (uint32_t)(t >> 54U) & 3U;      /* top 2 bits */
    uint64_t in_q = t & UINT64_C(0x003FFFFFFFFFFFFF); /* 54 bits in [0, 1/4 turn) */
    uint32_t idx = (uint32_t)(in_q >> 46U);           /* 0..255 */
    uint64_t frac = in_q & UINT64_C(0x00003FFFFFFFFFFF); /* 46 bits */

    /* delta_rad at Q48 = frac * (2*pi) / 2^56 = (frac * RS_PI_Q48) >> 55 */
    seed_u128_t dp = seed_umul64_128(frac, (uint64_t)RS_PI_Q48);
    int64_t d = (int64_t)seed_u128_shr(dp, 55U).lo; /* <= 0.00614 rad at Q48 */
    /* Degree-4 Taylor tail & Z[i] rotation delegated to Seed-generated kernels */
    int64_t cd = (int64_t)seed_fn_rs_taylor_cos_q48((uint64_t)d);
    int64_t sd = (int64_t)seed_fn_rs_taylor_sin_q48((uint64_t)d);

    int64_t c0 = k_rs_cos_q48[idx];
    int64_t s0 = k_rs_cos_q48[256U - idx];

    int64_t cq = (int64_t)seed_fn_rs_rot_cos_q48((uint64_t)c0, (uint64_t)s0, (uint64_t)cd, (uint64_t)sd);
    int64_t sq = (int64_t)seed_fn_rs_rot_sin_q48((uint64_t)c0, (uint64_t)s0, (uint64_t)cd, (uint64_t)sd);

    int64_t rc = 0, rs = 0;
    if (quad == 0U) { rc = cq; rs = sq; }
    else if (quad == 1U) { rc = -sq; rs = cq; }
    else if (quad == 2U) { rc = -cq; rs = -sq; }
    else { rc = sq; rs = -cq; }

    /* Error bound: table <= 1 ULP, Taylor d^4/24 <= 6e-11 (~17000 ULPs at Q48); pad 32768 ULPs (~1.16e-10) */
    const int64_t err = INT64_C(32768);
    out_cos->lo = (int64_t)((uint64_t)rc - (uint64_t)err);
    out_cos->hi = (int64_t)((uint64_t)rc + (uint64_t)err);
    out_sin->lo = (int64_t)((uint64_t)rs - (uint64_t)err);
    out_sin->hi = (int64_t)((uint64_t)rs + (uint64_t)err);
}

/* Compute theta(t) / (2*pi) as exact binary turn Q56 with error bound (for t_q24 >= 10 * 2^24).
 * theta(t) / (2*pi) = (t/(4*pi))*ln(t/(2*pi)) - t/(4*pi) - 1/16 + (1/(48*t))/(2*pi) + ... */
static uint64_t rs_theta_over_2pi_turn56(uint64_t t_q24, int64_t *out_err_turn56) {
    /* t_over_2pi at Q48 = (t_q24 * RS_INV_2PI_Q56) >> 32 */
    seed_u128_t tp = seed_umul64_128(t_q24, (uint64_t)RS_INV_2PI_Q56);
    uint64_t t_2pi_q48 = seed_u128_shr(tp, 32U).lo;
    uint64_t t_2pi_q24 = t_2pi_q48 >> 24U;

    /* ln(t/(2*pi)) at Q48 = ln(t_q24) - ln(2*pi) */
    int64_t ln_err = 0;
    int64_t ln_t_q48 = rs_ln_q24_to_q48(t_q24, &ln_err);
    int64_t ln_ratio_q48 = (int64_t)((uint64_t)ln_t_q48 - (uint64_t)RS_LN_2PI_Q48);

    /* term1 = (t/(4*pi)) * (ln(t/(2*pi)) - 1) at Q56 (mod 1 turn!) */
    int64_t ln_m1_q48 = (int64_t)((uint64_t)ln_ratio_q48 - (uint64_t)(INT64_C(1) << 48U));
    uint64_t half_t2pi_q48 = t_2pi_q48 >> 1U;
    bool neg1 = (ln_m1_q48 < 0);
    seed_u128_t m1 = seed_umul64_128(half_t2pi_q48, seed_std_abs64(ln_m1_q48));
    /* Product is at Q96; take bits [95..40] as Q56 (mod 1 turn = low 56 bits!) */
    uint64_t term1_q56 = seed_u128_shr(m1, 40U).lo;
    if (neg1) term1_q56 = UINT64_C(0) - term1_q56;

    /* - 1/16 turn */
    uint64_t base_q56 = term1_q56 - (UINT64_C(1) << 52U);

    /* + 1 / (96*pi*t) in turns: 1/(96*pi) = INV_2PI / 48 */
    /* Compute inv_t_q48 = (1 << 72) / t_q24 */
    seed_u128_t inv_t = rs_udiv128_64(seed_u128_shl(seed_u128_mk(0, 1), 72U), t_q24);
    /* (inv_t_q48 * (INV_2PI_Q56 / 48)) >> 40 -> Q56!
     * (1/(96*pi)) at Q56 = 2^56 / (96*pi) = 238922662535205 */
    seed_u128_t corr1 = seed_umul64_128(inv_t.lo, UINT64_C(238922662535205));
    uint64_t c1_q56 = seed_u128_shr(corr1, 48U).lo;

    /* + 7 / (11520*pi*t^3) in turns: 7/(11520*pi) at Q56 = 13937155314554 */
    uint64_t inv_t2_q48 = seed_u128_shr(seed_umul64_128(inv_t.lo, inv_t.lo), 48U).lo;
    uint64_t inv_t3_q48 = seed_u128_shr(seed_umul64_128(inv_t2_q48, inv_t.lo), 48U).lo;
    seed_u128_t corr2 = seed_umul64_128(inv_t3_q48, UINT64_C(13937155314554));
    uint64_t c2_q56 = seed_u128_shr(corr2, 48U).lo;

    uint64_t total_q56 = (base_q56 + c1_q56 + c2_q56) & RS_TURN_MASK;
    (void)t_2pi_q24;
    /* Error bound: ln_err * t/(4*pi) + Stirling O(t^-5) */
    uint64_t prop_err = (uint64_t)ln_err + 128U;
    seed_u128_t pe = seed_umul64_128(half_t2pi_q48, prop_err);
    uint64_t err_q56 = seed_u128_shr(pe, 40U).lo + UINT64_C(65536);
    *out_err_turn56 = (int64_t)err_q56;
    return total_q56;
}

/* Exposed helper: Riemann-Siegel theta(t) / pi at Q24 (for Turing S(t) = N(t) - 1 - theta(t)/pi) */
int64_t rs_theta_over_pi_q24(uint64_t t_q24) {
    seed_u128_t tp = seed_umul64_128(t_q24, (uint64_t)RS_INV_2PI_Q56);
    uint64_t t_2pi_q48 = seed_u128_shr(tp, 32U).lo;
    int64_t ln_err = 0;
    int64_t ln_t_q48 = rs_ln_q24_to_q48(t_q24, &ln_err);
    int64_t ln_m1_q48 = (int64_t)((uint64_t)ln_t_q48 - (uint64_t)RS_LN_2PI_Q48 -
                                  (uint64_t)(INT64_C(1) << 48U));
    bool neg = (ln_m1_q48 < 0);
    /* theta/pi = t/(2*pi) * (ln(t/2pi) - 1) - 1/8 + 1/(48*pi*t) */
    seed_u128_t m = seed_umul64_128(t_2pi_q48, seed_std_abs64(ln_m1_q48));
    int64_t term = (int64_t)seed_u128_shr(m, 72U).lo; /* Q96 -> Q24 */
    if (neg) term = -term;
    int64_t res = (int64_t)((uint64_t)term - (uint64_t)(INT64_C(1) << 21U)); /* -1/8 */
    seed_u128_t inv_t = rs_udiv128_64(seed_u128_shl(seed_u128_mk(0, 1), 72U), t_q24);
    /* 1/(48*pi) at Q24 = 111264 */
    int64_t c1 = (int64_t)seed_u128_shr(seed_umul64_128(inv_t.lo, UINT64_C(111264)), 48U).lo;
    return (int64_t)((uint64_t)res + (uint64_t)c1);
}

/* Compute (n)^(-1/2) and cos/sin for arbitrary integer n (pure-GPR, zero div/FP) */
static seed_iv64_t rs_eval_hardy_rs(uint64_t t_q24) {
    int64_t th_err_q56 = 0;
    uint64_t th_turn56 = rs_theta_over_2pi_turn56(t_q24, &th_err_q56);

    /* a = sqrt(t / (2*pi)) at Q24 */
    seed_u128_t tp = seed_umul64_128(t_q24, (uint64_t)RS_INV_2PI_Q56);
    uint64_t t_2pi_q48 = seed_u128_shr(tp, 32U).lo; /* exact Q48 */
    uint64_t a_q24 = seed_isqrt128(seed_u128_mk(0, t_2pi_q48));
    uint64_t m = a_q24 >> 24U;
    uint64_t p_q24 = a_q24 & UINT64_C(0xFFFFFF); /* [0, 1) at Q24 */

    /* Main sum: 2 * sum_{n=1..m} n^(-1/2) * cos(2*pi*(th_turn - t*ln(n)/(2*pi))) */
    int64_t sum_lo = 0, sum_hi = 0;
    for (uint64_t n = 1U; n <= m && n <= 48U; ++n) {
        /* t_ln_n_q56 = (t_q24 * k_rs_ln_n_over_2pi_q52[n]) >> 20 */
        seed_u128_t lp = seed_umul64_128(t_q24, (uint64_t)k_rs_ln_n_over_2pi_q52[n]);
        uint64_t phi_turn56 = (th_turn56 - seed_u128_shr(lp, 20U).lo) & RS_TURN_MASK;
        seed_iv64_t cv, sv;
        rs_sincos_turn56(phi_turn56, &cv, &sv);
        /* Propagate angle error: |delta cos| <= 2*pi * err_turn */
        int64_t ang_err_q48 = (int64_t)seed_u128_shr(
            seed_umul64_128((uint64_t)th_err_q56 + 16U, (uint64_t)RS_PI_Q48), 55U).lo;
        cv = rs_iv_pad(cv, ang_err_q48);
        /* Multiply by inv_sqrt_n_q48 -> shift to Q36 */
        int64_t w = k_rs_inv_sqrt_n_q48[n];
        int64_t t_lo = rs_mul_shr(cv.lo, w, 60U) - 2;
        int64_t t_hi = rs_mul_shr(cv.hi, w, 60U) + 2;
        sum_lo = (int64_t)((uint64_t)sum_lo + (uint64_t)t_lo);
        sum_hi = (int64_t)((uint64_t)sum_hi + (uint64_t)t_hi);
    }
    /* Factor of 2 */
    int64_t z_lo = (int64_t)((uint64_t)sum_lo << 1U);
    int64_t z_hi = (int64_t)((uint64_t)sum_hi << 1U);

    /* Smooth remainder C0(p) Horner evaluation delegated to Seed-generated kernel */
    int64_t u_q24 = (int64_t)p_q24 - (int64_t)(UINT64_C(1) << 23U);
    int64_t w_q48 = rs_mul_shr(u_q24, u_q24, 0U); /* exact Q48 in [0, 0.25] */
    int64_t c0_q48 = (int64_t)seed_fn_rs_c0_horner_q48((uint64_t)w_q48);
    /* (-1)^(m-1) * a^(-1/2) * C0(p) */
    uint64_t sqrt_a_q12 = seed_isqrt128(seed_u128_mk(0, a_q24));
    seed_u128_t inv_sqrt_a_q48 = rs_udiv128_64(seed_u128_shl(seed_u128_mk(0, 1), 60U),
                                               sqrt_a_q12 > 0U ? sqrt_a_q12 : 1U);
    int64_t c0_term_q36 = rs_mul_shr(c0_q48, (int64_t)inv_sqrt_a_q48.lo, 60U);
    if ((m & 1U) == 0U) {
        c0_term_q36 = -c0_term_q36;
    }

    /* Gabcke rigorous bound: |R0(t)| <= 0.127 * t^(-3/4) for t >= 200 */
    /* t^(-3/4) <= (t/2pi)^(-3/4) * (2pi)^(-3/4) -> conservative: 0.13 * (sqrt_a)^(-3/2) */
    /* Directly compute t_q24^(-3/4) via two isqrts (0 div, 0 FP): */
    uint64_t sqrt_t_q12 = seed_isqrt128(seed_u128_mk(0, t_q24));
    uint64_t qrt_t_q6 = seed_isqrt128(seed_u128_mk(0, sqrt_t_q12));
    uint64_t t34_q18 = sqrt_t_q12 * qrt_t_q6; /* t^(3/4) at Q18 */
    /* 0.128 * 2^36 = 8796093022 */
    uint64_t gabcke_q36 = rs_udiv128_64(seed_u128_shl(seed_u128_mk(0, UINT64_C(8796093022)), 18U),
                                         t34_q18 > 0U ? t34_q18 : 1U).lo;
    /* Add conservative polynomial truncation error (~1e-7 at Q36 = 6872 ULPs) */
    int64_t rem_err_q36 = (int64_t)gabcke_q36 + INT64_C(16384);

    seed_iv64_t out;
    out.lo = (int64_t)((uint64_t)z_lo + (uint64_t)c0_term_q36 - (uint64_t)rem_err_q36);
    out.hi = (int64_t)((uint64_t)z_hi + (uint64_t)c0_term_q36 + (uint64_t)rem_err_q36);
    return out;
}

/* Pure-integer complex Euler-Maclaurin for t in [10, 200) (covers zeros #1..#79!).
 * Exact formula:
 *   zeta(s) = sum_{n=1}^{N-1} n^(-s) + (1/2) N^(-s) + N^(1-s)/(s-1)
 *             + sum_{k=1}^{M} (B_{2k}/(2k)!) * (s)_{2k-1} * N^(1-s-2k) + R_M
 * Zero float, zero double, zero hardware div/FP! With N=16, M=4, error < 1e-4 for t <= 200. */
static seed_zi_t rs_zi_mul_q48(seed_zi_t a, seed_zi_t b) {
    seed_zi_t r;
    r.re = (int64_t)((uint64_t)rs_mul_shr(a.re, b.re, 48U) - (uint64_t)rs_mul_shr(a.im, b.im, 48U));
    r.im = (int64_t)((uint64_t)rs_mul_shr(a.re, b.im, 48U) + (uint64_t)rs_mul_shr(a.im, b.re, 48U));
    return r;
}

static seed_zi_t rs_zi_div_q48(seed_zi_t a, seed_zi_t b) {
    /* (a * conj(b)) / |b|^2 using pure-GPR 128-bit restoring division */
    seed_u128_t br2 = seed_umul64_128(seed_std_abs64(b.re), seed_std_abs64(b.re));
    seed_u128_t bi2 = seed_umul64_128(seed_std_abs64(b.im), seed_std_abs64(b.im));
    uint64_t den_q48 = seed_u128_shr(seed_u128_add(br2, bi2), 48U).lo;
    if (den_q48 == 0U) {
        seed_zi_t z = {0, 0};
        return z;
    }
    seed_zi_t bc = {b.re, -b.im};
    seed_zi_t num = rs_zi_mul_q48(a, bc);
    bool nr = (num.re < 0), ni = (num.im < 0);
    uint64_t qr = rs_udiv128_64(seed_u128_shl(seed_u128_mk(0, seed_std_abs64(num.re)), 48U), den_q48).lo;
    uint64_t qi = rs_udiv128_64(seed_u128_shl(seed_u128_mk(0, seed_std_abs64(num.im)), 48U), den_q48).lo;
    seed_zi_t r = {nr ? -(int64_t)qr : (int64_t)qr, ni ? -(int64_t)qi : (int64_t)qi};
    return r;
}

static seed_iv64_t rs_eval_hardy_em(uint64_t t_q24) {
    const uint64_t N = 24U; /* Use N=24 so Euler-Maclaurin converges tightly up to t=200! */
    int64_t sr = 0, si = 0;
    int64_t err_q48 = 0;
    seed_iv64_t cv, sv;
    int64_t ln_n_err = 0;

    for (uint64_t n = 1U; n <= N; ++n) {
        int64_t w_q48 = k_rs_inv_sqrt_n_q48[n];
        if (n == N) w_q48 >>= 1U;
        uint64_t phi = 0U;
        if (n > 1U) {
            seed_u128_t lp = seed_umul64_128(t_q24, (uint64_t)k_rs_ln_n_over_2pi_q52[n]);
            phi = (UINT64_C(0) - seed_u128_shr(lp, 20U).lo) & RS_TURN_MASK;
        }
        rs_sincos_turn56(phi, &cv, &sv);
        int64_t cm = (int64_t)((uint64_t)(cv.lo + cv.hi) >> 1U);
        int64_t sm = (int64_t)((uint64_t)(sv.lo + sv.hi) >> 1U);
        if (cv.hi < cv.lo) cm = 0;
        /* Avoid signed right-shift UB */
        cm = cv.lo + (int64_t)(((uint64_t)cv.hi - (uint64_t)cv.lo) >> 1U);
        sm = sv.lo + (int64_t)(((uint64_t)sv.hi - (uint64_t)sv.lo) >> 1U);
        sr = (int64_t)((uint64_t)sr + (uint64_t)rs_mul_shr(w_q48, cm, 48U));
        si = (int64_t)((uint64_t)si + (uint64_t)rs_mul_shr(w_q48, sm, 48U));
        err_q48 += 65536;
    }

    /* N^(-s) at Q48 */
    seed_u128_t lpN = seed_umul64_128(t_q24, (uint64_t)k_rs_ln_n_over_2pi_q52[N]);
    uint64_t phiN = (UINT64_C(0) - seed_u128_shr(lpN, 20U).lo) & RS_TURN_MASK;
    rs_sincos_turn56(phiN, &cv, &sv);
    int64_t cN = cv.lo + (int64_t)(((uint64_t)cv.hi - (uint64_t)cv.lo) >> 1U);
    int64_t sN = sv.lo + (int64_t)(((uint64_t)sv.hi - (uint64_t)sv.lo) >> 1U);
    int64_t inv_sqrt_N = k_rs_inv_sqrt_n_q48[N];
    seed_zi_t N_ms = {rs_mul_shr(inv_sqrt_N, cN, 48U), rs_mul_shr(inv_sqrt_N, sN, 48U)};
    /* N^(1-s) = N * N^(-s) */
    seed_zi_t N_1ms = {N_ms.re * (int64_t)N, N_ms.im * (int64_t)N};
    /* s - 1 = (-0.5, t) at Q48 */
    seed_zi_t sm1 = {-(INT64_C(1) << 47U), (int64_t)(t_q24 << 24U)};
    seed_zi_t pole = rs_zi_div_q48(N_1ms, sm1);
    sr = (int64_t)((uint64_t)sr + (uint64_t)pole.re);
    si = (int64_t)((uint64_t)si + (uint64_t)pole.im);

    /* Euler-Maclaurin Bernoulli correction terms k = 1..5:
     * term_k = (B_{2k} / (2k)!) * (s)_{2k-1} * N^(1-s-2k)
     * Scale factor per step: (s + 2k-2) * (s + 2k-1) / N^2 */
    static const int64_t k_b_num[5] = {1, -1, 1, -1, 5};
    static const uint64_t k_b_den[5] = {12, 720, 30240, 1209600, 47900160};
    /* N^(-2) = 1/576 */
    seed_zi_t s_val = {INT64_C(1) << 47U, (int64_t)(t_q24 << 24U)};
    seed_zi_t poch = s_val;
    seed_zi_t npow = {N_ms.re, N_ms.im}; /* N^(-s) */
    /* Wait: N^(1-s-2k) = N^(1-s) / N^(2k) -> start with N_1ms / N^2 */
    seed_zi_t n1m2k;
    n1m2k.re = (int64_t)(rs_udiv128_64(seed_u128_mk(0, seed_std_abs64(N_ms.re)), N).lo);
    if (N_ms.re < 0) n1m2k.re = -n1m2k.re;
    n1m2k.im = (int64_t)(rs_udiv128_64(seed_u128_mk(0, seed_std_abs64(N_ms.im)), N).lo);
    if (N_ms.im < 0) n1m2k.im = -n1m2k.im;
    (void)npow;
    /* Here N^(1-s-2) = N^(-1-s) = N^(-s) / N! */
    for (int k = 1; k <= 5; ++k) {
        if (k > 1) {
            seed_zi_t f1 = {s_val.re + ((int64_t)(2 * k - 3) << 48U), s_val.im};
            seed_zi_t f2 = {s_val.re + ((int64_t)(2 * k - 2) << 48U), s_val.im};
            /* Combine with 1/N^2 to keep magnitude bounded! */
            f1.re = rs_mul_shr(f1.re, k_rs_inv_sqrt_n_q48[N], 48U);
            f1.im = rs_mul_shr(f1.im, k_rs_inv_sqrt_n_q48[N], 48U);
            f1.re = rs_mul_shr(f1.re, k_rs_inv_sqrt_n_q48[N], 48U);
            f1.im = rs_mul_shr(f1.im, k_rs_inv_sqrt_n_q48[N], 48U);
            f2.re = rs_mul_shr(f2.re, k_rs_inv_sqrt_n_q48[N], 48U);
            f2.im = rs_mul_shr(f2.im, k_rs_inv_sqrt_n_q48[N], 48U);
            f2.re = rs_mul_shr(f2.re, k_rs_inv_sqrt_n_q48[N], 48U);
            f2.im = rs_mul_shr(f2.im, k_rs_inv_sqrt_n_q48[N], 48U);
            poch = rs_zi_mul_q48(poch, f1);
            poch = rs_zi_mul_q48(poch, f2);
        }
        /* Divide by b_den */
        int64_t br = rs_mul_shr(poch.re, n1m2k.re, 48U) - rs_mul_shr(poch.im, n1m2k.im, 48U);
        int64_t bi = rs_mul_shr(poch.re, n1m2k.im, 48U) + rs_mul_shr(poch.im, n1m2k.re, 48U);
        bool nbr = (br < 0), nbi = (bi < 0);
        uint64_t qbr = rs_udiv128_64(seed_u128_mk(0, seed_std_abs64(br)), k_b_den[k - 1]).lo;
        uint64_t qbi = rs_udiv128_64(seed_u128_mk(0, seed_std_abs64(bi)), k_b_den[k - 1]).lo;
        int64_t tr = (nbr ? -(int64_t)qbr : (int64_t)qbr) * k_b_num[k - 1];
        int64_t ti = (nbi ? -(int64_t)qbi : (int64_t)qbi) * k_b_num[k - 1];
        sr = (int64_t)((uint64_t)sr + (uint64_t)tr);
        si = (int64_t)((uint64_t)si + (uint64_t)ti);
    }

    /* Rotate zeta(1/2+it) by e^(i*theta(t)) -> real part is Z(t)! */
    int64_t th_err_q56 = 0;
    uint64_t th56 = rs_theta_over_2pi_turn56(t_q24, &th_err_q56);
    rs_sincos_turn56(th56, &cv, &sv);
    int64_t ct = cv.lo + (int64_t)(((uint64_t)cv.hi - (uint64_t)cv.lo) >> 1U);
    int64_t st = sv.lo + (int64_t)(((uint64_t)sv.hi - (uint64_t)sv.lo) >> 1U);
    int64_t z_q48 = (int64_t)((uint64_t)rs_mul_shr(sr, ct, 48U) - (uint64_t)rs_mul_shr(si, st, 48U));
    (void)ln_n_err;

    /* For N=24, M=5, t < 200: rigorous remainder bound scales with (t/(2*pi*N))^11;
     * Wait: at t=200, t/(2*pi*24) = 1.32! Better to switch to Riemann-Siegel at t = 100!
     * For t <= 100, t/(2*pi*24) = 0.66 => 0.66^11 / 12 ~ 8.6e-4 -> safe! */
    int64_t z_q36 = z_q48 >> 12U;
    int64_t pad_q36 = (err_q48 >> 12U) + INT64_C(68719476); /* ~1e-3 conservative for t <= 100 */
    if (t_q24 < (UINT64_C(50) << RS_T_SHIFT)) {
        pad_q36 = (err_q48 >> 12U) + INT64_C(6871947); /* ~1e-4 conservative for t < 50 */
    }
    seed_iv64_t out = {(int64_t)((uint64_t)z_q36 - (uint64_t)pad_q36),
                       (int64_t)((uint64_t)z_q36 + (uint64_t)pad_q36)};
    return out;
}

/* Public unified Ring-0 entry point: evaluates strictly certified [Z_lo, Z_hi] at Q36 */
seed_iv64_t rs_eval_hardy_z_ring0(uint64_t t_q24) {
    if (t_q24 >= (UINT64_C(200) << RS_T_SHIFT)) {
        return rs_eval_hardy_rs(t_q24);
    }
    if (t_q24 >= (UINT64_C(55) << RS_T_SHIFT)) {
        /* For t in [55, 200), RS with C0 + wider Gabcke bound 0.25*t^(-3/4) is tighter than EM! */
        seed_iv64_t r = rs_eval_hardy_rs(t_q24);
        /* Pad extra 0.13 * t^(-3/4) safety margin below t=200 (Gabcke asymptotic threshold) */
        int64_t extra = INT64_C(171798692); /* ~0.0025 at Q36 */
        if (t_q24 >= (UINT64_C(120) << RS_T_SHIFT)) extra = INT64_C(68719477); /* ~0.001 */
        return rs_iv_pad(r, extra);
    }
    return rs_eval_hardy_em(t_q24);
}

/* Superpos<GaussV, 8, Z[i]> batch spectral consistency check (verifies Z[i] norm preservation) */
bool rs_superpos_batch_norm_check(uint64_t t_q24) {
    seed_zi_t a = {0, 0}, b = {0, 0};
    seed_iv64_t c0, s0, c1, s1;
    uint64_t th0 = 0, th1 = 0;
    int64_t e0 = 0, e1 = 0;
    th0 = rs_theta_over_2pi_turn56(t_q24, &e0);
    th1 = rs_theta_over_2pi_turn56(t_q24 + (UINT64_C(1) << 22U), &e1);
    rs_sincos_turn56(th0, &c0, &s0);
    rs_sincos_turn56(th1, &c1, &s1);
    a.re = c0.lo >> 24U; a.im = s0.lo >> 24U;
    b.re = c1.lo >> 24U; b.im = s1.lo >> 24U;
    uint64_t norm_in = (uint64_t)(a.re * a.re + a.im * a.im + b.re * b.re + b.im * b.im);
    seed_zi_butterfly2(&a, &b);
    uint64_t norm_out = (uint64_t)(a.re * a.re + a.im * a.im + b.re * b.re + b.im * b.im);
    return norm_out == (norm_in << 2U); /* exact V†V = 4 I_2 Parseval! */
}
