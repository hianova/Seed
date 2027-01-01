/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include "seed_common.h"

/* ============================================================================
 * SEED_SYNTH — Zero-Float, Zero-Heap Fixed-Point & Shift Synthesizer (v2.0)
 * ============================================================================
 * Reads a declarative `.smath` specification (kernel family, dyadic domain
 * [dom_lo, dom_hi], error tolerance 2^-tol_bits, optional fixed scale K) and
 * synthesizes:
 *   1. Minimal-MDL pure Ring-0 `.seed` Horner/shift kernels (Scaled<i64, -K>)
 *   2. Pure-Init Lean 4 error-budget & no-i64-overflow certificate (by omega)
 *
 * Strictly zero heap, zero float/double, and unsigned limb arithmetic so
 * `auditor bug --check-nsw --strict compiler` stays at findings=0.
 * ============================================================================ */

#define SYN_FRAC          96U
#define SYN_MAX_DEG       24U
#define SYN_MAX_KERNELS   16U
#define SYN_I64_SAFE_LIM  (UINT64_C(1) << 61U)

typedef struct {
    uint64_t w[4];
} syn_u256_t;

typedef struct {
    syn_u256_t mag;
    uint8_t neg;
    uint8_t pad[7];
} syn_s256_t;

typedef enum {
    SYN_FAM_NONE = 0,
    SYN_FAM_COS,
    SYN_FAM_SIN,
    SYN_FAM_ATANH,
    SYN_FAM_LN1P,
    SYN_FAM_EXP,
    SYN_FAM_RS_C0,
    SYN_FAM_POLY
} syn_fam_t;

typedef struct {
    char name[SEED_MAX_IDENT];
    uint8_t fam;
    uint8_t has_scale;
    uint8_t pad[2];
    uint32_t scale_hint;
    uint32_t tol_bits;
    syn_s256_t dom_lo;
    syn_s256_t dom_hi;
    syn_u256_t dom_m; /* max(|lo|, |hi|) */
    uint32_t poly_n;
    syn_s256_t poly_c[SYN_MAX_DEG + 1U];
    /* Solved output */
    uint32_t deg;
    uint32_t scale_k;
    uint32_t term_count;
    syn_s256_t qk_coeffs[SYN_MAX_DEG + 1U];
    syn_u256_t trunc_q96;
    syn_u256_t coeff_q96;
    syn_u256_t round_q96;
    syn_u256_t tol_q96;
    uint64_t max_stage_abs;
} syn_kernel_t;

static char g_syn_src[65536];
static char g_syn_out[131072];
static char g_syn_cert[131072];
static syn_kernel_t g_syn_kernels[SYN_MAX_KERNELS];
static char g_syn_ns[SEED_MAX_IDENT];

/* --- Strictly unsigned 256-bit arithmetic --- */

static syn_u256_t su_zero(void) {
    syn_u256_t r;
    r.w[0] = UINT64_C(0);
    r.w[1] = UINT64_C(0);
    r.w[2] = UINT64_C(0);
    r.w[3] = UINT64_C(0);
    return r;
}

static syn_u256_t su_from_u64(uint64_t v) {
    syn_u256_t r = su_zero();
    r.w[0] = v;
    return r;
}

static bool su_is_zero(syn_u256_t a) {
    return (a.w[0] | a.w[1] | a.w[2] | a.w[3]) == UINT64_C(0);
}

static int su_cmp(syn_u256_t a, syn_u256_t b) {
    for (uint32_t k = 0U; k < 4U; ++k) {
        uint32_t i = 3U - k;
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}

static syn_u256_t su_add(syn_u256_t a, syn_u256_t b) {
    syn_u256_t r;
    uint64_t carry = UINT64_C(0);
    for (uint32_t i = 0U; i < 4U; ++i) {
        uint64_t s0 = a.w[i] + b.w[i];
        uint64_t c0 = (s0 < a.w[i]) ? UINT64_C(1) : UINT64_C(0);
        uint64_t s1 = s0 + carry;
        uint64_t c1 = (s1 < s0) ? UINT64_C(1) : UINT64_C(0);
        r.w[i] = s1;
        carry = c0 | c1;
    }
    return r;
}

static syn_u256_t su_sub(syn_u256_t a, syn_u256_t b) {
    syn_u256_t r;
    uint64_t borrow = UINT64_C(0);
    for (uint32_t i = 0U; i < 4U; ++i) {
        uint64_t d0 = a.w[i] - b.w[i];
        uint64_t br0 = (a.w[i] < b.w[i]) ? UINT64_C(1) : UINT64_C(0);
        uint64_t d1 = d0 - borrow;
        uint64_t br1 = (d0 < borrow) ? UINT64_C(1) : UINT64_C(0);
        r.w[i] = d1;
        borrow = br0 | br1;
    }
    return r;
}

static syn_u256_t su_shl(syn_u256_t a, uint32_t sh) {
    syn_u256_t r = su_zero();
    if (sh >= 256U) return r;
    uint32_t ws = sh >> 6U;
    uint32_t bs = sh & 63U;
    for (uint32_t k = 0U; k < 4U; ++k) {
        uint32_t i = 3U - k;
        if (i < ws) continue;
        uint32_t src = i - ws;
        uint64_t v = a.w[src] << bs;
        if (bs > 0U && src > 0U) {
            v |= a.w[src - 1U] >> (64U - bs);
        }
        r.w[i] = v;
    }
    return r;
}

static syn_u256_t su_shr(syn_u256_t a, uint32_t sh) {
    syn_u256_t r = su_zero();
    if (sh >= 256U) return r;
    uint32_t ws = sh >> 6U;
    uint32_t bs = sh & 63U;
    for (uint32_t i = 0U; i + ws < 4U; ++i) {
        uint32_t src = i + ws;
        uint64_t v = a.w[src] >> bs;
        if (bs > 0U && src + 1U < 4U) {
            v |= a.w[src + 1U] << (64U - bs);
        }
        r.w[i] = v;
    }
    return r;
}

static void su_mul64(uint64_t a, uint64_t b, uint64_t *lo, uint64_t *hi) {
    uint64_t a0 = a & UINT64_C(0xFFFFFFFF);
    uint64_t a1 = a >> 32U;
    uint64_t b0 = b & UINT64_C(0xFFFFFFFF);
    uint64_t b1 = b >> 32U;
    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;
    uint64_t mid1 = (p00 >> 32U) + (p01 & UINT64_C(0xFFFFFFFF));
    uint64_t mid2 = mid1 + (p10 & UINT64_C(0xFFFFFFFF));
    uint64_t c_mid = (mid2 < mid1) ? UINT64_C(1) : UINT64_C(0);
    *lo = (p00 & UINT64_C(0xFFFFFFFF)) | (mid2 << 32U);
    *hi = p11 + (p01 >> 32U) + (p10 >> 32U) + (mid2 >> 32U) + (c_mid << 32U);
}

static syn_u256_t su_mul_u64(syn_u256_t a, uint64_t b) {
    syn_u256_t r;
    uint64_t carry = UINT64_C(0);
    for (uint32_t i = 0U; i < 4U; ++i) {
        uint64_t lo, hi;
        su_mul64(a.w[i], b, &lo, &hi);
        uint64_t s = lo + carry;
        uint64_t c = (s < lo) ? UINT64_C(1) : UINT64_C(0);
        r.w[i] = s;
        carry = hi + c;
    }
    return r;
}

static syn_u256_t su_mul_shift(syn_u256_t a, syn_u256_t b, uint32_t shift) {
    uint64_t acc[8];
    for (uint32_t k = 0U; k < 8U; ++k) acc[k] = UINT64_C(0);
    for (uint32_t i = 0U; i < 4U; ++i) {
        uint64_t carry = UINT64_C(0);
        for (uint32_t j = 0U; j < 4U; ++j) {
            uint64_t lo, hi;
            su_mul64(a.w[i], b.w[j], &lo, &hi);
            uint32_t idx = (i + j) & 7U;
            uint64_t s0 = acc[idx] + lo;
            uint64_t c0 = (s0 < acc[idx]) ? UINT64_C(1) : UINT64_C(0);
            uint64_t s1 = s0 + carry;
            uint64_t c1 = (s1 < s0) ? UINT64_C(1) : UINT64_C(0);
            acc[idx] = s1;
            carry = hi + c0 + c1;
        }
        uint32_t idx_end = (i + 4U) & 7U;
        uint64_t e = acc[idx_end] + carry;
        uint64_t ce = (e < acc[idx_end]) ? UINT64_C(1) : UINT64_C(0);
        acc[idx_end] = e;
        uint32_t p = (idx_end + 1U) & 7U;
        while (ce != UINT64_C(0) && p < 8U) {
            uint64_t np = acc[p] + ce;
            ce = (np < acc[p]) ? UINT64_C(1) : UINT64_C(0);
            acc[p] = np;
            p++;
            if (p == 0U) break;
        }
    }
    syn_u256_t r = su_zero();
    uint32_t ws = shift >> 6U;
    uint32_t bs = shift & 63U;
    for (uint32_t i = 0U; i < 4U; ++i) {
        uint32_t src = i + ws;
        uint64_t v = (src < 8U) ? (acc[src] >> bs) : UINT64_C(0);
        if (bs > 0U && src + 1U < 8U) {
            v |= acc[src + 1U] << (64U - bs);
        }
        r.w[i] = v;
    }
    return r;
}

static syn_u256_t su_mul_shift_ceil(syn_u256_t a, syn_u256_t b, uint32_t shift) {
    syn_u256_t r = su_mul_shift(a, b, shift);
    return su_add(r, su_from_u64(UINT64_C(1)));
}

/* Exact binary restoring division of u256 by u64 (zero hardware signed UB) */
static syn_u256_t su_div_u64(syn_u256_t a, uint64_t d, uint64_t *rem_out) {
    if (d == UINT64_C(0)) {
        if (rem_out) *rem_out = UINT64_C(0);
        return su_zero();
    }
    syn_u256_t q = su_zero();
    uint64_t rem = UINT64_C(0);
    for (uint32_t k = 0U; k < 256U; ++k) {
        uint32_t bit_idx = 255U - k;
        uint32_t limb = bit_idx >> 6U;
        uint32_t bpos = bit_idx & 63U;
        uint64_t bit = (a.w[limb] >> bpos) & UINT64_C(1);
        uint64_t rhi = (rem >> 63U) & UINT64_C(1);
        rem = (rem << 1U) | bit;
        if (rhi != UINT64_C(0) || rem >= d) {
            rem -= d;
            q.w[limb] |= (UINT64_C(1) << bpos);
        }
    }
    if (rem_out) *rem_out = rem;
    return q;
}

static syn_u256_t su_div_u64_ceil(syn_u256_t a, uint64_t d) {
    uint64_t rem = UINT64_C(0);
    syn_u256_t q = su_div_u64(a, d, &rem);
    if (rem != UINT64_C(0)) {
        q = su_add(q, su_from_u64(UINT64_C(1)));
    }
    return q;
}

/* Fixed-point division (a << SYN_FRAC) / b via restoring binary division */
static syn_u256_t su_div_q(syn_u256_t num, syn_u256_t den) {
    if (su_is_zero(den)) return su_zero();
    uint64_t ext[8];
    for (uint32_t i = 0U; i < 8U; ++i) ext[i] = UINT64_C(0);
    uint32_t ws = SYN_FRAC >> 6U;
    uint32_t bs = SYN_FRAC & 63U;
    for (uint32_t i = 0U; i < 4U; ++i) {
        if (i + ws < 8U) ext[i + ws] |= num.w[i] << bs;
        if (bs > 0U && i + ws + 1U < 8U) ext[i + ws + 1U] |= num.w[i] >> (64U - bs);
    }
    syn_u256_t q = su_zero();
    syn_u256_t rem = su_zero();
    for (uint32_t k = 0U; k < 512U; ++k) {
        uint32_t b = 511U - k;
        uint64_t carry = (ext[b >> 6U] >> (b & 63U)) & UINT64_C(1);
        uint64_t rtop = (rem.w[3] >> 63U) & UINT64_C(1);
        rem = su_shl(rem, 1U);
        rem.w[0] |= carry;
        if (rtop != UINT64_C(0) || su_cmp(rem, den) >= 0) {
            rem = su_sub(rem, den);
            if (b < 256U) {
                q.w[b >> 6U] |= (UINT64_C(1) << (b & 63U));
            }
        }
    }
    return q;
}

static syn_u256_t su_div_q_ceil(syn_u256_t num, syn_u256_t den) {
    return su_add(su_div_q(num, den), su_from_u64(UINT64_C(1)));
}

/* --- Signed 256-bit @ Q96 --- */

static syn_s256_t ss_zero(void) {
    syn_s256_t r;
    r.mag = su_zero();
    r.neg = 0U;
    return r;
}

static syn_s256_t ss_from_u64(uint64_t v) {
    syn_s256_t r = ss_zero();
    r.mag = su_shl(su_from_u64(v), SYN_FRAC);
    return r;
}

static syn_s256_t ss_norm(syn_s256_t a) {
    if (su_is_zero(a.mag)) a.neg = 0U;
    return a;
}

static syn_s256_t ss_add(syn_s256_t a, syn_s256_t b) {
    syn_s256_t r = ss_zero();
    if (a.neg == b.neg) {
        r.neg = a.neg;
        r.mag = su_add(a.mag, b.mag);
    } else if (su_cmp(a.mag, b.mag) >= 0) {
        r.neg = a.neg;
        r.mag = su_sub(a.mag, b.mag);
    } else {
        r.neg = b.neg;
        r.mag = su_sub(b.mag, a.mag);
    }
    return ss_norm(r);
}

static syn_s256_t ss_sub(syn_s256_t a, syn_s256_t b) {
    b.neg ^= 1U;
    return ss_add(a, b);
}

static syn_s256_t ss_mul(syn_s256_t a, syn_s256_t b) {
    syn_s256_t r = ss_zero();
    r.neg = a.neg ^ b.neg;
    r.mag = su_mul_shift(a.mag, b.mag, SYN_FRAC);
    return ss_norm(r);
}

static syn_s256_t ss_mul_u64(syn_s256_t a, uint64_t b) {
    syn_s256_t r = ss_zero();
    r.neg = a.neg;
    r.mag = su_mul_u64(a.mag, b);
    return ss_norm(r);
}

static syn_s256_t ss_div_u64(syn_s256_t a, uint64_t b) {
    syn_s256_t r = ss_zero();
    r.neg = a.neg;
    r.mag = su_div_u64(a.mag, b, NULL);
    return ss_norm(r);
}

/* Round s256@Q96 to nearest signed value at scale Q_k (stored as magnitude + neg) */
static syn_s256_t ss_round_to_qk(syn_s256_t v, uint32_t k, syn_u256_t *out_abs_err_q96) {
    uint32_t sh = SYN_FRAC - k;
    syn_u256_t half = su_shl(su_from_u64(UINT64_C(1)), sh - 1U);
    syn_u256_t rounded_qk = su_shr(su_add(v.mag, half), sh);
    syn_u256_t back_q96 = su_shl(rounded_qk, sh);
    if (out_abs_err_q96) {
        *out_abs_err_q96 = (su_cmp(v.mag, back_q96) >= 0) ? su_sub(v.mag, back_q96)
                                                          : su_sub(back_q96, v.mag);
    }
    syn_s256_t r = ss_zero();
    r.neg = v.neg;
    r.mag = rounded_qk;
    return ss_norm(r);
}

static void su_format_dec(syn_u256_t v, seed_buf_t *out) {
    if (su_is_zero(v)) {
        seed_buf_putc(out, '0');
        return;
    }
    char digits[96];
    uint32_t len = 0U;
    syn_u256_t cur = v;
    while (!su_is_zero(cur) && len < 95U) {
        uint64_t rem = UINT64_C(0);
        cur = su_div_u64(cur, UINT64_C(10), &rem);
        digits[len++] = (char)('0' + (uint8_t)rem);
    }
    for (uint32_t i = 0U; i < len; ++i) {
        seed_buf_putc(out, digits[(len - 1U) - i]);
    }
}

static void ss_format_i64_dec(syn_s256_t v, seed_buf_t *out) {
    if (v.neg && !su_is_zero(v.mag)) {
        seed_buf_putc(out, '-');
    }
    seed_buf_put_u64(out, v.mag.w[0]);
}

/* --- Analytic math series at Q96 (zero float) --- */

static syn_u256_t calc_atan_inv_q96(uint64_t k) {
    syn_u256_t term = su_div_u64(su_shl(su_from_u64(UINT64_C(1)), SYN_FRAC), k, NULL);
    syn_u256_t sum = term;
    uint64_t k2 = k * k;
    for (uint64_t n = 1U; n < 200U; ++n) {
        term = su_div_u64(term, k2, NULL);
        if (su_is_zero(term)) break;
        syn_u256_t c = su_div_u64(term, 2U * n + 1U, NULL);
        sum = (n & 1U) ? su_sub(sum, c) : su_add(sum, c);
    }
    return sum;
}

static void calc_sincos_q96(syn_s256_t ang, syn_s256_t *out_sin, syn_s256_t *out_cos) {
    syn_s256_t x2 = ss_mul(ang, ang);
    syn_s256_t s = ang;
    syn_s256_t c = ss_from_u64(UINT64_C(1));
    syn_s256_t ts = ang;
    syn_s256_t tc = ss_from_u64(UINT64_C(1));
    for (uint64_t k = 1U; k < 28U; ++k) {
        tc = ss_div_u64(ss_mul(tc, x2), (2U * k - 1U) * (2U * k));
        tc.neg ^= 1U;
        c = ss_add(c, tc);
        ts = ss_div_u64(ss_mul(ts, x2), (2U * k) * (2U * k + 1U));
        ts.neg ^= 1U;
        s = ss_add(s, ts);
    }
    *out_sin = s;
    *out_cos = c;
}

static syn_s256_t g_rsc0_exact[20];
static bool g_rsc0_ready = false;

static void ensure_rsc0_coeffs(void) {
    if (g_rsc0_ready) return;
    syn_u256_t a5 = calc_atan_inv_q96(UINT64_C(5));
    syn_u256_t a239 = calc_atan_inv_q96(UINT64_C(239));
    syn_u256_t pi_val = su_sub(su_shl(a5, 4U), su_shl(a239, 2U));
    syn_s256_t pi_s = ss_zero();
    pi_s.mag = pi_val;
    syn_s256_t two_pi = ss_mul_u64(pi_s, UINT64_C(2));
    syn_s256_t phi0 = ss_div_u64(ss_mul_u64(pi_s, UINT64_C(5)), UINT64_C(8));
    phi0.neg = 1U;
    syn_s256_t s_phi0, c_phi0;
    calc_sincos_q96(phi0, &s_phi0, &c_phi0);

    const uint32_t M = 20U;
    syn_s256_t tp_pow[20];
    syn_s256_t num[20];
    syn_s256_t den[20];
    tp_pow[0] = ss_from_u64(UINT64_C(1));
    for (uint32_t k = 1U; k < M; ++k) {
        tp_pow[k] = ss_div_u64(ss_mul(tp_pow[k - 1U], two_pi), (uint64_t)k);
    }
    for (uint32_t k = 0U; k < M; ++k) {
        uint32_t m4 = k & 3U;
        if (m4 == 0U) {
            num[k] = ss_mul(c_phi0, tp_pow[k]);
        } else if (m4 == 1U) {
            num[k] = ss_mul(s_phi0, tp_pow[k]);
            num[k].neg ^= 1U;
        } else if (m4 == 2U) {
            num[k] = ss_mul(c_phi0, tp_pow[k]);
            num[k].neg ^= 1U;
        } else {
            num[k] = ss_mul(s_phi0, tp_pow[k]);
        }
        syn_s256_t d = ss_from_u64(UINT64_C(1));
        for (uint32_t j = 1U; j <= 2U * k; ++j) {
            d = ss_div_u64(ss_mul(d, two_pi), (uint64_t)j);
        }
        d.neg = ((k + 1U) & 1U) ? 1U : 0U;
        den[k] = d;
    }
    for (uint32_t k = 0U; k < M; ++k) {
        syn_s256_t acc = num[k];
        for (uint32_t j = 1U; j <= k; ++j) {
            acc = ss_sub(acc, ss_mul(den[j], g_rsc0_exact[k - j]));
        }
        acc.neg ^= 1U;
        g_rsc0_exact[k] = ss_norm(acc);
    }
    g_rsc0_ready = true;
}

static bool synth_family_coeffs(const syn_kernel_t *kr, uint32_t deg,
                                syn_s256_t coeffs[SYN_MAX_DEG + 1U],
                                uint32_t *out_terms, syn_u256_t *out_trunc_q96,
                                syn_u256_t *out_eval_m) {
    for (uint32_t i = 0U; i <= SYN_MAX_DEG; ++i) coeffs[i] = ss_zero();
    syn_u256_t one = su_shl(su_from_u64(UINT64_C(1)), SYN_FRAC);
    syn_u256_t m = kr->dom_m;
    syn_u256_t m2 = su_mul_shift_ceil(m, m, SYN_FRAC);

    if (kr->fam == (uint8_t)SYN_FAM_COS) {
        uint32_t nterms = deg + 1U;
        syn_s256_t cur = ss_from_u64(UINT64_C(1));
        coeffs[0] = cur;
        for (uint32_t k = 1U; k < nterms; ++k) {
            cur = ss_div_u64(cur, (uint64_t)(2U * k - 1U) * (uint64_t)(2U * k));
            cur.neg ^= 1U;
            coeffs[k] = cur;
        }
        syn_u256_t tail = one;
        for (uint32_t j = 1U; j <= 2U * nterms; ++j) {
            tail = su_div_u64_ceil(su_mul_shift_ceil(tail, m, SYN_FRAC), (uint64_t)j);
        }
        *out_terms = nterms;
        *out_trunc_q96 = tail;
        *out_eval_m = m2;
        return true;
    }
    if (kr->fam == (uint8_t)SYN_FAM_SIN) {
        uint32_t nterms = deg + 1U;
        syn_s256_t cur = ss_from_u64(UINT64_C(1));
        coeffs[0] = cur;
        for (uint32_t k = 1U; k < nterms; ++k) {
            cur = ss_div_u64(cur, (uint64_t)(2U * k) * (uint64_t)(2U * k + 1U));
            cur.neg ^= 1U;
            coeffs[k] = cur;
        }
        syn_u256_t tail = one;
        for (uint32_t j = 1U; j <= 2U * nterms + 1U; ++j) {
            tail = su_div_u64_ceil(su_mul_shift_ceil(tail, m, SYN_FRAC), (uint64_t)j);
        }
        *out_terms = nterms;
        *out_trunc_q96 = tail;
        *out_eval_m = m2;
        return true;
    }
    if (kr->fam == (uint8_t)SYN_FAM_ATANH) {
        uint32_t nterms = deg + 1U;
        for (uint32_t k = 0U; k < nterms; ++k) {
            coeffs[k] = ss_div_u64(ss_from_u64(UINT64_C(1)), (uint64_t)(2U * k + 1U));
        }
        if (su_cmp(m2, one) >= 0) return false;
        syn_u256_t pow = m;
        for (uint32_t k = 0U; k < nterms; ++k) {
            pow = su_mul_shift_ceil(pow, m2, SYN_FRAC);
        }
        syn_u256_t den_geom = su_sub(one, m2);
        syn_u256_t tail = su_div_q_ceil(su_div_u64_ceil(pow, (uint64_t)(2U * nterms + 1U)),
                                        den_geom);
        *out_terms = nterms;
        *out_trunc_q96 = tail;
        *out_eval_m = m2;
        return true;
    }
    if (kr->fam == (uint8_t)SYN_FAM_LN1P) {
        uint32_t nterms = deg + 1U;
        coeffs[0] = ss_zero();
        for (uint32_t k = 1U; k < nterms; ++k) {
            syn_s256_t c = ss_div_u64(ss_from_u64(UINT64_C(1)), (uint64_t)k);
            c.neg = (k & 1U) ? 0U : 1U;
            coeffs[k] = c;
        }
        if (su_cmp(m, one) >= 0) return false;
        syn_u256_t pow = one;
        for (uint32_t k = 0U; k < nterms; ++k) {
            pow = su_mul_shift_ceil(pow, m, SYN_FRAC);
        }
        syn_u256_t tail = su_div_q_ceil(su_div_u64_ceil(pow, (uint64_t)nterms), su_sub(one, m));
        *out_terms = nterms;
        *out_trunc_q96 = tail;
        *out_eval_m = m;
        return true;
    }
    if (kr->fam == (uint8_t)SYN_FAM_EXP) {
        uint32_t nterms = deg + 1U;
        syn_s256_t cur = ss_from_u64(UINT64_C(1));
        coeffs[0] = cur;
        for (uint32_t k = 1U; k < nterms; ++k) {
            cur = ss_div_u64(cur, (uint64_t)k);
            coeffs[k] = cur;
        }
        syn_u256_t tail = su_shl(su_from_u64(UINT64_C(4)), SYN_FRAC);
        for (uint32_t j = 1U; j <= nterms; ++j) {
            tail = su_div_u64_ceil(su_mul_shift_ceil(tail, m, SYN_FRAC), (uint64_t)j);
        }
        *out_terms = nterms;
        *out_trunc_q96 = tail;
        *out_eval_m = m;
        return true;
    }
    if (kr->fam == (uint8_t)SYN_FAM_RS_C0) {
        if (deg >= 18U) return false;
        ensure_rsc0_coeffs();
        uint32_t nterms = deg + 1U;
        for (uint32_t k = 0U; k < nterms; ++k) {
            coeffs[k] = g_rsc0_exact[k];
        }
        syn_u256_t pow = one;
        for (uint32_t k = 0U; k < nterms; ++k) {
            pow = su_mul_shift_ceil(pow, m, SYN_FRAC);
        }
        /* Conservative enclosure: |q[nterms]| * M^nterms * 4 (ratio <= 4/9 < 1/2) */
        syn_u256_t tail = su_mul_u64(su_mul_shift_ceil(g_rsc0_exact[nterms].mag, pow, SYN_FRAC),
                                     UINT64_C(4));
        *out_terms = nterms;
        *out_trunc_q96 = tail;
        *out_eval_m = m;
        return true;
    }
    if (kr->fam == (uint8_t)SYN_FAM_POLY) {
        if (kr->poly_n == 0U || deg + 1U < kr->poly_n) return false;
        for (uint32_t k = 0U; k < kr->poly_n; ++k) coeffs[k] = kr->poly_c[k];
        *out_terms = kr->poly_n;
        *out_trunc_q96 = su_zero();
        *out_eval_m = m;
        return true;
    }
    return false;
}

static seed_unit_t g_syn_unit;

static bool synth_solve_kernel_ex(syn_kernel_t *kr, uint32_t floor_deg) {
    uint32_t scales[8] = {24U, 28U, 32U, 36U, 40U, 44U, 48U, 52U};
    uint32_t nscales = kr->has_scale ? 1U : 8U;
    if (kr->has_scale) scales[0] = kr->scale_hint;

    syn_u256_t tol_q96 = su_shl(su_from_u64(UINT64_C(1)), SYN_FRAC - kr->tol_bits);
    uint32_t min_deg = (kr->fam == (uint8_t)SYN_FAM_POLY && kr->poly_n > 0U)
                           ? (kr->poly_n - 1U)
                           : (floor_deg > 1U ? floor_deg : 1U);
    uint32_t max_deg = (kr->fam == (uint8_t)SYN_FAM_RS_C0) ? 16U : 20U;
    if (kr->fam == (uint8_t)SYN_FAM_POLY && kr->poly_n > 0U) {
        max_deg = kr->poly_n - 1U;
    }

    for (uint32_t deg = min_deg; deg <= max_deg; ++deg) {
        syn_s256_t exact_c[SYN_MAX_DEG + 1U];
        uint32_t nterms = 0U;
        syn_u256_t trunc_q96 = su_zero();
        syn_u256_t eval_m = su_zero();
        if (!synth_family_coeffs(kr, deg, exact_c, &nterms, &trunc_q96, &eval_m)) {
            continue;
        }
        bool is_odd_x = (kr->fam == (uint8_t)SYN_FAM_SIN || kr->fam == (uint8_t)SYN_FAM_ATANH);
        syn_u256_t eff_trunc = is_odd_x ? su_mul_shift_ceil(trunc_q96, kr->dom_m, SYN_FRAC)
                                        : trunc_q96;
        if (su_cmp(eff_trunc, tol_q96) > 0) {
            continue;
        }

        for (uint32_t si = 0U; si < nscales; ++si) {
            uint32_t k = scales[si];
            if (k < 16U || k > 56U) continue;
            uint32_t sh = SYN_FRAC - k;
            syn_u256_t ulp_q96 = su_shl(su_from_u64(UINT64_C(1)), sh);
            syn_s256_t qk_c[SYN_MAX_DEG + 1U];
            syn_u256_t coeff_err = su_zero();
            syn_u256_t m_pow = su_shl(su_from_u64(UINT64_C(1)), SYN_FRAC);
            bool overflow = false;

            for (uint32_t j = 0U; j < nterms; ++j) {
                syn_u256_t ce = su_zero();
                qk_c[j] = ss_round_to_qk(exact_c[j], k, &ce);
                if (qk_c[j].mag.w[1] != UINT64_C(0) || qk_c[j].mag.w[2] != UINT64_C(0) ||
                    qk_c[j].mag.w[3] != UINT64_C(0) || qk_c[j].mag.w[0] >= SYN_I64_SAFE_LIM) {
                    overflow = true;
                    break;
                }
                syn_u256_t term_ce = su_mul_shift_ceil(ce, m_pow, SYN_FRAC);
                coeff_err = su_add(coeff_err, term_ce);
                m_pow = su_mul_shift_ceil(m_pow, eval_m, SYN_FRAC);
            }
            if (overflow) continue;

            /* Propagate Horner absolute stage bound & rounding error (from top down) */
            syn_u256_t acc_abs_q96 = su_shl(qk_c[nterms - 1U].mag, sh);
            uint64_t max_stage = qk_c[nterms - 1U].mag.w[0];
            syn_u256_t round_err = su_zero();
            for (uint32_t step = 1U; step < nterms; ++step) {
                uint32_t idx = (nterms - 1U) - step;
                syn_u256_t prod_q96 = su_mul_shift_ceil(acc_abs_q96, eval_m, SYN_FRAC);
                syn_u256_t prod_qk = su_shr(su_add(prod_q96, su_sub(ulp_q96, su_from_u64(1U))), sh);
                if (prod_qk.w[1] != UINT64_C(0) || prod_qk.w[2] != UINT64_C(0) ||
                    prod_qk.w[3] != UINT64_C(0) || prod_qk.w[0] >= SYN_I64_SAFE_LIM) {
                    overflow = true;
                    break;
                }
                if (prod_qk.w[0] > max_stage) max_stage = prod_qk.w[0];
                syn_u256_t c_q96 = su_shl(qk_c[idx].mag, sh);
                acc_abs_q96 = su_add(prod_q96, c_q96);
                syn_u256_t acc_qk = su_shr(su_add(acc_abs_q96, su_sub(ulp_q96, su_from_u64(1U))), sh);
                if (acc_qk.w[1] != UINT64_C(0) || acc_qk.w[2] != UINT64_C(0) ||
                    acc_qk.w[3] != UINT64_C(0) || acc_qk.w[0] >= SYN_I64_SAFE_LIM) {
                    overflow = true;
                    break;
                }
                if (acc_qk.w[0] > max_stage) max_stage = acc_qk.w[0];
                round_err = su_add(su_mul_shift_ceil(round_err, eval_m, SYN_FRAC), ulp_q96);
            }
            if (overflow) continue;
            if (is_odd_x) {
                coeff_err = su_mul_shift_ceil(coeff_err, kr->dom_m, SYN_FRAC);
                round_err = su_add(su_mul_shift_ceil(round_err, kr->dom_m, SYN_FRAC), ulp_q96);
                syn_u256_t fin_q96 = su_mul_shift_ceil(acc_abs_q96, kr->dom_m, SYN_FRAC);
                syn_u256_t fin_qk = su_shr(su_add(fin_q96, su_sub(ulp_q96, su_from_u64(1U))), sh);
                if (fin_qk.w[1] != UINT64_C(0) || fin_qk.w[2] != UINT64_C(0) ||
                    fin_qk.w[3] != UINT64_C(0) || fin_qk.w[0] >= SYN_I64_SAFE_LIM) {
                    continue;
                }
                if (fin_qk.w[0] > max_stage) max_stage = fin_qk.w[0];
            }

            syn_u256_t total_err = su_add(su_add(eff_trunc, coeff_err), round_err);
            if (su_cmp(total_err, tol_q96) <= 0) {
                kr->deg = deg;
                kr->scale_k = k;
                kr->term_count = nterms;
                for (uint32_t j = 0U; j < nterms; ++j) kr->qk_coeffs[j] = qk_c[j];
                kr->trunc_q96 = eff_trunc;
                kr->coeff_q96 = coeff_err;
                kr->round_q96 = round_err;
                kr->tol_q96 = tol_q96;
                kr->max_stage_abs = max_stage;
                return true;
            }
        }
    }
    return false;
}

static bool synth_solve_kernel(syn_kernel_t *kr) {
    return synth_solve_kernel_ex(kr, 1U);
}

/* --- `.smath` parser --- */

static bool syn_memeq(const void *a, const void *b, size_t n) {
    const uint8_t *pa = (const uint8_t *)a;
    const uint8_t *pb = (const uint8_t *)b;
    for (size_t i = 0U; i < n; ++i) {
        if (pa[i] != pb[i]) return false;
    }
    return true;
}

static bool syn_is_space(char c) {
    return c == ' ' || c == '\t' || c == '\r';
}

static bool syn_parse_u64(const char *s, size_t len, uint64_t *out) {
    if (len == 0U) return false;
    uint64_t v = UINT64_C(0);
    for (size_t i = 0U; i < len; ++i) {
        char c = s[i];
        if (c < '0' || c > '9') return false;
        v = v * UINT64_C(10) + (uint64_t)(uint8_t)(c - '0');
    }
    *out = v;
    return true;
}

static bool syn_parse_rat(const char *s, size_t len, syn_s256_t *out) {
    if (len == 0U) return false;
    uint8_t neg = 0U;
    size_t i = 0U;
    if (s[i] == '-') {
        neg = 1U;
        i++;
    } else if (s[i] == '+') {
        i++;
    }
    size_t slash = len;
    for (size_t j = i; j < len; ++j) {
        if (s[j] == '/') {
            slash = j;
            break;
        }
    }
    uint64_t num = UINT64_C(0);
    uint64_t den = UINT64_C(1);
    if (!syn_parse_u64(s + i, slash - i, &num)) return false;
    if (slash < len) {
        if (!syn_parse_u64(s + slash + 1U, len - (slash + 1U), &den) || den == UINT64_C(0)) {
            return false;
        }
    }
    syn_s256_t r = ss_zero();
    r.neg = neg;
    r.mag = su_div_u64(su_shl(su_from_u64(num), SYN_FRAC), den, NULL);
    *out = ss_norm(r);
    return true;
}

static uint32_t syn_parse_smath(const char *src, size_t len) {
    seed_strcpy_s(g_syn_ns, sizeof(g_syn_ns), "seed_synth_out");
    uint32_t kcount = 0U;
    size_t pos = 0U;
    while (pos < len) {
        size_t end = pos;
        while (end < len && src[end] != '\n') end++;
        size_t ls = pos;
        while (ls < end && syn_is_space(src[ls])) ls++;
        size_t le = end;
        while (le > ls && syn_is_space(src[le - 1U])) le--;
        pos = (end < len) ? (end + 1U) : end;

        if (ls >= le) continue;
        if (src[ls] == '#' || (src[ls] == '/' && ls + 1U < le && src[ls + 1U] == '/')) continue;

        /* Tokenize whitespace-separated words */
        const char *tok_p[32];
        size_t tok_l[32];
        uint32_t nt = 0U;
        size_t i = ls;
        while (i < le && nt < 32U) {
            while (i < le && syn_is_space(src[i])) i++;
            if (i >= le) break;
            size_t ts = i;
            while (i < le && !syn_is_space(src[i])) i++;
            tok_p[nt] = src + ts;
            tok_l[nt] = i - ts;
            nt++;
        }
        if (nt >= 2U && tok_l[0] == 9U && syn_memeq(tok_p[0], "namespace", 9U)) {
            size_t cp = (tok_l[1] < sizeof(g_syn_ns) - 1U) ? tok_l[1] : (sizeof(g_syn_ns) - 1U);
            seed_memcpy_s(g_syn_ns, tok_p[1], cp);
            g_syn_ns[cp] = '\0';
            continue;
        }
        if (nt >= 2U && tok_l[0] == 6U && syn_memeq(tok_p[0], "kernel", 6U) &&
            kcount < SYN_MAX_KERNELS) {
            syn_kernel_t *kr = &g_syn_kernels[kcount];
            seed_memset_s(kr, 0U, sizeof(*kr));
            size_t cp = (tok_l[1] < sizeof(kr->name) - 1U) ? tok_l[1] : (sizeof(kr->name) - 1U);
            seed_memcpy_s(kr->name, tok_p[1], cp);
            kr->name[cp] = '\0';
            kr->tol_bits = 32U;
            for (uint32_t ti = 2U; ti < nt; ++ti) {
                const char *tp = tok_p[ti];
                size_t tl = tok_l[ti];
                size_t eq = tl;
                for (size_t j = 0U; j < tl; ++j) {
                    if (tp[j] == '=') {
                        eq = j;
                        break;
                    }
                }
                if (eq >= tl) continue;
                const char *vp = tp + eq + 1U;
                size_t vl = tl - (eq + 1U);
                if (eq == 6U && syn_memeq(tp, "family", 6U)) {
                    if (vl == 3U && syn_memeq(vp, "cos", 3U)) kr->fam = (uint8_t)SYN_FAM_COS;
                    else if (vl == 3U && syn_memeq(vp, "sin", 3U)) kr->fam = (uint8_t)SYN_FAM_SIN;
                    else if (vl == 5U && syn_memeq(vp, "atanh", 5U)) kr->fam = (uint8_t)SYN_FAM_ATANH;
                    else if (vl == 4U && syn_memeq(vp, "ln1p", 4U)) kr->fam = (uint8_t)SYN_FAM_LN1P;
                    else if (vl == 3U && syn_memeq(vp, "exp", 3U)) kr->fam = (uint8_t)SYN_FAM_EXP;
                    else if (vl == 5U && syn_memeq(vp, "rs_c0", 5U)) kr->fam = (uint8_t)SYN_FAM_RS_C0;
                    else if (vl == 4U && syn_memeq(vp, "poly", 4U)) kr->fam = (uint8_t)SYN_FAM_POLY;
                } else if (eq == 6U && syn_memeq(tp, "dom_lo", 6U)) {
                    (void)syn_parse_rat(vp, vl, &kr->dom_lo);
                } else if (eq == 6U && syn_memeq(tp, "dom_hi", 6U)) {
                    (void)syn_parse_rat(vp, vl, &kr->dom_hi);
                } else if (eq == 8U && syn_memeq(tp, "tol_bits", 8U)) {
                    uint64_t tv = UINT64_C(32);
                    if (syn_parse_u64(vp, vl, &tv) && tv >= 4U && tv <= 56U) {
                        kr->tol_bits = (uint32_t)tv;
                    }
                } else if (eq == 5U && syn_memeq(tp, "scale", 5U)) {
                    uint64_t sv = UINT64_C(48);
                    if (syn_parse_u64(vp, vl, &sv) && sv >= 16U && sv <= 56U) {
                        kr->has_scale = 1U;
                        kr->scale_hint = (uint32_t)sv;
                    }
                } else if (eq == 6U && syn_memeq(tp, "coeffs", 6U)) {
                    size_t cs = 0U;
                    while (cs < vl && kr->poly_n <= SYN_MAX_DEG) {
                        size_t ce = cs;
                        while (ce < vl && vp[ce] != ',') ce++;
                        if (syn_parse_rat(vp + cs, ce - cs, &kr->poly_c[kr->poly_n])) {
                            kr->poly_n++;
                        }
                        cs = (ce < vl) ? (ce + 1U) : ce;
                    }
                }
            }
            kr->dom_m = (su_cmp(kr->dom_lo.mag, kr->dom_hi.mag) >= 0) ? kr->dom_lo.mag
                                                                      : kr->dom_hi.mag;
            kcount++;
        }
    }
    return kcount;
}

static void syn_emit_seed(uint32_t kcount, seed_buf_t *out) {
    seed_buf_puts(out, "namespace ");
    seed_buf_puts(out, g_syn_ns);
    seed_buf_puts(out, "\n\n// Auto-synthesized by Seed v2.0.0 `seed synth` (0 float, 0 manual tables)\n\n");

    for (uint32_t ki = 0U; ki < kcount; ++ki) {
        const syn_kernel_t *kr = &g_syn_kernels[ki];
        bool is_even = (kr->fam == (uint8_t)SYN_FAM_COS);
        bool is_odd_x = (kr->fam == (uint8_t)SYN_FAM_SIN || kr->fam == (uint8_t)SYN_FAM_ATANH);
        seed_buf_puts(out, "// deg=");
        seed_buf_put_u64(out, (uint64_t)kr->deg);
        seed_buf_puts(out, " scale=Q");
        seed_buf_put_u64(out, (uint64_t)kr->scale_k);
        seed_buf_puts(out, " tol_bits=");
        seed_buf_put_u64(out, (uint64_t)kr->tol_bits);
        seed_buf_puts(out, " max_stage_abs=");
        seed_buf_put_u64(out, kr->max_stage_abs);
        seed_buf_puts(out, "\npub fn ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "(x: Scaled<i64, -");
        seed_buf_put_u64(out, (uint64_t)kr->scale_k);
        seed_buf_puts(out, ">) -> Scaled<i64, -");
        seed_buf_put_u64(out, (uint64_t)kr->scale_k);
        seed_buf_puts(out, "> {\n");

        uint32_t tail_n = (kr->term_count > 1U) ? (kr->term_count - 1U) : 0U;
        if (tail_n > 0U) {
            seed_buf_puts(out, "    let k_tail: Vector<i64, ");
            seed_buf_put_u64(out, (uint64_t)tail_n);
            seed_buf_puts(out, "> = [\n");
            for (uint32_t j = 0U; j < tail_n; ++j) {
                uint32_t cidx = (tail_n - 1U) - j;
                seed_buf_puts(out, "        ");
                ss_format_i64_dec(kr->qk_coeffs[cidx], out);
                if (j + 1U < tail_n) seed_buf_putc(out, ',');
                seed_buf_putc(out, '\n');
            }
            seed_buf_puts(out, "    ]\n");
        }
        if (is_even || is_odd_x) {
            seed_buf_puts(out, "    let arg: i64 = mul_shr(x, x, ");
            seed_buf_put_u64(out, (uint64_t)kr->scale_k);
            seed_buf_puts(out, ")\n");
        } else {
            seed_buf_puts(out, "    let arg: i64 = x\n");
        }
        seed_buf_puts(out, "    let mut acc: i64 = ");
        ss_format_i64_dec(kr->qk_coeffs[kr->term_count - 1U], out);
        seed_buf_putc(out, '\n');
        if (tail_n > 0U) {
            seed_buf_puts(out, "    step(");
            seed_buf_put_u64(out, (uint64_t)tail_n);
            seed_buf_puts(out, ") j {\n");
            seed_buf_puts(out, "        let prod = mul_shr(acc, arg, ");
            seed_buf_put_u64(out, (uint64_t)kr->scale_k);
            seed_buf_puts(out, ")\n");
            seed_buf_puts(out, "        acc = k_tail[j] wrap+ prod\n    }\n");
        }
        if (is_odd_x) {
            seed_buf_puts(out, "    mul_shr(x, acc, ");
            seed_buf_put_u64(out, (uint64_t)kr->scale_k);
            seed_buf_puts(out, ")\n}\n\n");
        } else {
            seed_buf_puts(out, "    acc\n}\n\n");
        }
    }

    seed_buf_puts(out, "test \"synth_kat\" {\n");
    for (uint32_t ki = 0U; ki < kcount; ++ki) {
        const syn_kernel_t *kr = &g_syn_kernels[ki];
        bool is_odd_x = (kr->fam == (uint8_t)SYN_FAM_SIN || kr->fam == (uint8_t)SYN_FAM_ATANH);
        seed_buf_puts(out, "    assert_eq(");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "(0), ");
        if (is_odd_x) {
            seed_buf_putc(out, '0');
        } else {
            ss_format_i64_dec(kr->qk_coeffs[0], out);
        }
        seed_buf_puts(out, ")\n");
    }
    seed_buf_puts(out, "}\n");
}

static void syn_emit_lean_cert(uint32_t kcount, seed_buf_t *out) {
    seed_buf_puts(out, "/- SPDX-License-Identifier: MIT -/\n");
    seed_buf_puts(out, "/- Auto-generated Pure-Init Lean 4 certificate by Seed v2.0.0 `seed synth`. -/\n");
    seed_buf_puts(out, "namespace ");
    seed_buf_puts(out, g_syn_ns);
    seed_buf_puts(out, "Cert\n\n");
    for (uint32_t ki = 0U; ki < kcount; ++ki) {
        const syn_kernel_t *kr = &g_syn_kernels[ki];
        seed_buf_puts(out, "def ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "_trunc : Nat := ");
        su_format_dec(kr->trunc_q96, out);
        seed_buf_puts(out, "\ndef ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "_coeff : Nat := ");
        su_format_dec(kr->coeff_q96, out);
        seed_buf_puts(out, "\ndef ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "_round : Nat := ");
        su_format_dec(kr->round_q96, out);
        seed_buf_puts(out, "\ndef ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "_tol : Nat := ");
        su_format_dec(kr->tol_q96, out);
        seed_buf_puts(out, "\ndef ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "_max_abs : Nat := ");
        seed_buf_put_u64(out, kr->max_stage_abs);
        seed_buf_puts(out, "\n\ntheorem ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "_err_budget :\n    ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "_trunc + ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "_coeff + ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "_round ≤ ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "_tol := by\n  unfold ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "_trunc ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "_coeff ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "_round ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "_tol\n  omega\n\ntheorem ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "_no_overflow : ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "_max_abs < 2305843009213693952 := by\n  unfold ");
        seed_buf_puts(out, kr->name);
        seed_buf_puts(out, "_max_abs\n  omega\n\n");
    }
    seed_buf_puts(out, "end ");
    seed_buf_puts(out, g_syn_ns);
    seed_buf_puts(out, "Cert\n");
}

static bool syn_write_file(const char *path, const char *data, size_t len) {
    FILE *fp = fopen(path, "wb");
    if (!fp) return false;
    size_t w = fwrite(data, 1U, len, fp);
    fclose(fp);
    return w == len;
}

static syn_s256_t syn_eval_ref_q96(const syn_kernel_t *kr, syn_s256_t x_q96) {
    uint32_t ref_deg = (kr->fam == (uint8_t)SYN_FAM_RS_C0) ? 16U
                       : (kr->fam == (uint8_t)SYN_FAM_POLY && kr->poly_n > 0U) ? (kr->poly_n - 1U)
                       : 16U;
    syn_s256_t c[SYN_MAX_DEG + 1U];
    uint32_t nterms = 0U;
    syn_u256_t trunc = su_zero(), evm = su_zero();
    if (!synth_family_coeffs(kr, ref_deg, c, &nterms, &trunc, &evm) || nterms == 0U) {
        return ss_zero();
    }
    bool is_even = (kr->fam == (uint8_t)SYN_FAM_COS);
    bool is_odd_x = (kr->fam == (uint8_t)SYN_FAM_SIN || kr->fam == (uint8_t)SYN_FAM_ATANH);
    syn_s256_t arg = (is_even || is_odd_x) ? ss_mul(x_q96, x_q96) : x_q96;
    syn_s256_t acc = c[nterms - 1U];
    for (uint32_t s = 1U; s < nterms; ++s) {
        uint32_t idx = (nterms - 1U) - s;
        acc = ss_add(ss_mul(acc, arg), c[idx]);
    }
    if (is_odd_x) acc = ss_mul(x_q96, acc);
    return acc;
}

static syn_s256_t syn_s256_from_i64_qk(int64_t v, uint32_t k) {
    syn_s256_t r = ss_zero();
    uint64_t uv = (uint64_t)v;
    if ((uv >> 63U) != UINT64_C(0)) {
        r.neg = 1U;
        uv = UINT64_C(0) - uv;
    }
    r.mag = su_shl(su_from_u64(uv), SYN_FRAC - k);
    return ss_norm(r);
}

bool seed_synth_run_cegar(const char *in_path, const char *out_path, const char *cert_path,
                          uint32_t *out_kernels, uint32_t *out_probes, uint32_t *out_refines,
                          seed_buf_t *log_out) {
    if (out_kernels) *out_kernels = 0U;
    if (out_probes) *out_probes = 0U;
    if (out_refines) *out_refines = 0U;
    if (!in_path || !out_path) return false;
    FILE *fp = fopen(in_path, "rb");
    if (!fp) {
        if (log_out) {
            seed_buf_puts(log_out, "E0100 cegar-synth:0 cannot read ");
            seed_buf_puts(log_out, in_path);
            seed_buf_putc(log_out, '\n');
        }
        return false;
    }
    size_t n = fread(g_syn_src, 1U, sizeof(g_syn_src) - 1U, fp);
    fclose(fp);
    g_syn_src[n] = '\0';

    uint32_t kcount = syn_parse_smath(g_syn_src, n);
    if (kcount == 0U) {
        if (log_out) seed_buf_puts(log_out, "E0105 cegar-synth:0 no kernels found\n");
        return false;
    }

    uint32_t total_probes = 0U;
    uint32_t total_refines = 0U;
    for (uint32_t ki = 0U; ki < kcount; ++ki) {
        syn_kernel_t *kr = &g_syn_kernels[ki];
        uint32_t floor_deg = 1U;
        bool ok = false;
        for (uint32_t round = 0U; round < 6U; ++round) {
            if (!synth_solve_kernel_ex(kr, floor_deg)) {
                if (log_out) {
                    seed_buf_puts(log_out, "CEGAR_SYNTH_FAIL kernel=");
                    seed_buf_puts(log_out, kr->name);
                    seed_buf_puts(log_out, " reason=no_solution\n");
                }
                return false;
            }
            seed_buf_t ob;
            seed_buf_init(&ob, g_syn_out, sizeof(g_syn_out));
            syn_emit_seed(ki + 1U, &ob);
            if (ob.overflow || !seed_parse_source(&g_syn_unit, g_syn_out, ob.len) ||
                g_syn_unit.diag_count > 0U || !seed_air_check_and_erase(&g_syn_unit) ||
                g_syn_unit.diag_count > 0U) {
                if (log_out) seed_buf_puts(log_out, "CEGAR_SYNTH_FAIL reason=emit_parse\n");
                return false;
            }
            int32_t fi = -1;
            for (uint32_t i = 0U; i < g_syn_unit.fn_count; ++i) {
                char fn_n[SEED_MAX_IDENT];
                seed_sym_read(&g_syn_unit, g_syn_unit.fns[i].name_sym, fn_n, sizeof(fn_n));
                if (seed_streq(fn_n, kr->name)) {
                    fi = (int32_t)i;
                    break;
                }
            }
            if (fi < 0) return false;
            uint32_t sh = SYN_FRAC - kr->scale_k;
            syn_s256_t span = ss_sub(kr->dom_hi, kr->dom_lo);
            bool bad_probe = false;
            for (uint32_t p = 0U; p <= 16U; ++p) {
                syn_s256_t frac = ss_div_u64(ss_mul(span, ss_from_u64((uint64_t)p)), UINT64_C(16));
                syn_s256_t x_q96 = ss_add(kr->dom_lo, frac);
                syn_u256_t xce = su_zero();
                syn_s256_t x_qk = ss_round_to_qk(x_q96, kr->scale_k, &xce);
                uint64_t x_bits = x_qk.mag.w[0];
                if (x_qk.neg) x_bits = UINT64_C(0) - x_bits;
                uint64_t got_bits = UINT64_C(0);
                if (!seed_interp_eval_fn_scalar(&g_syn_unit, (uint32_t)fi, &x_bits, 1U, &got_bits)) {
                    bad_probe = true;
                    break;
                }
                total_probes++;
                uint64_t got_abs = ((got_bits >> 63U) != UINT64_C(0))
                                       ? (UINT64_C(0) - got_bits)
                                       : got_bits;
                if (got_abs >= SYN_I64_SAFE_LIM) {
                    bad_probe = true;
                    break;
                }
                syn_s256_t x_exact = ss_zero();
                x_exact.neg = x_qk.neg;
                x_exact.mag = su_shl(x_qk.mag, sh);
                syn_s256_t ref_q96 = syn_eval_ref_q96(kr, ss_norm(x_exact));
                syn_s256_t got_q96 = syn_s256_from_i64_qk((int64_t)got_bits, kr->scale_k);
                syn_s256_t diff = ss_sub(got_q96, ref_q96);
                if (su_cmp(diff.mag, kr->tol_q96) > 0) {
                    bad_probe = true;
                    break;
                }
            }
            if (!bad_probe) {
                ok = true;
                break;
            }
            total_refines++;
            floor_deg = kr->deg + 1U;
            if (log_out) {
                seed_buf_puts(log_out, "CEGAR_SYNTH_REFINE kernel=");
                seed_buf_puts(log_out, kr->name);
                seed_buf_puts(log_out, " next_deg=");
                seed_buf_put_u64(log_out, (uint64_t)floor_deg);
                seed_buf_putc(log_out, '\n');
            }
        }
        if (!ok) return false;
        if (log_out) {
            seed_buf_puts(log_out, "CEGAR_SYNTH_KERNEL name=");
            seed_buf_puts(log_out, kr->name);
            seed_buf_puts(log_out, " deg=");
            seed_buf_put_u64(log_out, (uint64_t)kr->deg);
            seed_buf_puts(log_out, " scale=Q");
            seed_buf_put_u64(log_out, (uint64_t)kr->scale_k);
            seed_buf_puts(log_out, " probes=17 max_err_ok=1\n");
        }
    }

    seed_buf_t ob;
    seed_buf_init(&ob, g_syn_out, sizeof(g_syn_out));
    syn_emit_seed(kcount, &ob);
    if (ob.overflow || !syn_write_file(out_path, g_syn_out, ob.len)) return false;
    if (cert_path) {
        seed_buf_t cb;
        seed_buf_init(&cb, g_syn_cert, sizeof(g_syn_cert));
        syn_emit_lean_cert(kcount, &cb);
        if (cb.overflow || !syn_write_file(cert_path, g_syn_cert, cb.len)) return false;
    }
    if (out_kernels) *out_kernels = kcount;
    if (out_probes) *out_probes = total_probes;
    if (out_refines) *out_refines = total_refines;
    return true;
}

int seed_synth_cli_main(uint32_t argc, char **argv) {
    if (argc < 2U) {
        fputs("Usage: seed synth <spec.smath> -o <out.seed> [--lean-cert <cert.lean>]\n", stderr);
        return 1;
    }
    const char *in_path = argv[1];
    const char *out_path = NULL;
    const char *cert_path = NULL;
    for (uint32_t i = 2U; i + 1U < argc; ++i) {
        if (seed_streq(argv[i], "-o")) out_path = argv[i + 1U];
        else if (seed_streq(argv[i], "--lean-cert")) cert_path = argv[i + 1U];
    }
    if (!out_path) {
        fputs("ERROR: seed synth requires -o <out.seed>\n", stderr);
        return 1;
    }
    FILE *fp = fopen(in_path, "rb");
    if (!fp) {
        fprintf(stderr, "E0100 synth:0 cannot read %s\n", in_path);
        return 1;
    }
    size_t n = fread(g_syn_src, 1U, sizeof(g_syn_src) - 1U, fp);
    fclose(fp);
    g_syn_src[n] = '\0';

    uint32_t kcount = syn_parse_smath(g_syn_src, n);
    if (kcount == 0U) {
        fprintf(stderr, "E0105 synth:0 no kernels found in %s\n", in_path);
        return 2;
    }
    for (uint32_t ki = 0U; ki < kcount; ++ki) {
        syn_kernel_t *kr = &g_syn_kernels[ki];
        if (!synth_solve_kernel(kr)) {
            fprintf(stderr, "E0603 %s:0 cannot meet tol_bits=%u within i64 Q-scale\n",
                    kr->name, kr->tol_bits);
            return 2;
        }
        printf("SYNTH_KERNEL name=%s deg=%u scale=Q%u tol_bits=%u max_abs=%llu\n",
               kr->name, kr->deg, kr->scale_k, kr->tol_bits,
               (unsigned long long)kr->max_stage_abs);
    }

    seed_buf_t ob;
    seed_buf_init(&ob, g_syn_out, sizeof(g_syn_out));
    syn_emit_seed(kcount, &ob);
    if (ob.overflow || !syn_write_file(out_path, g_syn_out, ob.len)) {
        fputs("ERROR: failed writing synthesized .seed\n", stderr);
        return 1;
    }
    if (cert_path) {
        seed_buf_t cb;
        seed_buf_init(&cb, g_syn_cert, sizeof(g_syn_cert));
        syn_emit_lean_cert(kcount, &cb);
        if (cb.overflow || !syn_write_file(cert_path, g_syn_cert, cb.len)) {
            fputs("ERROR: failed writing Lean certificate\n", stderr);
            return 1;
        }
    }
    printf("SYNTH_OK kernels=%u out=%s cert=%s\n",
           kcount, out_path, cert_path ? cert_path : "none");
    return 0;
}
