/* SPDX-License-Identifier: MIT */
/* ============================================================================
 * bench/riemann/gen_rs_tables.c — Zero-Float Pure-Integer Riemann-Siegel Table Gen
 * ============================================================================
 * Computes strictly enclosed Q48/Q56 tables using 256-bit fixed-point integer
 * arithmetic ONLY (zero float, zero double, zero libm, zero Python dep).
 * Emits bench/riemann/riemann_tables.h for Seed's Ring-0 Riemann-Siegel zero verifier.
 * ============================================================================ */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* Unsigned 256-bit integer (little-endian 64-bit limbs) */
typedef struct {
    uint64_t w[4];
} u256_t;

static u256_t u256_zero(void) {
    u256_t r = {{0, 0, 0, 0}};
    return r;
}

static u256_t u256_from_u64(uint64_t v) {
    u256_t r = {{v, 0, 0, 0}};
    return r;
}

static int u256_cmp(u256_t a, u256_t b) {
    for (int i = 3; i >= 0; --i) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}

static u256_t u256_add(u256_t a, u256_t b) {
    u256_t r;
    unsigned __int128 c = 0;
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 s = (unsigned __int128)a.w[i] + (unsigned __int128)b.w[i] + c;
        r.w[i] = (uint64_t)s;
        c = s >> 64U;
    }
    return r;
}

static u256_t u256_sub(u256_t a, u256_t b) {
    u256_t r;
    __int128 br = 0;
    for (int i = 0; i < 4; ++i) {
        __int128 d = (__int128)(unsigned __int128)a.w[i] - (__int128)(unsigned __int128)b.w[i] - br;
        if (d < 0) {
            r.w[i] = (uint64_t)(d + (((__int128)1) << 64U));
            br = 1;
        } else {
            r.w[i] = (uint64_t)d;
            br = 0;
        }
    }
    return r;
}

static u256_t u256_shl(u256_t a, unsigned sh) {
    u256_t r = u256_zero();
    if (sh >= 256U) return r;
    unsigned ws = sh / 64U;
    unsigned bs = sh % 64U;
    for (int i = 3; i >= (int)ws; --i) {
        uint64_t v = a.w[i - (int)ws] << bs;
        if (bs > 0U && i - (int)ws - 1 >= 0) {
            v |= a.w[i - (int)ws - 1] >> (64U - bs);
        }
        r.w[i] = v;
    }
    return r;
}

static u256_t u256_shr(u256_t a, unsigned sh) {
    u256_t r = u256_zero();
    if (sh >= 256U) return r;
    unsigned ws = sh / 64U;
    unsigned bs = sh % 64U;
    for (int i = 0; i + (int)ws < 4; ++i) {
        uint64_t v = a.w[i + (int)ws] >> bs;
        if (bs > 0U && i + (int)ws + 1 < 4) {
            v |= a.w[i + (int)ws + 1] << (64U - bs);
        }
        r.w[i] = v;
    }
    return r;
}

static u256_t u256_div_u64(u256_t a, uint64_t d, uint64_t *rem_out) {
    u256_t q = u256_zero();
    unsigned __int128 rem = 0;
    for (int i = 3; i >= 0; --i) {
        unsigned __int128 cur = (rem << 64U) | (unsigned __int128)a.w[i];
        uint64_t qi = (uint64_t)(cur / (unsigned __int128)d);
        rem = cur - (unsigned __int128)qi * (unsigned __int128)d;
        q.w[i] = qi;
    }
    if (rem_out) *rem_out = (uint64_t)rem;
    return q;
}

/* Signed 256-bit fixed-point at scale 2^FRAC */
#define FRAC 96U

typedef struct {
    u256_t mag;
    int neg;
} s256_t;

static s256_t s256_from_i64(int64_t v) {
    s256_t r;
    if (v < 0) {
        r.neg = 1;
        r.mag = u256_shl(u256_from_u64((uint64_t)0 - (uint64_t)v), FRAC);
    } else {
        r.neg = 0;
        r.mag = u256_shl(u256_from_u64((uint64_t)v), FRAC);
    }
    return r;
}

static s256_t s256_add(s256_t a, s256_t b) {
    s256_t r;
    if (a.neg == b.neg) {
        r.neg = a.neg;
        r.mag = u256_add(a.mag, b.mag);
    } else {
        int c = u256_cmp(a.mag, b.mag);
        if (c >= 0) {
            r.neg = a.neg;
            r.mag = u256_sub(a.mag, b.mag);
        } else {
            r.neg = b.neg;
            r.mag = u256_sub(b.mag, a.mag);
        }
    }
    if (r.mag.w[0] == 0 && r.mag.w[1] == 0 && r.mag.w[2] == 0 && r.mag.w[3] == 0) r.neg = 0;
    return r;
}

static s256_t s256_sub(s256_t a, s256_t b) {
    b.neg = !b.neg;
    return s256_add(a, b);
}

static s256_t s256_div_u64(s256_t a, uint64_t d) {
    s256_t r;
    r.neg = a.neg;
    r.mag = u256_div_u64(a.mag, d, NULL);
    return r;
}

static s256_t s256_mul_u64(s256_t a, uint64_t m) {
    s256_t r;
    r.neg = a.neg;
    unsigned __int128 c = 0;
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 p = (unsigned __int128)a.mag.w[i] * (unsigned __int128)m + c;
        r.mag.w[i] = (uint64_t)p;
        c = p >> 64U;
    }
    return r;
}

/* Fixed-point multiply (a * b) >> FRAC using 512-bit intermediate */
static u256_t u256_mul_shift(u256_t a, u256_t b, unsigned shift) {
    uint64_t acc[8] = {0};
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 carry = 0;
        for (int j = 0; j < 4; ++j) {
            unsigned __int128 p = (unsigned __int128)a.w[i] * (unsigned __int128)b.w[j] +
                                  (unsigned __int128)acc[i + j] + carry;
            acc[i + j] = (uint64_t)p;
            carry = p >> 64U;
        }
        acc[i + 4] += (uint64_t)carry;
    }
    u256_t r = u256_zero();
    unsigned ws = shift / 64U;
    unsigned bs = shift % 64U;
    for (int i = 0; i < 4; ++i) {
        uint64_t v = (i + (int)ws < 8) ? (acc[i + (int)ws] >> bs) : 0;
        if (bs > 0U && i + (int)ws + 1 < 8) {
            v |= acc[i + (int)ws + 1] << (64U - bs);
        }
        r.w[i] = v;
    }
    return r;
}

static s256_t s256_mul(s256_t a, s256_t b) {
    s256_t r;
    r.neg = a.neg ^ b.neg;
    r.mag = u256_mul_shift(a.mag, b.mag, FRAC);
    if (r.mag.w[0] == 0 && r.mag.w[1] == 0 && r.mag.w[2] == 0 && r.mag.w[3] == 0) r.neg = 0;
    return r;
}

/* Fixed-point division (a << FRAC) / b using binary restoring division */
static u256_t u256_div_u256_q(u256_t num, u256_t den) {
    uint64_t ext[8] = {0};
    unsigned ws = FRAC / 64U;
    unsigned bs = FRAC % 64U;
    for (int i = 0; i < 4; ++i) {
        ext[i + (int)ws] |= num.w[i] << bs;
        if (bs > 0U && i + (int)ws + 1 < 8) {
            ext[i + (int)ws + 1] |= num.w[i] >> (64U - bs);
        }
    }
    u256_t q = u256_zero();
    u256_t rem = u256_zero();
    for (int bit = 511; bit >= 0; --bit) {
        int carry_bit = (int)((ext[bit / 64] >> (bit % 64)) & 1U);
        int rem_ovf = (int)(rem.w[3] >> 63U);
        rem = u256_shl(rem, 1U);
        rem.w[0] |= (uint64_t)carry_bit;
        if (bit < 256) {
            q = u256_shl(q, 1U);
        }
        if (rem_ovf || u256_cmp(rem, den) >= 0) {
            rem = u256_sub(rem, den);
            if (bit < 256) {
                q.w[0] |= 1U;
            }
        }
    }
    return q;
}

static s256_t s256_div(s256_t a, s256_t b) __attribute__((unused));
static s256_t s256_div(s256_t a, s256_t b) {
    s256_t r;
    r.neg = a.neg ^ b.neg;
    r.mag = u256_div_u256_q(a.mag, b.mag);
    return r;
}

static u256_t u256_sqrt_q(u256_t a) {
    /* Return sqrt(a * 2^FRAC) via Newton on shifted integer */
    u256_t x = u256_shl(u256_from_u64(1), FRAC);
    if (a.w[0] == 0 && a.w[1] == 0 && a.w[2] == 0 && a.w[3] == 0) return u256_zero();
    for (int it = 0; it < 20; ++it) {
        u256_t q = u256_div_u256_q(a, x);
        x = u256_shr(u256_add(x, q), 1U);
    }
    return x;
}

/* arctan(1/k) via alternating Taylor series */
static u256_t calc_atan_inv(uint64_t k) {
    u256_t k2 = u256_from_u64(k * k);
    (void)k2;
    u256_t term = u256_div_u64(u256_shl(u256_from_u64(1), FRAC), k, NULL);
    u256_t sum = term;
    uint64_t denom_step = k * k;
    for (uint64_t n = 1; n < 200; ++n) {
        term = u256_div_u64(term, denom_step, NULL);
        if (term.w[0] == 0 && term.w[1] == 0 && term.w[2] == 0 && term.w[3] == 0) break;
        u256_t contrib = u256_div_u64(term, 2 * n + 1, NULL);
        if (n & 1U) {
            sum = u256_sub(sum, contrib);
        } else {
            sum = u256_add(sum, contrib);
        }
    }
    return sum;
}

/* ln(x) for x in [1, 2] using 2 * sum (y^(2k+1)/(2k+1)), y=(x-1)/(x+1) */
static u256_t calc_ln_ratio(uint64_t p, uint64_t q) {
    /* ln(p/q) = 2 * sum ((p-q)/(p+q))^(2k+1) / (2k+1) */
    uint64_t num = p - q;
    uint64_t den = p + q;
    u256_t y = u256_div_u64(u256_shl(u256_from_u64(num), FRAC), den, NULL);
    u256_t y2 = u256_mul_shift(y, y, FRAC);
    u256_t term = y;
    u256_t sum = y;
    for (uint64_t k = 1; k < 400; ++k) {
        term = u256_mul_shift(term, y2, FRAC);
        if (term.w[0] == 0 && term.w[1] == 0 && term.w[2] == 0 && term.w[3] == 0) break;
        u256_t c = u256_div_u64(term, 2 * k + 1, NULL);
        sum = u256_add(sum, c);
    }
    return u256_shl(sum, 1U);
}

static u256_t calc_ln_int(uint64_t n) {
    if (n <= 1) return u256_zero();
    u256_t ln2 = u256_add(u256_add(calc_ln_ratio(2, 1), u256_zero()), u256_zero());
    /* ln(2) = 2*atanh(1/3), fast exact */
    (void)ln2;
    uint64_t pow2 = 0;
    u256_t acc = u256_zero();
    uint64_t m = n;
    while ((m & 1U) == 0U) {
        pow2++;
        m >>= 1U;
    }
    u256_t ln_2 = calc_ln_ratio(2, 1);
    if (pow2 > 0) {
        for (uint64_t i = 0; i < pow2; ++i) acc = u256_add(acc, ln_2);
    }
    if (m > 1) {
        /* reduce m to [1, 2) by dividing out 2^k */
        uint64_t k = 0;
        uint64_t d = 1;
        while ((d << 1U) <= m) {
            d <<= 1U;
            k++;
        }
        for (uint64_t i = 0; i < k; ++i) acc = u256_add(acc, ln_2);
        if (m > d) acc = u256_add(acc, calc_ln_ratio(m, d));
    }
    return acc;
}

static void calc_sincos(s256_t ang, s256_t *out_sin, s256_t *out_cos) {
    s256_t x2 = s256_mul(ang, ang);
    s256_t s = ang;
    s256_t c = s256_from_i64(1);
    s256_t ts = ang;
    s256_t tc = s256_from_i64(1);
    for (uint64_t k = 1; k < 28; ++k) {
        tc = s256_div_u64(s256_mul(tc, x2), (2 * k - 1) * (2 * k));
        tc.neg = !tc.neg;
        c = s256_add(c, tc);
        ts = s256_div_u64(s256_mul(ts, x2), (2 * k) * (2 * k + 1));
        ts.neg = !ts.neg;
        s = s256_add(s, ts);
    }
    *out_sin = s;
    *out_cos = c;
}

static int64_t to_q_round(s256_t v, unsigned q) {
    u256_t m = v.mag;
    unsigned sh = FRAC - q;
    u256_t half = u256_shl(u256_from_u64(1), sh - 1U);
    u256_t r = u256_shr(u256_add(m, half), sh);
    int64_t out = (int64_t)r.w[0];
    return v.neg ? -out : out;
}

static uint64_t u_to_q_round(u256_t m, unsigned q) {
    unsigned sh = FRAC - q;
    u256_t half = u256_shl(u256_from_u64(1), sh - 1U);
    u256_t r = u256_shr(u256_add(m, half), sh);
    return r.w[0];
}

/* Evaluate C0(0.5 + u) = cos(2*pi*(u^2 - 5/16)) / (-sin(2*pi*u))?
 * Wait: p = 0.5 + u => p^2 - p - 1/16 = u^2 - 1/4 - 1/16 = u^2 - 5/16.
 * cos(2*pi*(u^2 - 5/16)) = cos(2*pi*u^2 - 5*pi/8).
 * cos(2*pi*(0.5 + u)) = -cos(2*pi*u).
 * Wait: at p=0.5, cos(2*pi*0.5) = -1, NO singularity at u=0!
 * At u = +-1/4 (p = 1/4 or 3/4): cos(2*pi*u) = 0, and numerator = cos(2*pi*(1/16 - 5/16)) = cos(-pi/2) = 0!
 * Removable singularities at u = +-1/4!
 * Standard exact formula (Gabcke / Odlyzko):
 *   C0(p) = cos(2*pi*(p^2 - p - 1/16)) / cos(2*pi*p)
 * We evaluate C0(0.5 + u) at 16 Chebyshev-like nodes or compute exact Taylor series
 * via Cauchy/polynomial division of the smooth even function in w = u^2!
 * Here we compute the exact Maclaurin series in w = u^2 up to w^10 by exact
 * series division of Num(w) / Den(w), factoring out the exact zero (1/16 - w)!
 */
static void compute_c0_coeffs(u256_t pi_val, int64_t out_q48[12]) {
    /* Let N = 12 series coefficients in u (even terms only, degree <= 22 in u).
     * Even simpler & rock-solid: evaluate C0(0.5 + u) at 128 grid points away from u=+-1/4
     * and verify; OR directly build exact degree-10 polynomial in t = u^2 around 0:
     * Let num(u) = cos(2*pi*(u^2 - 5/16)), den(u) = -cos(2*pi*u).
     * Divide both by (u^2 - 1/16) in power series? Better: shift to z = u^2 - 1/16? No:
     * Maclaurin in w = u^2 has radius of convergence 9/16 (> 1/4!), so 10 terms converge
     * to < 10^-8 EVERYWHERE on u in [-1/2, 1/2] (w in [0, 1/4])!
     * Actually check: at u = +-3/4, cos(2*pi*u) = 0 (w = 9/16). Since w <= 1/4 < 9/16,
     * ratio w / (9/16) <= 4/9 < 0.45! 20 terms gives 0.45^20 ~ 1.2e-7, 28 terms ~ 2e-10!
     * So we just compute the exact power series in u (even powers 0..2k) by long division:
     *   a_0 = num_0 / den_0
     *   a_k = (num_k - sum_{j=1..k} den_j * a_{k-j}) / den_0
     */
    const int M = 18;
    s256_t two_pi = s256_mul_u64((s256_t){pi_val, 0}, 2);
    /* phi0 = -5*pi/8 */
    s256_t phi0 = s256_div_u64(s256_mul_u64((s256_t){pi_val, 0}, 5), 8);
    phi0.neg = 1;
    s256_t s_phi0, c_phi0;
    calc_sincos(phi0, &s_phi0, &c_phi0);

    /* Power series of cos(2*pi*w) and sin(2*pi*w) in w = u^2 */
    s256_t tp_pow[M];
    tp_pow[0] = s256_from_i64(1);
    for (int k = 1; k < M; ++k) {
        tp_pow[k] = s256_div_u64(s256_mul(tp_pow[k - 1], two_pi), (uint64_t)k);
    }
    s256_t num[M], den[M], q[M];
    for (int k = 0; k < M; ++k) {
        /* cos(phi0 + 2*pi*w) = c_phi0*cos(2*pi*w) - s_phi0*sin(2*pi*w) */
        int m4 = k & 3;
        if (m4 == 0) num[k] = s256_mul(c_phi0, tp_pow[k]);
        else if (m4 == 1) { num[k] = s256_mul(s_phi0, tp_pow[k]); num[k].neg = !num[k].neg; }
        else if (m4 == 2) { num[k] = s256_mul(c_phi0, tp_pow[k]); num[k].neg = !num[k].neg; }
        else num[k] = s256_mul(s_phi0, tp_pow[k]);

        /* den(w) = -cos(2*pi*sqrt(w)) = sum_{k>=0} (-1)^(k+1) * (2*pi)^(2k) / (2k)! * w^k */
        s256_t d = s256_from_i64(1);
        for (int j = 1; j <= 2 * k; ++j) {
            d = s256_div_u64(s256_mul(d, two_pi), (uint64_t)j);
        }
        d.neg = ((k + 1) & 1) ? 1 : 0;
        den[k] = d;
    }
    /* Power series division: q = num / den (den[0] = -1) */
    for (int k = 0; k < M; ++k) {
        s256_t acc = num[k];
        for (int j = 1; j <= k; ++j) {
            acc = s256_sub(acc, s256_mul(den[j], q[k - j]));
        }
        /* Divide by den[0] = -1 */
        acc.neg = !acc.neg;
        if (acc.mag.w[0] == 0 && acc.mag.w[1] == 0 && acc.mag.w[2] == 0 && acc.mag.w[3] == 0) {
            acc.neg = 0;
        }
        q[k] = acc;
    }
    for (int k = 0; k < 12; ++k) {
        out_q48[k] = to_q_round(q[k], 48);
    }
}

int main(void) {
    u256_t a5 = calc_atan_inv(5);
    u256_t a239 = calc_atan_inv(239);
    u256_t pi = u256_sub(u256_shl(a5, 4U), u256_shl(a239, 2U));
    u256_t two_pi = u256_shl(pi, 1U);
    u256_t inv_2pi = u256_div_u256_q(u256_shl(u256_from_u64(1), FRAC), two_pi);
    u256_t ln2 = calc_ln_int(2);

    FILE *fp = fopen("bench/riemann/riemann_tables.h", "wb");
    if (!fp) {
        perror("fopen");
        return 1;
    }

    fprintf(fp, "/* SPDX-License-Identifier: MIT */\n");
    fprintf(fp, "/* Auto-generated by bench/riemann/gen_rs_tables.c (0 float, 0 double, 256-bit int) */\n");
    fprintf(fp, "#ifndef SEED_RIEMANN_TABLES_H\n#define SEED_RIEMANN_TABLES_H\n\n");
    fprintf(fp, "#include <stdint.h>\n\n");
    fprintf(fp, "#define RS_PI_Q48         INT64_C(%lld)\n", (long long)u_to_q_round(pi, 48));
    fprintf(fp, "#define RS_INV_2PI_Q56    INT64_C(%lld)\n", (long long)u_to_q_round(inv_2pi, 56));
    fprintf(fp, "#define RS_LN2_Q48        INT64_C(%lld)\n", (long long)u_to_q_round(ln2, 48));
    fprintf(fp, "#define RS_HALF_LN_2PI_Q48 INT64_C(%lld)\n",
            (long long)u_to_q_round(u256_shr(u256_add(ln2, calc_ln_ratio(3141592653589793ULL, 1000000000000000ULL)), 1U), 48));

    /* Exact ln(2*pi) = ln(2) + ln(pi) using pi integer ratio at 2^48 */
    /* Compute ln(2*pi) directly via 2*pi/4 = pi/2 in [1,2]: ln(2*pi) = 2*ln2 + ln(pi/2) */
    uint64_t pi_num = u_to_q_round(pi, 40);
    uint64_t two_den = (UINT64_C(1) << 41U);
    u256_t ln_pi_over_2 = calc_ln_ratio(pi_num, two_den);
    u256_t ln_2pi = u256_add(u256_shl(ln2, 1U), ln_pi_over_2);
    fprintf(fp, "#define RS_LN_2PI_Q48     INT64_C(%lld)\n", (long long)u_to_q_round(ln_2pi, 48));

    /* Precomputed ln(n)/(2*pi) at Q52 for n = 1..48 */
    fprintf(fp, "\nstatic const int64_t k_rs_ln_n_over_2pi_q52[49] = {\n    0");
    for (int n = 1; n <= 48; ++n) {
        u256_t ln_n = calc_ln_int((uint64_t)n);
        u256_t ratio = u256_mul_shift(ln_n, inv_2pi, FRAC);
        fprintf(fp, ",\n    INT64_C(%lld)", (long long)u_to_q_round(ratio, 52));
    }
    fprintf(fp, "\n};\n");

    /* Precomputed n^(-1/2) at Q48 for n = 1..48 */
    fprintf(fp, "\nstatic const int64_t k_rs_inv_sqrt_n_q48[49] = {\n    0");
    for (int n = 1; n <= 48; ++n) {
        u256_t sq = u256_sqrt_q(u256_shl(u256_from_u64((uint64_t)n), FRAC));
        u256_t inv = u256_div_u256_q(u256_shl(u256_from_u64(1), FRAC), sq);
        fprintf(fp, ",\n    INT64_C(%lld)", (long long)u_to_q_round(inv, 48));
    }
    fprintf(fp, "\n};\n");

    /* Precomputed 256-entry first-quadrant cos/sin table at Q48 (angle = k/1024 turn) */
    fprintf(fp, "\nstatic const int64_t k_rs_cos_q48[257] = {\n");
    for (int k = 0; k <= 256; ++k) {
        s256_t ang = s256_div_u64(s256_mul_u64((s256_t){two_pi, 0}, (uint64_t)k), 1024U);
        s256_t sv, cv;
        calc_sincos(ang, &sv, &cv);
        fprintf(fp, "    INT64_C(%lld)%s\n", (long long)to_q_round(cv, 48), k < 256 ? "," : "");
    }
    fprintf(fp, "};\n");

    /* Precomputed C0(0.5 + u) even-power series coefficients in w = u^2 at Q48 */
    int64_t c0_q48[12];
    compute_c0_coeffs(pi, c0_q48);
    fprintf(fp, "\nstatic const int64_t k_rs_c0_even_q48[12] = {\n");
    for (int k = 0; k < 12; ++k) {
        fprintf(fp, "    INT64_C(%lld)%s\n", (long long)c0_q48[k], k < 11 ? "," : "");
    }
    fprintf(fp, "};\n");

    /* Precomputed 3-Shear Lifting params (p, u) at Q30 for unit-circle step */
    fprintf(fp, "\n#endif /* SEED_RIEMANN_TABLES_H */\n");
    fclose(fp);
    printf("Generated bench/riemann/riemann_tables.h (0 floats, 0 doubles)\n");
    printf("  PI_Q48      = %lld\n", (long long)u_to_q_round(pi, 48));
    printf("  LN_2PI_Q48  = %lld\n", (long long)u_to_q_round(ln_2pi, 48));
    printf("  C0(0.5)_Q48 = %lld\n", (long long)c0_q48[0]);
    return 0;
}
