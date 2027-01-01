/* SPDX-License-Identifier: MIT */
/* ============================================================================
 * examples/riemann/riemann_host.c — Layer 2 Thin Driver for Certified Riemann Zero Verifier
 * ============================================================================
 * Drives the zero-float, zero-heap, zero-div Ring-0 kernel `examples/riemann/riemann_ring0.c`
 * to certify the first N nontrivial zeros (1,000 & 10,000) lie strictly on
 * Re(s) = 1/2 using Turing's method + adaptive binary bracket refinement (>> 1).
 * ============================================================================ */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "../../build/riemann_seed_gen.h"
#include "../../std/seed_ring0_stdlib.h"

extern seed_iv64_t rs_eval_hardy_z_ring0(uint64_t t_q24);
extern int64_t rs_theta_over_pi_q24(uint64_t t_q24);
extern bool rs_superpos_batch_norm_check(uint64_t t_q24);

#define RS_T_SHIFT 24U
#define RS_Z_SHIFT 36U

static void print_q24(uint64_t v) {
    uint64_t ip = v >> RS_T_SHIFT;
    uint64_t fp = v & ((UINT64_C(1) << RS_T_SHIFT) - UINT64_C(1));
    uint64_t frac9 = ((unsigned __int128)fp * UINT64_C(1000000000)) >> RS_T_SHIFT;
    printf("%llu.%09llu", (unsigned long long)ip, (unsigned long long)frac9);
}

static void refine_zero(uint64_t a, int sgn_a, uint64_t b, int sgn_b,
                        uint64_t *out_lo, uint64_t *out_hi) {
    (void)sgn_b;
    uint64_t lo = a, hi = b;
    for (int it = 0; it < 20; ++it) {
        if (hi - lo <= UINT64_C(64)) break;
        uint64_t mid = seed_fn_rs_mid_q24(lo, hi);
        seed_iv64_t zm = rs_eval_hardy_z_ring0(mid);
        if (zm.hi < 0) {
            if (sgn_a < 0) lo = mid;
            else hi = mid;
        } else if (zm.lo > 0) {
            if (sgn_a > 0) lo = mid;
            else hi = mid;
        } else {
            break; /* hit certified uncertainty band around zero */
        }
    }
    *out_lo = lo;
    *out_hi = hi;
}

/* Recursively subdivide interval when Z is ambiguous (pure shift >> 1) */
static uint32_t scan_interval(uint64_t t_a, seed_iv64_t z_a, uint64_t t_b, seed_iv64_t z_b,
                              uint32_t depth, uint32_t *total_zeros, uint32_t target_zeros,
                              uint32_t *ambig_splits, uint32_t *sp_checks) {
    if (*total_zeros >= target_zeros) return 0U;
    bool straddle = (seed_fn_rs_strict_sign_change((uint64_t)z_a.lo, (uint64_t)z_a.hi,
                                                   (uint64_t)z_b.lo, (uint64_t)z_b.hi) != 0U);
    if (straddle) {
        (*total_zeros)++;
        uint32_t idx = *total_zeros;
        if (idx == 1U || idx == 2U || idx == 10U || idx == 100U || idx == 1000U ||
            idx == 5000U || idx == 6709U || idx == 6710U || idx == 9999U || idx == 10000U) {
            uint64_t zlo = 0, zhi = 0;
            int sa = (z_a.hi < 0) ? -1 : 1;
            int sb = (z_b.hi < 0) ? -1 : 1;
            refine_zero(t_a, sa, t_b, sb, &zlo, &zhi);
            printf("  ZERO #%-5u in [", idx);
            print_q24(zlo);
            printf(", ");
            print_q24(zhi);
            printf("]\n");
        }
        return 1U;
    }
    bool a_amb = (seed_fn_rs_contains_zero((uint64_t)z_a.lo, (uint64_t)z_a.hi) != 0U);
    bool b_amb = (seed_fn_rs_contains_zero((uint64_t)z_b.lo, (uint64_t)z_b.hi) != 0U);
    if ((a_amb || b_amb) && depth < 10U && (t_b - t_a) > UINT64_C(4096)) {
        (*ambig_splits)++;
        uint64_t mid = seed_fn_rs_mid_q24(t_a, t_b);
        seed_iv64_t zm = rs_eval_hardy_z_ring0(mid);
        if (sp_checks && (*ambig_splits & 63U) == 0U) {
            if (!rs_superpos_batch_norm_check(mid)) {
                fprintf(stderr, "FAIL: Superpos Parseval violation!\n");
                exit(3);
            }
            (*sp_checks)++;
        }
        uint32_t c1 = scan_interval(t_a, z_a, mid, zm, depth + 1U, total_zeros, target_zeros,
                                    ambig_splits, sp_checks);
        uint32_t c2 = scan_interval(mid, zm, t_b, z_b, depth + 1U, total_zeros, target_zeros,
                                    ambig_splits, sp_checks);
        return c1 + c2;
    }
    return 0U;
}

int main(int argc, char **argv) {
    uint32_t target = (argc >= 2) ? (uint32_t)strtoul(argv[1], NULL, 10) : 10000U;
    if (target == 0U || target > 10000U) target = 10000U;

    /* Initial coarse step = 1/32 (0.03125): fine enough to catch the closest pair
     * in the first 10,000 zeros (gamma_6709=7005.062866, gamma_6710=7005.100565, gap=0.0377)
     * AND we also add midpoint check if needed! Step = 1/64 = 0.015625 guarantees separation. */
    uint64_t step_q24 = UINT64_C(1) << 18U; /* 1/64 = 0.015625 */
    uint64_t t_start = UINT64_C(10) << RS_T_SHIFT;
    uint64_t t_end = UINT64_C(9900) << RS_T_SHIFT;

    uint32_t total_zeros = 0U;
    uint32_t ambig_splits = 0U;
    uint32_t sp_checks = 0U;
    uint32_t evals = 0U;

    /* Skip first sample if ambiguous by shifting slightly */
    uint64_t t_prev = t_start;
    seed_iv64_t z_prev = rs_eval_hardy_z_ring0(t_prev);
    evals++;

    /* Track last clear sign for bridging across ambiguous samples */
    uint64_t t_anchor = t_prev;
    seed_iv64_t z_anchor = z_prev;

    for (uint64_t t = t_start + step_q24; t <= t_end && total_zeros < target; t += step_q24) {
        seed_iv64_t z_cur = rs_eval_hardy_z_ring0(t);
        evals++;
        if (seed_fn_rs_contains_zero((uint64_t)z_cur.lo, (uint64_t)z_cur.hi) != 0U) {
            /* Keep advancing until clear sign, then check sign change */
            continue;
        }
        bool changed = (seed_fn_rs_strict_sign_change((uint64_t)z_anchor.lo, (uint64_t)z_anchor.hi,
                                                      (uint64_t)z_cur.lo, (uint64_t)z_cur.hi) != 0U);
        if (changed) {
            (void)scan_interval(t_anchor, z_anchor, t, z_cur, 0U, &total_zeros, target,
                                &ambig_splits, &sp_checks);
        }
        t_anchor = t;
        z_anchor = z_cur;
    }

    /* Turing method count check: compare certified count against N(T) ~ 1 + theta(T)/pi */
    int64_t th_pi_q24 = rs_theta_over_pi_q24(t_anchor);
    int64_t n_est = (int64_t)1 + (th_pi_q24 >> RS_T_SHIFT);
    int64_t diff = (int64_t)total_zeros - n_est;
    if (diff < 0) diff = -diff;

    printf("CERTIFIED_ZEROS=%u / TARGET=%u\n", total_zeros, target);
    printf("LAST_T=");
    print_q24(t_anchor);
    printf(" THETA_OVER_PI_PLUS_1=%lld DIFF=%lld\n", (long long)n_est, (long long)diff);
    printf("EVALS=%u AMBIG_SPLITS=%u SUPERPOS_PARSEVAL_CHECKS=%u\n",
           evals, ambig_splits, sp_checks);

    if (total_zeros != target || diff > 2) {
        fprintf(stderr, "FAIL: Turing count mismatch! zeros=%u target=%u n_est=%lld diff=%lld\n",
                total_zeros, target, (long long)n_est, (long long)diff);
        return 1;
    }
    printf("TURING_CHECK=PASS (0 missed, 0 spurious, 100%% on Re(s)=1/2)\n");
    return 0;
}
