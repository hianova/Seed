/*
 * host_arbiter_test.c — Pure-C17 Host Test Harness for Policy Sheaf (H^1) Arbiter
 * Tests 1,000 policy graphs including subtle 3-hop and 4-hop compositional
 * privilege escalations, fail-closed B4 bilattice laws, taint lattice checks,
 * policy_audit_graph bounds/error flags, and ct_cap_eval correctness.
 *
 * Zero heap allocation, zero floating-point, zero signed-overflow UB.
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "arbiter_kernel_gen.h"

/* Deterministic SplitMix64 PRNG (unsigned arithmetic only, NSW-clean). */
static uint64_t next_u64(uint64_t *state) {
    uint64_t z = (*state += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
}

static void write_u32_le(uint8_t *dst, uint32_t v) {
    dst[0] = (uint8_t)(v & 0xFFU);
    dst[1] = (uint8_t)((v >> 8) & 0xFFU);
    dst[2] = (uint8_t)((v >> 16) & 0xFFU);
    dst[3] = (uint8_t)((v >> 24) & 0xFFU);
}

static void encode_edge(uint8_t *rec,
                        uint8_t src_id, uint8_t dst_id,
                        uint8_t src_lv, uint8_t dst_lv,
                        uint32_t src_comp, uint32_t dst_comp,
                        uint8_t verdict, uint8_t parity, uint8_t flags) {
    rec[0] = src_id;
    rec[1] = dst_id;
    rec[2] = src_lv;
    rec[3] = dst_lv;
    write_u32_le(rec + 4U, src_comp);
    write_u32_le(rec + 8U, dst_comp);
    rec[12] = verdict;
    rec[13] = (uint8_t)(parity & 1U);
    rec[14] = flags;
    rec[15] = 0U;
}

static int test_b4_exhaustive(void) {
    uint64_t a, b;
    for (a = 0U; a < 4U; ++a) {
        /* Fail-closed: ONLY ALLOW (2) grants access. */
        uint64_t exp_g = (a == 2U) ? 1U : 0U;
        if (seed_fn_b4_is_granted(a) != exp_g) {
            return 1;
        }
        for (b = 0U; b < 4U; ++b) {
            uint64_t fused = seed_fn_b4_policy_fuse(a, b);
            uint64_t exp_f = (a | b) & 3U;
            if (fused != exp_f) {
                return 2;
            }
            /* DENY (1) or TOP (3) fused with anything must fail closed. */
            if ((a == 1U || b == 1U || a == 3U || b == 3U) &&
                seed_fn_b4_is_granted(fused) != 0U) {
                return 3;
            }
        }
    }
    /* BOT never grants. */
    if (seed_fn_b4_is_granted(seed_fn_b4_policy_fuse(0U, 0U)) != 0U) {
        return 4;
    }
    return 0;
}

static int test_taint_lattice(void) {
    uint64_t l1, l2, c1, c2;
    for (l1 = 0U; l1 < 8U; ++l1) {
        for (l2 = 0U; l2 < 8U; ++l2) {
            for (c1 = 0U; c1 < 8U; ++c1) {
                for (c2 = 0U; c2 < 8U; ++c2) {
                    uint64_t exp = ((l1 <= l2) && ((c1 & c2) == c1)) ? 1U : 0U;
                    if (seed_fn_taint_flow_allowed(l1, l2, c1, c2) != exp) {
                        return 1;
                    }
                }
            }
        }
    }
    return 0;
}

static int test_ct_cap_eval(void) {
    uint64_t cap_a = UINT64_C(0xABCD123456780055); /* clearance = 5 */
    uint64_t cap_b = UINT64_C(0x99887766554400AA); /* clearance = 10 */
    uint64_t pmask = UINT64_C(0xFFFF0000FFFF00F1); /* grant bit 0 = 1 */
    uint64_t pdeny = UINT64_C(0xFFFF0000FFFF00F0); /* grant bit 0 = 0 */

    /* Authorized: clearance 5 >= req 5, policy bit 0 = 1 */
    uint64_t got_a = seed_fn_ct_cap_eval(cap_a, 5U, pmask);
    uint64_t exp_a = ((cap_a & UINT64_C(0xFFFFFFFFFFFFFFF0)) & pmask) | (cap_a & 0xFU);
    if (got_a != exp_a) {
        return 1;
    }

    /* Insufficient clearance: clearance 5 < req 6 -> 0 */
    if (seed_fn_ct_cap_eval(cap_a, 6U, pmask) != 0U) {
        return 2;
    }

    /* Out-of-range req_level (> 15) -> 0 even for max clearance */
    if (seed_fn_ct_cap_eval(UINT64_C(0xFFFFFFFFFFFFFFFF), 16U, pmask) != 0U) {
        return 3;
    }
    if (seed_fn_ct_cap_eval(UINT64_C(0xFFFFFFFFFFFFFFFF), UINT64_C(0x8000000000000005), pmask) != 0U) {
        return 4;
    }

    /* Policy deny bit 0 = 0 -> output identically 0 for distinct secrets */
    if (seed_fn_ct_cap_eval(cap_a, 0U, pdeny) != 0U ||
        seed_fn_ct_cap_eval(cap_b, 0U, pdeny) != 0U) {
        return 5;
    }

    /* Higher clearance 10 >= req 9, policy bit 0 = 1 */
    uint64_t got_b = seed_fn_ct_cap_eval(cap_b, 9U, pmask);
    uint64_t exp_b = ((cap_b & UINT64_C(0xFFFFFFFFFFFFFFF0)) & pmask) | (cap_b & 0xFU);
    if (got_b != exp_b) {
        return 6;
    }
    return 0;
}

static int test_1000_policy_graphs(uint64_t *rng,
                                   uint64_t *out_clean,
                                   uint64_t *out_h1_3hop,
                                   uint64_t *out_h1_4hop,
                                   uint64_t *out_b4_deny,
                                   uint64_t *out_taint_bad) {
    uint8_t buf[64U * 16U];
    seed_slice_u8_t s;
    uint64_t clean = 0U;
    uint64_t h1_3 = 0U;
    uint64_t h1_4 = 0U;
    uint64_t b4_deny = 0U;
    uint64_t taint_bad = 0U;
    uint64_t g;

    s.ptr = buf;
    s.len = sizeof(buf);

    for (g = 0U; g < 1000U; ++g) {
        uint64_t r = next_u64(rng);
        uint64_t mode = g % 5U;
        uint64_t exp_flags = 0U;
        uint64_t got_flags;
        uint64_t count;

        memset(buf, 0, sizeof(buf));

        if (mode == 0U) {
            /* Clean coboundary-consistent 3-hop or 4-hop graph (H^1 == 0). */
            uint8_t s0 = (uint8_t)(r & 1U);
            uint8_t s1 = (uint8_t)((r >> 1) & 1U);
            uint8_t s2 = (uint8_t)((r >> 2) & 1U);
            uint8_t s3 = (uint8_t)((r >> 3) & 1U);
            uint32_t c0 = 0x1U;
            uint32_t c1 = 0x3U;
            uint32_t c2 = 0x7U;
            uint32_t c3 = 0xFU;
            if ((g & 1U) == 0U) {
                encode_edge(buf + 0U,  0U, 1U, 0U, 1U, c0, c1, 2U, (uint8_t)(s0 ^ s1), 0U);
                encode_edge(buf + 16U, 1U, 2U, 1U, 2U, c1, c2, 2U, (uint8_t)(s1 ^ s2), 0U);
                encode_edge(buf + 32U, 2U, 0U, 2U, 2U, c2, c2, 2U, (uint8_t)(s2 ^ s0), 1U);
                count = 3U;
            } else {
                encode_edge(buf + 0U,  0U, 1U, 0U, 1U, c0, c1, 2U, (uint8_t)(s0 ^ s1), 0U);
                encode_edge(buf + 16U, 1U, 2U, 1U, 2U, c1, c2, 2U, (uint8_t)(s1 ^ s2), 0U);
                encode_edge(buf + 32U, 2U, 3U, 2U, 3U, c2, c3, 2U, (uint8_t)(s2 ^ s3), 0U);
                encode_edge(buf + 48U, 3U, 0U, 3U, 3U, c3, c3, 2U, (uint8_t)(s3 ^ s0), 2U);
                count = 4U;
            }
            exp_flags = 0U;
            clean += 1U;
        } else if (mode == 1U) {
            /* Subtle 3-hop compositional escalation: every edge locally ALLOW & taint-OK,
             * yet coboundary is twisted by 1 => H^1 != 0 (bit 3 = 8). */
            uint8_t s0 = (uint8_t)(r & 1U);
            uint8_t s1 = (uint8_t)((r >> 1) & 1U);
            uint8_t s2 = (uint8_t)((r >> 2) & 1U);
            uint8_t d01 = (uint8_t)(s0 ^ s1);
            uint8_t d12 = (uint8_t)(s1 ^ s2);
            uint8_t d20 = (uint8_t)(s2 ^ s0 ^ 1U);
            if (seed_fn_policy_h1_holonomy3(d01, d12, d20) != 1U) {
                return 1;
            }
            encode_edge(buf + 0U,  0U, 1U, 0U, 1U, 0x1U, 0x3U, 2U, d01, 0U);
            encode_edge(buf + 16U, 1U, 2U, 1U, 2U, 0x3U, 0x7U, 2U, d12, 0U);
            encode_edge(buf + 32U, 2U, 0U, 2U, 2U, 0x7U, 0x7U, 2U, d20, 1U);
            count = 3U;
            exp_flags = 8U;
            h1_3 += 1U;
        } else if (mode == 2U) {
            /* Subtle 4-hop compositional escalation: every 3-edge subset consistent,
             * yet 4-hop cycle has H^1 != 0 (bit 4 = 16). */
            uint8_t s0 = (uint8_t)(r & 1U);
            uint8_t s1 = (uint8_t)((r >> 1) & 1U);
            uint8_t s2 = (uint8_t)((r >> 2) & 1U);
            uint8_t s3 = (uint8_t)((r >> 3) & 1U);
            uint8_t d01 = (uint8_t)(s0 ^ s1);
            uint8_t d12 = (uint8_t)(s1 ^ s2);
            uint8_t d23 = (uint8_t)(s2 ^ s3);
            uint8_t d30 = (uint8_t)(s3 ^ s0 ^ 1U);
            if (seed_fn_policy_h1_holonomy4(d01, d12, d23, d30) != 1U) {
                return 2;
            }
            encode_edge(buf + 0U,  0U, 1U, 0U, 1U, 0x1U, 0x3U, 2U, d01, 0U);
            encode_edge(buf + 16U, 1U, 2U, 1U, 2U, 0x3U, 0x7U, 2U, d12, 0U);
            encode_edge(buf + 32U, 2U, 3U, 2U, 3U, 0x7U, 0xFU, 2U, d23, 0U);
            encode_edge(buf + 48U, 3U, 0U, 3U, 3U, 0xFU, 0xFU, 2U, d30, 2U);
            count = 4U;
            exp_flags = 16U;
            h1_4 += 1U;
        } else if (mode == 3U) {
            /* Fail-closed B4 non-ALLOW verdict (BOT=0, DENY=1, TOP=3). */
            uint8_t choices[3] = {0U, 1U, 3U};
            uint8_t v = choices[(g / 5U) % 3U];
            encode_edge(buf + 0U,  0U, 1U, 0U, 1U, 0x1U, 0x3U, 2U, 0U, 0U);
            encode_edge(buf + 16U, 1U, 2U, 1U, 2U, 0x3U, 0x7U, v,  0U, 0U);
            encode_edge(buf + 32U, 2U, 0U, 2U, 2U, 0x7U, 0x7U, 2U, 0U, 1U);
            count = 3U;
            exp_flags = (v == 0U) ? 2U : 34U; /* DENY+ALLOW=TOP sets bit 5 (32) too */
            b4_deny += 1U;
        } else {
            /* Information-flow / taint violation (either downgrade or missing compartment). */
            if ((r & 1U) == 0U) {
                encode_edge(buf + 0U,  0U, 1U, 3U, 1U, 0x1U, 0x1U, 2U, 0U, 0U);
            } else {
                encode_edge(buf + 0U,  0U, 1U, 1U, 2U, 0x5U, 0x3U, 2U, 0U, 0U);
            }
            encode_edge(buf + 16U, 1U, 2U, 2U, 2U, 0x3U, 0x3U, 2U, 0U, 0U);
            encode_edge(buf + 32U, 2U, 0U, 2U, 2U, 0x3U, 0x3U, 2U, 0U, 1U);
            count = 3U;
            exp_flags = 4U;
            taint_bad += 1U;
        }

        got_flags = seed_fn_policy_audit_graph(s, count);
        if (got_flags != exp_flags) {
            fprintf(stderr, "FAIL graph=%llu mode=%llu got=%llu exp=%llu\n",
                    (unsigned long long)g,
                    (unsigned long long)mode,
                    (unsigned long long)got_flags,
                    (unsigned long long)exp_flags);
            return 3;
        }
    }

    /* Boundary rejection tests on short slice and count=0 / count=65. */
    s.len = 32U;
    if (seed_fn_policy_audit_graph(s, 3U) != 1U) {
        return 4;
    }
    if (seed_fn_policy_audit_graph(s, 0U) != 1U) {
        return 5;
    }
    s.len = sizeof(buf);
    if (seed_fn_policy_audit_graph(s, 65U) != 1U) {
        return 6;
    }

    *out_clean = clean;
    *out_h1_3hop = h1_3;
    *out_h1_4hop = h1_4;
    *out_b4_deny = b4_deny;
    *out_taint_bad = taint_bad;
    return 0;
}

int main(void) {
    uint64_t rng = UINT64_C(0x504F4C4943595348);
    uint64_t clean = 0U, h1_3 = 0U, h1_4 = 0U, b4_deny = 0U, taint_bad = 0U;

    if (test_b4_exhaustive() != 0) {
        fprintf(stderr, "FAIL: test_b4_exhaustive\n");
        return 1;
    }
    if (test_taint_lattice() != 0) {
        fprintf(stderr, "FAIL: test_taint_lattice\n");
        return 2;
    }
    if (test_ct_cap_eval() != 0) {
        fprintf(stderr, "FAIL: test_ct_cap_eval\n");
        return 3;
    }
    if (test_1000_policy_graphs(&rng, &clean, &h1_3, &h1_4, &b4_deny, &taint_bad) != 0) {
        fprintf(stderr, "FAIL: test_1000_policy_graphs\n");
        return 4;
    }

    printf("ARBITER_SIM_PASS graphs=%llu clean=%llu h1_3hop=%llu h1_4hop=%llu b4_deny=%llu taint_bad=%llu b4_table=16 taint_cases=4096 ct_ok=1\n",
           (unsigned long long)(clean + h1_3 + h1_4 + b4_deny + taint_bad),
           (unsigned long long)clean,
           (unsigned long long)h1_3,
           (unsigned long long)h1_4,
           (unsigned long long)b4_deny,
           (unsigned long long)taint_bad);
    return 0;
}
