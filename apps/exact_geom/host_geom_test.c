/*
 * host_geom_test.c — Zero-Epsilon Exact Geometry Host Verification Harness
 * Drives the zero-float, zero-eps Ring-0 kernel generated from geom_kernel.seed.
 * Zero heap allocation, NSW-clean (all integer arithmetic in uint64_t two's complement).
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "geom_kernel_gen.h"

_Static_assert(sizeof(seed_pod_GeomBody64) == 64U, "GeomBody64 must be exact 64 bytes");

/* Deterministic SplitMix64 PRNG (host test vector generator). */
static uint64_t sim_next_u64(uint64_t *state) {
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

/* Cast uint64_t two's-complement bit pattern to signed sign: -1, 0, +1. */
static int64_t u64_to_i64_bits(uint64_t u) {
    int64_t s;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static int verify_orient2d_adversarial(uint64_t *out_checked,
                                       uint64_t *out_float_flips,
                                       uint64_t *out_float_collapses) {
    uint64_t rng = UINT64_C(0x6E01202701020304);
    uint64_t checked = 0U;
    uint64_t float_flips = 0U;
    uint64_t float_collapses = 0U;
    uint64_t i;

    /* 10,000 near-collinear Shewchuk-style adversarial triples near base B = 2^25
       where IEEE-754 float (24-bit significand, ULP=4 at 2^25) collapses or flips sign,
       while the zero-float Seed kernel preserves exact sign on every single triple. */
    for (i = 0U; i < UINT64_C(10000); ++i) {
        uint64_t r = sim_next_u64(&rng);
        uint64_t base = (UINT64_C(1) << 25) + ((r & UINT64_C(0xFFF)) << 2);
        uint64_t flip = (r >> 12) & UINT64_C(1);

        /* Base offsets yielding exact determinant = -1 (or +1 when b,c swapped):
           (4, 3) x (7, 5) = 20 - 21 = -1.
           Perturb base offsets by integer shear multiples keeping exact det = ±1. */
        uint64_t t = (r >> 16) & UINT64_C(0x1F);
        uint64_t ax = base;
        uint64_t ay = base;
        uint64_t dx1 = UINT64_C(4) + (t * UINT64_C(4));
        uint64_t dy1 = UINT64_C(3) + (t * UINT64_C(3));
        uint64_t dx2 = UINT64_C(7) + (t * UINT64_C(4));
        uint64_t dy2 = UINT64_C(5) + (t * UINT64_C(3));
        /* Check exact det:
           (4+4t)*(5+3t) - (3+3t)*(7+4t)
           = (20 + 32t + 12t^2) - (21 + 33t + 12t^2) = -(1 + t). */
        uint64_t bx = flip ? (ax + dx2) : (ax + dx1);
        uint64_t by = flip ? (ay + dy2) : (ay + dy1);
        uint64_t cx = flip ? (ax + dx1) : (ax + dx2);
        uint64_t cy = flip ? (ay + dy1) : (ay + dy2);

        int64_t expected_sign = flip ? (int64_t)1 : (int64_t)-1;
        int64_t expected_det = flip ? (int64_t)(UINT64_C(1) + t)
                                    : u64_to_i64_bits(UINT64_C(0) - (UINT64_C(1) + t));

        uint64_t got_det_u = seed_fn_orient2d_exact(ax, ay, bx, by, cx, cy);
        int64_t got_det = u64_to_i64_bits(got_det_u);
        uint64_t got_sign_u = seed_fn_orient2d_sign(ax, ay, bx, by, cx, cy);
        int64_t got_sign = u64_to_i64_bits(got_sign_u);

        if (got_det != expected_det) {
            fprintf(stderr, "FAIL: orient2d_exact mismatch at i=%llu\n",
                    (unsigned long long)i);
            return 1;
        }
        if (got_sign != expected_sign) {
            fprintf(stderr, "FAIL: orient2d_sign mismatch at i=%llu\n",
                    (unsigned long long)i);
            return 2;
        }

#if defined(__ARM_FP) || !defined(__aarch64__)
        /* Comparison probe ONLY (never used inside the Seed kernel). */
        {
            float fax = (float)ax, fay = (float)ay;
            float fbx = (float)bx, fby = (float)by;
            float fcx = (float)cx, fcy = (float)cy;
            float fdet = (fbx - fax) * (fcy - fay) - (fby - fay) * (fcx - fax);
            int64_t fsign = (fdet > 0.0f) ? 1 : ((fdet < 0.0f) ? -1 : 0);
            if (fsign == 0) {
                float_collapses += 1U;
            } else if (fsign != expected_sign) {
                float_flips += 1U;
            }
        }
#endif
        checked += 1U;
    }

    /* Also check huge 10^9 base offset exact sign (outside float AND naive i64^2 range). */
    {
        uint64_t B = UINT64_C(1000000000);
        int64_t s1 = u64_to_i64_bits(
            seed_fn_orient2d_sign(B, B, B + UINT64_C(4), B + UINT64_C(3),
                                  B + UINT64_C(7), B + UINT64_C(5)));
        int64_t s2 = u64_to_i64_bits(
            seed_fn_orient2d_sign(B, B, B + UINT64_C(7), B + UINT64_C(5),
                                  B + UINT64_C(4), B + UINT64_C(3)));
        if (s1 != -1 || s2 != 1) {
            fprintf(stderr, "FAIL: 1e9 orient2d_sign\n");
            return 3;
        }
        /* True >2^31 difference requiring 128-bit exact cross product: */
        uint64_t big = UINT64_C(1) << 40;
        int64_t s3 = u64_to_i64_bits(
            seed_fn_orient2d_sign(UINT64_C(0), UINT64_C(0),
                                  big, big,
                                  big + UINT64_C(1), big));
        if (s3 != -1) {
            fprintf(stderr, "FAIL: 2^40 128-bit orient2d_sign got=%lld\n",
                    (long long)s3);
            return 4;
        }
    }

    /* Verify exact orient3d, incircle2d_sign (including 1e8 scale), and seg_intersect_exact. */
    if (u64_to_i64_bits(seed_fn_orient3d_exact(
            0U, 0U, 0U, 1U, 0U, 0U, 0U, 1U, 0U, 0U, 0U, 1U)) != 1) {
        fprintf(stderr, "FAIL: orient3d_exact basis\n");
        return 5;
    }
    {
        uint64_t r = UINT64_C(100000000);
        uint64_t neg_r = UINT64_C(0) - r;
        int64_t ic_on = u64_to_i64_bits(
            seed_fn_incircle2d_sign(r, 0U, 0U, r, neg_r, 0U, 0U, neg_r));
        int64_t ic_in = u64_to_i64_bits(
            seed_fn_incircle2d_sign(r, 0U, 0U, r, neg_r, 0U, 0U, 0U));
        int64_t ic_out = u64_to_i64_bits(
            seed_fn_incircle2d_sign(r, 0U, 0U, r, neg_r, 0U, r, r));
        if (ic_on != 0 || ic_in != 1 || ic_out != -1) {
            fprintf(stderr, "FAIL: incircle2d_sign 1e8\n");
            return 6;
        }
    }
    if (seed_fn_seg_intersect_exact(0U, 0U, 100U, 100U, 0U, 100U, 100U, 0U) != 1U ||
        seed_fn_seg_intersect_exact(0U, 0U, 10U, 0U, 11U, 0U, 20U, 0U) != 0U) {
        fprintf(stderr, "FAIL: seg_intersect_exact\n");
        return 7;
    }

    *out_checked = checked;
    *out_float_flips = float_flips;
    *out_float_collapses = float_collapses;
    return 0;
}

static int verify_verlet_roundtrip(uint64_t steps) {
    /* 1. Full KDK Velocity Verlet (x, v, a) */
    const seed_pod_VerletState genesis = {
        UINT64_C(0x0000000000001234),
        UINT64_C(0xFFFFFFFFFFFFFFFB), /* -5 */
        UINT64_C(7)
    };
    seed_pod_VerletState s = genesis;
    uint64_t i;
    for (i = 0U; i < steps; ++i) {
        s = seed_fn_verlet_kdk_step(&s);
    }
    for (i = 0U; i < steps; ++i) {
        s = seed_fn_verlet_kdk_inv(&s);
    }
    if (s.x != genesis.x || s.v != genesis.v || s.a != genesis.a) {
        fprintf(stderr, "FAIL: verlet KDK roundtrip mismatch\n");
        return 1;
    }

    /* 2. Pure Feistel 2-field drift + kick composition (x, v) */
    const seed_pod_Phase2 p0 = {
        UINT64_C(42),
        UINT64_C(0xFFFFFFFFFFFFFC01) /* -1023 */
    };
    seed_pod_Phase2 p = p0;
    for (i = 0U; i < steps; ++i) {
        p = seed_fn_verlet_pos_step(&p);
        p = seed_fn_verlet_vel_step(&p);
    }
    for (i = 0U; i < steps; ++i) {
        p = seed_fn_verlet_vel_inv(&p);
        p = seed_fn_verlet_pos_inv(&p);
    }
    if (p.x != p0.x || p.v != p0.v) {
        fprintf(stderr, "FAIL: verlet Feistel roundtrip mismatch\n");
        return 2;
    }
    return 0;
}

static int verify_batch_aabb_collide(uint64_t *out_hits) {
    uint8_t wire[64U * 32U];
    seed_slice_u8_t ws;
    uint64_t expected = 0U;
    uint64_t i;

    memset(wire, 0, sizeof(wire));
    for (i = 0U; i < 64U; ++i) {
        uint8_t *rec = wire + (i * 32U);
        uint32_t ax0 = (uint32_t)(i * 10U);
        uint32_t ax1 = ax0 + 10U;
        uint32_t ay0 = 0U;
        uint32_t ay1 = 20U;
        /* Alternate overlapping (even i) and strictly disjoint (odd i) boxes. */
        uint32_t bx0 = ((i & 1U) == 0U) ? (ax0 + 5U) : (ax1 + 1U);
        uint32_t bx1 = bx0 + 10U;
        uint32_t by0 = 10U;
        uint32_t by1 = 30U;

        write_u32_le(rec + 0U, ax0);
        write_u32_le(rec + 4U, ax1);
        write_u32_le(rec + 8U, ay0);
        write_u32_le(rec + 12U, ay1);
        write_u32_le(rec + 16U, bx0);
        write_u32_le(rec + 20U, bx1);
        write_u32_le(rec + 24U, by0);
        write_u32_le(rec + 28U, by1);
        if ((i & 1U) == 0U) {
            expected += 1U;
        }
    }
    ws.ptr = wire;
    ws.len = sizeof(wire);
    *out_hits = seed_fn_geom_batch_collide(ws, 64U);
    if (*out_hits != expected) {
        fprintf(stderr, "FAIL: geom_batch_collide got=%llu expected=%llu\n",
                (unsigned long long)(*out_hits),
                (unsigned long long)expected);
        return 1;
    }
    /* Verify clamped count beyond buffer length never reads OOB. */
    ws.len = 64U; /* only 2 records */
    if (seed_fn_geom_batch_collide(ws, 64U) != 1U) {
        fprintf(stderr, "FAIL: geom_batch_collide short buffer guard\n");
        return 2;
    }
    return 0;
}

int main(void) {
    uint64_t checked = 0U;
    uint64_t float_flips = 0U;
    uint64_t float_collapses = 0U;
    uint64_t batch_hits = 0U;
    const uint64_t vsteps = UINT64_C(10000);

    if (verify_orient2d_adversarial(&checked, &float_flips, &float_collapses) != 0) {
        return 1;
    }
    if (verify_verlet_roundtrip(vsteps) != 0) {
        return 2;
    }
    if (verify_batch_aabb_collide(&batch_hits) != 0) {
        return 3;
    }
    printf("GEOM_SIM_PASS orient2d_exact=%llu float_flips=%llu float_collapses=%llu verlet_steps=%llu verlet_roundtrip=EXACT batch_hits=%llu cell64_bytes=%zu\n",
           (unsigned long long)checked,
           (unsigned long long)float_flips,
           (unsigned long long)float_collapses,
           (unsigned long long)vsteps,
           (unsigned long long)batch_hits,
           sizeof(seed_pod_GeomBody64));
    return 0;
}
