/* SPDX-License-Identifier: MIT */
/* Seed v0.5 Constant-Time & ASM Refinement Wrapper Harness */
#include "../build/sound_epistemic_gen.h"
#include "../build/bloom_spatial_gen.h"

uint64_t exp_gl_is_canonical(uint64_t a) { return seed_fn_gl_is_canonical(a); }
uint64_t exp_gl_add(uint64_t a, uint64_t b) { return seed_fn_gl_add(a, b); }
uint64_t exp_gl_sub(uint64_t a, uint64_t b) { return seed_fn_gl_sub(a, b); }
uint64_t exp_gl_neg(uint64_t a) { return seed_fn_gl_neg(a); }
uint64_t exp_gl_reduce128(uint64_t lo, uint64_t hi) { return seed_fn_gl_reduce128(lo, hi); }
uint64_t exp_gl_mul(uint64_t a, uint64_t b) { return seed_fn_gl_mul(a, b); }
uint64_t exp_ascon_round_x0(uint64_t x0, uint64_t x1, uint64_t x2,
                            uint64_t x3, uint64_t x4, uint64_t rc) {
    return seed_fn_ascon_round_x0(x0, x1, x2, x3, x4, rc);
}
uint64_t exp_ascon_p12(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4) {
    return seed_fn_ascon_p12(x0, x1, x2, x3, x4);
}
uint64_t exp_b4_neg(uint64_t a) { return seed_fn_b4_neg(a); }
uint64_t exp_hohfeld_dual(uint64_t pos) { return seed_fn_hohfeld_dual(pos); }
uint64_t exp_z4_coboundary_face(uint64_t a, uint64_t b, uint64_t c) {
    return seed_fn_z4_coboundary_face(a, b, c);
}
uint64_t exp_ccd_1d_swept_hit(int64_t a, int64_t b, int64_t s, int64_t len) {
    return seed_fn_ccd_1d_swept_hit(a, b, s, len);
}
uint64_t exp_bloom_ground_pack(uint64_t d, uint64_t s, uint64_t p, uint64_t q) {
    return seed_fn_bloom_ground_pack(d, s, p, q);
}
