/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#include "../compiler/seed_common.h"

/* ============================================================================
 * SEED_DIFF_FUZZ — 4-Backend Differential Fuzzer (C17 x E-Graph x WASM x Lean)
 * ============================================================================
 * Generates deterministic valid `.seed` programs across 6 families:
 *   0: Arithmetic + sat+/sat- + bitwise + shifts + bit intrinsics
 *   1: Control flow (`if`/`match`), shadowing `let`, signed/unsigned cmps, newline `(`
 *   2: Bounded `step(N [, lim]) i [where cond]` loops & multi-var mutation
 *   3: E-Graph algebraic identity & mutation stress
 *   4: Stack `Arena<64>` + `Slice<u8>` load/store/copy/subslice + dead stores
 *   5: Value `struct` (`FuzzPair`) construction, helper return, field get/set, narrow u32
 *
 * Compares exact 64-bit bit-patterns across:
 *   (1) Direct C17 (`seed_emit_c17`)
 *   (2) E-Graph Optimized C17 (`seed_egraph_optimize` -> `seed_emit_c17`)
 *   (3) WebAssembly 1.0 (`seed_emit_wasm_ex` via Bun)
 *   (4) Pure-Init Lean 4 (`seed_emit_lean_spec_ex` via `lean --run`)
 *
 * Phase 2: 100 parameterized SMT QF_BV Translation Validation programs
 *   verifying `SDAG == E-Graph` and `SDAG == Raw WASM 1.0 Binary` over ALL inputs.
 * ============================================================================ */

#define FUZZ_BATCH 25U

static uint64_t rng_next(uint64_t *s) {
    *s += UINT64_C(0x9E3779B97F4A7C15);
    uint64_t z = *s;
    z = (z ^ (z >> 30U)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27U)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31U);
}

static uint64_t rng_range(uint64_t *s, uint64_t n) {
    return (n == 0U) ? 0U : (rng_next(s) % n);
}

static seed_unit_t g_u;
static seed_unit_t g_u_opt;
static char g_src[32768];
static char g_c_batch[1048576];
static char g_opt_batch[1048576];
static char g_lean_batch[1048576];
static char g_tmp_buf[131072];
static uint8_t g_wasm_buf[131072];
static char g_batch_src[FUZZ_BATCH][8192];
static size_t g_batch_len[FUZZ_BATCH];

static void gen_u64_const(seed_buf_t *b, uint64_t *s) {
    static const uint64_t kEdges[10] = {
        UINT64_C(0), UINT64_C(1), UINT64_C(2), UINT64_C(7), UINT64_C(31),
        UINT64_C(32), UINT64_C(63), UINT64_C(255), UINT64_C(0xFFFFFFFF),
        UINT64_C(0x7FFFFFFFFFFFFFFF)
    };
    uint64_t k = rng_range(s, 14U);
    if (k < 10U) {
        seed_buf_put_u64(b, kEdges[k]);
    } else {
        seed_buf_put_u64(b, rng_next(s) & UINT64_C(0x7FFFFFFFFFFFFFFF));
    }
}

static void gen_i64_const(seed_buf_t *b, uint64_t *s) {
    uint64_t k = rng_range(s, 10U);
    if (k == 0U) seed_buf_puts(b, "0");
    else if (k == 1U) seed_buf_puts(b, "1");
    else if (k == 2U) seed_buf_puts(b, "(-1)");
    else if (k == 3U) seed_buf_puts(b, "9223372036854775807");
    else if (k == 4U) seed_buf_puts(b, "(-9223372036854775807 - 1)");
    else if (k == 5U) seed_buf_puts(b, "(-9223372036854775807)");
    else if (k == 6U) seed_buf_puts(b, "(-42)");
    else if (k == 7U) seed_buf_puts(b, "42");
    else if (k == 8U) seed_buf_put_u64(b, rng_next(s) & UINT64_C(0xFFFF));
    else {
        seed_buf_puts(b, "(-");
        seed_buf_put_u64(b, (rng_next(s) & UINT64_C(0xFFFF)) + 1U);
        seed_buf_putc(b, ')');
    }
}

static void gen_u64_expr(seed_buf_t *b, uint64_t *s, uint32_t depth, uint32_t max_var) {
    if (depth == 0U) {
        if (max_var > 0U && rng_range(s, 3U) != 0U) {
            seed_buf_putc(b, 'v');
            seed_buf_put_u64(b, rng_range(s, max_var));
        } else {
            gen_u64_const(b, s);
        }
        return;
    }
    uint64_t pick = rng_range(s, 16U);
    if (pick == 0U) {
        seed_buf_putc(b, '(');
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " wrap+ ");
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 1U) {
        seed_buf_putc(b, '(');
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " wrap- ");
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 2U) {
        seed_buf_putc(b, '(');
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " wrap* ");
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 3U) {
        seed_buf_putc(b, '(');
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " & ");
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 4U) {
        seed_buf_putc(b, '(');
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " | ");
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 5U) {
        seed_buf_putc(b, '(');
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " ^ ");
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 6U) {
        seed_buf_putc(b, '(');
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " << ");
        seed_buf_put_u64(b, rng_range(s, 64U));
        seed_buf_putc(b, ')');
    } else if (pick == 7U) {
        seed_buf_putc(b, '(');
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " >> ");
        seed_buf_put_u64(b, rng_range(s, 64U));
        seed_buf_putc(b, ')');
    } else if (pick == 8U) {
        seed_buf_puts(b, "clz(");
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 9U) {
        seed_buf_puts(b, "ctz(");
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 10U) {
        seed_buf_puts(b, "popcnt(");
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 11U) {
        seed_buf_puts(b, "rotl(");
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, ", ");
        seed_buf_put_u64(b, rng_range(s, 64U));
        seed_buf_putc(b, ')');
    } else if (pick == 12U) {
        seed_buf_puts(b, "rotr(");
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, ", ");
        seed_buf_put_u64(b, rng_range(s, 64U));
        seed_buf_putc(b, ')');
    } else if (pick == 13U) {
        seed_buf_puts(b, "(~");
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 14U) {
        seed_buf_puts(b, "select(");
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " != 0, ");
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, ", ");
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else {
        seed_buf_puts(b, "rotl(");
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, ", (");
        gen_u64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " & 63))");
    }
}

static void gen_i64_expr(seed_buf_t *b, uint64_t *s, uint32_t depth, uint32_t max_var) {
    if (depth == 0U) {
        if (max_var > 0U && rng_range(s, 3U) != 0U) {
            seed_buf_putc(b, 's');
            seed_buf_put_u64(b, rng_range(s, max_var));
        } else {
            gen_i64_const(b, s);
        }
        return;
    }
    uint64_t pick = rng_range(s, 10U);
    if (pick == 0U) {
        seed_buf_putc(b, '(');
        gen_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " sat+ ");
        gen_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 1U) {
        seed_buf_putc(b, '(');
        gen_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " sat- ");
        gen_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 2U) {
        seed_buf_putc(b, '(');
        gen_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " wrap+ ");
        gen_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 3U) {
        seed_buf_putc(b, '(');
        gen_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " wrap- ");
        gen_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 4U) {
        seed_buf_puts(b, "ashr(");
        gen_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, ", ");
        seed_buf_put_u64(b, rng_range(s, 64U));
        seed_buf_putc(b, ')');
    } else if (pick == 5U) {
        seed_buf_puts(b, "sym_shr(");
        gen_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, ", ");
        seed_buf_put_u64(b, rng_range(s, 64U));
        seed_buf_putc(b, ')');
    } else if (pick == 6U) {
        seed_buf_puts(b, "mul_shr(");
        gen_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, ", ");
        gen_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, ", ");
        seed_buf_put_u64(b, rng_range(s, 64U));
        seed_buf_putc(b, ')');
    } else if (pick == 7U) {
        seed_buf_puts(b, "(-");
        gen_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else {
        seed_buf_puts(b, "select(");
        gen_i64_expr(b, s, depth - 1U, max_var);
        static const char *const kCmp[6] = {" < ", " <= ", " > ", " >= ", " == ", " != "};
        seed_buf_puts(b, kCmp[rng_range(s, 6U)]);
        gen_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, ", ");
        gen_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, ", ");
        gen_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    }
}

static size_t gen_program(uint32_t id, char *dst, size_t cap) {
    uint64_t s = UINT64_C(0x5EED210000000001) ^ ((uint64_t)id * UINT64_C(0x9E3779B97F4A7C15));
    (void)rng_next(&s);
    uint32_t fam = id % 6U;
    seed_buf_t b;
    seed_buf_init(&b, dst, cap);

    seed_buf_puts(&b, "namespace fuzz_");
    seed_buf_put_u64(&b, (uint64_t)id);
    seed_buf_puts(&b, "\n\n");

    if (fam == 0U) {
        /* Family 0: Arithmetic + sat+/sat- + bitwise + shifts + bit intrinsics */
        seed_buf_puts(&b, "pub fn fuzz_entry() -> u64 {\n");
        for (uint32_t i = 0U; i < 3U; ++i) {
            seed_buf_puts(&b, "    let v");
            seed_buf_put_u64(&b, (uint64_t)i);
            seed_buf_puts(&b, ": u64 = ");
            gen_u64_expr(&b, &s, (i == 0U) ? 1U : 2U, i);
            seed_buf_putc(&b, '\n');
        }
        for (uint32_t i = 0U; i < 3U; ++i) {
            seed_buf_puts(&b, "    let s");
            seed_buf_put_u64(&b, (uint64_t)i);
            seed_buf_puts(&b, ": i64 = ");
            gen_i64_expr(&b, &s, (i == 0U) ? 1U : 2U, i);
            seed_buf_putc(&b, '\n');
        }
        seed_buf_puts(&b, "    let r: i64 = ");
        gen_i64_expr(&b, &s, 2U, 3U);
        seed_buf_puts(&b, "\n    (v2 ^ (r wrap+ 17))\n}\n");
    } else if (fam == 1U) {
        /* Family 1: Control flow (`if`/`match`), shadowing `let`, cmps, newline `(` */
        seed_buf_puts(&b, "priv fn helper_f(a: u64, b: i64) -> u64 {\n");
        seed_buf_puts(&b, "    let m = a & 0xFFFF\n    (m wrap+ b)\n}\n\n");
        seed_buf_puts(&b, "pub fn fuzz_entry() -> u64 {\n");
        seed_buf_puts(&b, "    let v0: u64 = ");
        gen_u64_const(&b, &s);
        seed_buf_puts(&b, "\n    let v1: u64 = ");
        gen_u64_const(&b, &s);
        seed_buf_puts(&b, "\n    let s0: i64 = ");
        gen_i64_const(&b, &s);
        seed_buf_puts(&b, "\n    let s1: i64 = ");
        gen_i64_const(&b, &s);
        static const char *const kUcmp[6] = {" < ", " <= ", " > ", " >= ", " == ", " != "};
        static const char *const kScmp[6] = {" < ", " <= ", " > ", " >= ", " == ", " != "};
        seed_buf_puts(&b, "\n    let x: u64 = if (v0");
        seed_buf_puts(&b, kUcmp[rng_range(&s, 6U)]);
        seed_buf_puts(&b, "v1) || (s0");
        seed_buf_puts(&b, kScmp[rng_range(&s, 6U)]);
        seed_buf_puts(&b, "s1) {\n        let inner = ");
        gen_u64_expr(&b, &s, 1U, 2U);
        seed_buf_puts(&b, "\n        helper_f(inner, s0)\n    } else {\n        let inner = ");
        gen_u64_expr(&b, &s, 1U, 2U);
        seed_buf_puts(&b, "\n        (inner ^ s1)\n    }\n");
        seed_buf_puts(&b, "    let tag: i64 = ");
        seed_buf_put_u64(&b, rng_range(&s, 4U));
        seed_buf_puts(&b, "\n    let y: u64 = match tag {\n");
        seed_buf_puts(&b, "        0 => x wrap+ ");
        seed_buf_put_u64(&b, rng_range(&s, 100U));
        seed_buf_puts(&b, ",\n        1 => x ^ ");
        seed_buf_put_u64(&b, rng_range(&s, 255U));
        seed_buf_puts(&b, ",\n        _ => ");
        gen_u64_expr(&b, &s, 1U, 2U);
        seed_buf_puts(&b, "\n    }\n    (x wrap+ y)\n}\n");
    } else if (fam == 2U) {
        /* Family 2: Bounded `step(N [, lim]) i [where cond]` & multi-var mutation */
        uint64_t n = 1U + rng_range(&s, 12U);
        uint64_t lim = 1U + rng_range(&s, n);
        bool use_lim = rng_range(&s, 2U) != 0U;
        bool use_where = rng_range(&s, 2U) != 0U;
        seed_buf_puts(&b, "pub fn fuzz_entry() -> u64 {\n");
        seed_buf_puts(&b, "    let mut acc: u64 = ");
        seed_buf_put_u64(&b, rng_range(&s, 500U));
        seed_buf_puts(&b, "\n    let mut st: u64 = ");
        seed_buf_put_u64(&b, rng_range(&s, 200U) + 1U);
        seed_buf_puts(&b, "\n    let k: u64 = ");
        seed_buf_put_u64(&b, rng_range(&s, 64U) + 1U);
        seed_buf_puts(&b, "\n    step(");
        seed_buf_put_u64(&b, n);
        if (use_lim) {
            seed_buf_puts(&b, ", ");
            seed_buf_put_u64(&b, lim);
        }
        seed_buf_puts(&b, ") i");
        if (use_where) {
            seed_buf_puts(&b, " where acc < 4000");
        }
        seed_buf_puts(&b, " {\n        let t = (st wrap* 3) wrap+ i\n");
        seed_buf_puts(&b, "        if (i & 1) == 0 {\n");
        seed_buf_puts(&b, "            acc = (acc wrap+ t) ^ k\n");
        seed_buf_puts(&b, "            st = rotl(st wrap+ 5, ");
        seed_buf_put_u64(&b, rng_range(&s, 16U) + 1U);
        seed_buf_puts(&b, ")\n        } else {\n");
        seed_buf_puts(&b, "            acc = acc wrap+ (t >> 1)\n");
        seed_buf_puts(&b, "        }\n    }\n    acc ^ st\n}\n");
    } else if (fam == 3U) {
        /* Family 3: E-Graph algebraic identity & mutation stress */
        seed_buf_puts(&b, "pub fn fuzz_entry() -> u64 {\n");
        seed_buf_puts(&b, "    let mut a: u64 = ");
        gen_u64_const(&b, &s);
        seed_buf_puts(&b, "\n    let b: u64 = ");
        gen_u64_const(&b, &s);
        seed_buf_puts(&b, "\n    let c = (a wrap+ 0) ^ (b ^ b)\n");
        seed_buf_puts(&b, "    let d = ((a wrap* 1) wrap+ b) wrap- b\n");
        seed_buf_puts(&b, "    let e = (c & c) | (d & 0)\n");
        seed_buf_puts(&b, "    let mut acc: u64 = e\n");
        seed_buf_puts(&b, "    if (a & 1) == 0 {\n");
        seed_buf_puts(&b, "        a = (a wrap+ ");
        seed_buf_put_u64(&b, rng_range(&s, 100U) + 1U);
        seed_buf_puts(&b, ") ^ 0xFF\n");
        seed_buf_puts(&b, "        acc = acc wrap+ a\n");
        seed_buf_puts(&b, "    } else {\n");
        seed_buf_puts(&b, "        a = a wrap- ");
        seed_buf_put_u64(&b, rng_range(&s, 50U) + 1U);
        seed_buf_puts(&b, "\n        acc = acc ^ a\n    }\n");
        seed_buf_puts(&b, "    let f = (a wrap+ 0) wrap+ (acc wrap+ 0)\n");
        seed_buf_puts(&b, "    let g = (a wrap+ c) ^ (d wrap+ e)\n");
        seed_buf_puts(&b, "    (f ^ g) wrap+ (");
        gen_u64_expr(&b, &s, 1U, 0U);
        seed_buf_puts(&b, ")\n}\n");
    } else if (fam == 4U) {
        /* Family 4: Arena<64> + Slice<u8> load/store/copy/subslice + dead stores */
        uint32_t v0 = (uint32_t)rng_next(&s);
        uint32_t v1 = (uint32_t)rng_next(&s);
        uint32_t off0 = (uint32_t)(rng_range(&s, 4U) * 4U);
        uint32_t copy_len = (uint32_t)(4U + rng_range(&s, 12U));
        uint32_t idx = (uint32_t)rng_range(&s, 16U);
        uint32_t bval = (uint32_t)(rng_next(&s) & 0xFFU);
        seed_buf_puts(&b, "pub fn fuzz_entry() -> u64 {\n");
        seed_buf_puts(&b, "    let mut a: Arena<64>\n");
        seed_buf_puts(&b, "    let mut s: Slice<u8> = slice_of(a, 32)\n");
        seed_buf_puts(&b, "    let _w0 = slice_store_u32_le(s, ");
        seed_buf_put_u64(&b, (uint64_t)off0);
        seed_buf_puts(&b, ", ");
        seed_buf_put_u64(&b, (uint64_t)v0);
        seed_buf_puts(&b, ")\n    let _w1 = slice_store_u32_le(s, 16, ");
        seed_buf_put_u64(&b, (uint64_t)v1);
        seed_buf_puts(&b, ")\n    let l32 = slice_load_u32_le(s, ");
        seed_buf_put_u64(&b, (uint64_t)off0);
        seed_buf_puts(&b, ")\n    let l64 = slice_load_u64_le(s, 16)\n");
        seed_buf_puts(&b, "    let mut b2: Arena<64>\n");
        seed_buf_puts(&b, "    let mut d: Slice<u8> = slice_of(b2, 32)\n");
        seed_buf_puts(&b, "    let copied = slice_copy(d, 0, s, ");
        seed_buf_put_u64(&b, (uint64_t)off0);
        seed_buf_puts(&b, ", ");
        seed_buf_put_u64(&b, (uint64_t)copy_len);
        seed_buf_puts(&b, ")\n    let sub = subslice(d, 0, 16)\n");
        seed_buf_puts(&b, "    d[");
        seed_buf_put_u64(&b, (uint64_t)idx);
        seed_buf_puts(&b, "] = ");
        seed_buf_put_u64(&b, (uint64_t)bval);
        seed_buf_puts(&b, "\n    let b0 = d[");
        seed_buf_put_u64(&b, (uint64_t)idx);
        seed_buf_puts(&b, "]\n    let _dead_w = slice_store_u32_le(d, 0, 0x12345678)\n");
        seed_buf_puts(&b, "    (l32 ^ l64 ^ copied ^ slice_len(sub) ^ b0)\n}\n");
    } else {
        /* Family 5: Value struct construction, helper return, field get/set, narrow u32 */
        uint64_t x0 = rng_next(&s) & UINT64_C(0xFFFFFFFF);
        uint64_t y0 = rng_next(&s) & UINT64_C(0xFFFFFFFF);
        uint64_t t0 = rng_next(&s) & UINT64_C(0xFFFFFFFF);
        uint64_t dv = rng_range(&s, 10000U) + 1U;
        uint64_t nt = rng_next(&s) & UINT64_C(0xFFFF);
        seed_buf_puts(&b, "pub struct FuzzPair {\n"
                          "    a: u64,\n"
                          "    b: u64,\n"
                          "    tag: u32,\n"
                          "    ok: u32,\n"
                          "}\n\n"
                          "priv fn make_fp(x: u64, y: u64, t: u32) -> FuzzPair {\n"
                          "    FuzzPair {\n"
                          "        a: x wrap+ y,\n"
                          "        b: x ^ y,\n"
                          "        tag: t,\n"
                          "        ok: 1,\n"
                          "    }\n"
                          "}\n\n"
                          "pub fn fuzz_entry() -> u64 {\n"
                          "    let mut p: FuzzPair = make_fp(");
        seed_buf_put_u64(&b, x0);
        seed_buf_puts(&b, ", ");
        seed_buf_put_u64(&b, y0);
        seed_buf_puts(&b, ", ");
        seed_buf_put_u64(&b, t0);
        seed_buf_puts(&b, ")\n    let prev_a = p.a\n    p.a = p.a wrap+ ");
        seed_buf_put_u64(&b, dv);
        seed_buf_puts(&b, "\n    p.b = rotl(p.b, ");
        seed_buf_put_u64(&b, rng_range(&s, 31U) + 1U);
        seed_buf_puts(&b, ") ^ prev_a\n    p.tag = ");
        seed_buf_put_u64(&b, nt);
        seed_buf_puts(&b, "\n    let r = (p.a wrap+ p.b) ^ (p.tag wrap+ p.ok)\n");
        seed_buf_puts(&b, "    select(p.ok == 1, r, 0)\n}\n");
    }
    return b.overflow ? 0U : b.len;
}

static void gen_tv_i64_expr(seed_buf_t *b, uint64_t *s, uint32_t depth, uint32_t max_var) {
    if (depth == 0U) {
        if (max_var > 0U && rng_range(s, 3U) != 0U) {
            seed_buf_putc(b, 's');
            seed_buf_put_u64(b, rng_range(s, max_var));
        } else {
            gen_i64_const(b, s);
        }
        return;
    }
    uint64_t pick = rng_range(s, 9U);
    if (pick == 0U) {
        seed_buf_putc(b, '(');
        gen_tv_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " sat+ ");
        gen_tv_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 1U) {
        seed_buf_putc(b, '(');
        gen_tv_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " sat- ");
        gen_tv_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 2U) {
        seed_buf_putc(b, '(');
        gen_tv_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " wrap+ ");
        gen_tv_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 3U) {
        seed_buf_putc(b, '(');
        gen_tv_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, " wrap- ");
        gen_tv_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else if (pick == 4U) {
        seed_buf_puts(b, "ashr(");
        gen_tv_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, ", ");
        seed_buf_put_u64(b, rng_range(s, 64U));
        seed_buf_putc(b, ')');
    } else if (pick == 5U) {
        seed_buf_puts(b, "sym_shr(");
        gen_tv_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, ", ");
        seed_buf_put_u64(b, rng_range(s, 64U));
        seed_buf_putc(b, ')');
    } else if (pick == 6U) {
        seed_buf_puts(b, "(-");
        gen_tv_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    } else {
        seed_buf_puts(b, "select(");
        gen_tv_i64_expr(b, s, depth - 1U, max_var);
        static const char *const kCmp[6] = {" < ", " <= ", " > ", " >= ", " == ", " != "};
        seed_buf_puts(b, kCmp[rng_range(s, 6U)]);
        gen_tv_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, ", ");
        gen_tv_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_puts(b, ", ");
        gen_tv_i64_expr(b, s, depth - 1U, max_var);
        seed_buf_putc(b, ')');
    }
}

static size_t gen_tv_program(uint32_t id, char *dst, size_t cap) {
    uint64_t s = UINT64_C(0x5EED220000000001) ^ ((uint64_t)id * UINT64_C(0xBF58476D1CE4E5B9));
    (void)rng_next(&s);
    uint32_t fam = id % 5U;
    seed_buf_t b;
    seed_buf_init(&b, dst, cap);

    seed_buf_puts(&b, "namespace tv_");
    seed_buf_put_u64(&b, (uint64_t)id);
    seed_buf_puts(&b, "\n\n");

    if (fam == 0U) {
        /* Parameterized scalar arithmetic + sat+/sat- + bit intrinsics */
        seed_buf_puts(&b, "pub fn tv_fn(v0: u64, v1: u64, s0: i64, s1: i64) -> u64 {\n"
                          "    let a: u64 = ");
        gen_u64_expr(&b, &s, 2U, 2U);
        seed_buf_puts(&b, "\n    let b: i64 = ");
        gen_tv_i64_expr(&b, &s, 2U, 2U);
        seed_buf_puts(&b, "\n    (a ^ b)\n}\n");
    } else if (fam == 1U) {
        /* Parameterized if/match + ashr/sym_shr/sat- */
        seed_buf_puts(&b, "pub fn tv_fn(v0: u64, v1: u64, s0: i64, s1: i64) -> u64 {\n"
                          "    let t = ashr(s0, ");
        seed_buf_put_u64(&b, rng_range(&s, 32U));
        seed_buf_puts(&b, ") wrap+ sym_shr(s1, ");
        seed_buf_put_u64(&b, rng_range(&s, 16U));
        seed_buf_puts(&b, ")\n    let m = (s0 sat- s1) ^ (s0 sat+ s1)\n"
                          "    let x = if (v0 & 1) == 0 { (t ^ m) wrap+ v1 } else { (v0 sat+ v1) ^ t }\n"
                          "    match (v1 & 3) {\n"
                          "        0 => x wrap+ v0,\n"
                          "        1 => rotl(x, 7),\n"
                          "        _ => x ^ s0\n"
                          "    }\n}\n");
    } else if (fam == 2U) {
        /* Parameterized E-Graph algebraic identity rewrites */
        seed_buf_puts(&b, "pub fn tv_fn(v0: u64, v1: u64, s0: i64, s1: i64) -> u64 {\n"
                          "    let c0 = (v0 wrap+ 0) ^ (v1 ^ v1)\n"
                          "    let c1 = ((v0 wrap* 1) wrap+ v1) wrap- v1\n"
                          "    let c2 = select(s0 == s1, v0, v0)\n"
                          "    let c3 = rotl(rotr(v1, ");
        uint64_t sh = 1U + rng_range(&s, 62U);
        seed_buf_put_u64(&b, sh);
        seed_buf_puts(&b, "), ");
        seed_buf_put_u64(&b, sh);
        seed_buf_puts(&b, ")\n    let c4 = (s0 wrap+ 0) ^ (s1 wrap- s1)\n"
                          "    (c0 wrap+ c1) ^ (c2 wrap+ c3) ^ c4\n}\n");
    } else if (fam == 3U) {
        /* Parameterized struct value construction + field get/set (scalar return) */
        seed_buf_puts(&b, "pub struct TvPair {\n"
                          "    a: u64,\n"
                          "    b: u64,\n"
                          "    tag: u32,\n"
                          "    ok: u32,\n"
                          "}\n\n"
                          "pub fn tv_fn(v0: u64, v1: u64, s0: i64, s1: i64) -> u64 {\n"
                          "    let mut p: TvPair = TvPair {\n"
                          "        a: v0 wrap+ v1,\n"
                          "        b: s0 ^ s1,\n"
                          "        tag: ");
        seed_buf_put_u64(&b, rng_next(&s) & UINT64_C(0xFFFFFFFF));
        seed_buf_puts(&b, ",\n        ok: 1,\n"
                          "    }\n"
                          "    p.a = p.a wrap+ (s0 & 0xFFFF)\n"
                          "    p.b = p.b ^ p.tag\n"
                          "    select(p.ok == 1, p.a wrap+ p.b, 0)\n}\n");
    } else {
        /* Parameterized bounded step(4) loop */
        seed_buf_puts(&b, "pub fn tv_fn(v0: u64, v1: u64, s0: i64, s1: i64) -> u64 {\n"
                          "    let mut acc: u64 = v0\n"
                          "    step(4) i {\n"
                          "        acc = (acc wrap+ v1 wrap+ i) ^ (s0 wrap+ s1)\n"
                          "    }\n"
                          "    acc\n}\n");
    }
    return b.overflow ? 0U : b.len;
}

static bool write_file(const char *path, const void *data, size_t len) {
    FILE *fp = fopen(path, "wb");
    if (!fp) return false;
    size_t w = fwrite(data, 1U, len, fp);
    fclose(fp);
    return w == len;
}

static bool run_cmd_capture(const char *cmd, uint64_t *vals, uint32_t expected) {
    FILE *pp = popen(cmd, "r");
    if (!pp) return false;
    char line[256];
    uint32_t seen = 0U;
    while (fgets(line, (int)sizeof(line), pp) != NULL) {
        unsigned idx = 0U;
        unsigned long long v = 0ULL;
        if (sscanf(line, "%u=%llu", &idx, &v) == 2 && idx < expected) {
            vals[idx] = (uint64_t)v;
            seen++;
        }
    }
    int rc = pclose(pp);
    return (rc != -1 && WIFEXITED(rc) && WEXITSTATUS(rc) == 0 && seen == expected);
}

static void save_repro(uint32_t id, const char *src, size_t len) {
    char p[128];
    snprintf(p, sizeof(p), "/tmp/seed_fuzz_fail_%u.seed", id);
    (void)write_file(p, src, len);
    fprintf(stderr, "Saved reproducer: %s\n", p);
}

typedef struct {
    uint32_t a;
    uint32_t b;
} fuzz_res_t;

static bool run_phase1_range(uint32_t start, uint32_t count,
                             const char *lean_bin, const char *auditor_bin,
                             bool do_spot, uint32_t *out_spot) {
    char dir[128];
    snprintf(dir, sizeof(dir), "/tmp/seed_fuzz_%ld", (long)getpid());
    (void)mkdir(dir, 0755);

    uint32_t done = 0U;
    char spot_paths[30][256];
    uint32_t spot_fam_cnt[6] = {0};
    uint32_t spot_count = 0U;

    while (done < count) {
        uint32_t bcount = ((count - done) < FUZZ_BATCH) ? (count - done) : FUZZ_BATCH;
        seed_buf_t cb, ob, lb;
        seed_buf_init(&cb, g_c_batch, sizeof(g_c_batch));
        seed_buf_init(&ob, g_opt_batch, sizeof(g_opt_batch));
        seed_buf_init(&lb, g_lean_batch, sizeof(g_lean_batch));

        seed_buf_puts(&cb, "#include <stdio.h>\n#include <stdint.h>\n\n");
        seed_buf_puts(&ob, "#include <stdio.h>\n#include <stdint.h>\n\n");

        for (uint32_t i = 0U; i < bcount; ++i) {
            uint32_t id = start + done + i;
            size_t slen = gen_program(id, g_src, sizeof(g_src));
            if (slen == 0U || slen >= sizeof(g_batch_src[i])) {
                fprintf(stderr, "FAIL: gen_program overflow id=%u\n", id);
                return false;
            }
            seed_memcpy_s(g_batch_src[i], g_src, slen);
            g_batch_src[i][slen] = '\0';
            g_batch_len[i] = slen;

            if (!seed_parse_source(&g_u, g_src, slen) || g_u.diag_count != 0U ||
                !seed_air_check_and_erase(&g_u) || g_u.diag_count != 0U) {
                fprintf(stderr, "FAIL: parse/air failed id=%u fam=%u diags=%u\n",
                        id, id % 6U, g_u.diag_count);
                for (uint32_t d = 0U; d < g_u.diag_count; ++d) {
                    fprintf(stderr, "  E%u:%u %s: %s\n", g_u.diags[d].code,
                            g_u.diags[d].line, g_u.diags[d].subject, g_u.diags[d].msg);
                }
                save_repro(id, g_src, slen);
                return false;
            }

            /* 1. Direct C17 wrapped in namespace-like static rename via #define */
            seed_buf_t tb;
            seed_buf_init(&tb, g_tmp_buf, sizeof(g_tmp_buf));
            if (!seed_emit_c17(&g_u, &tb, g_u.type_count > 0U) || tb.overflow) {
                fprintf(stderr, "FAIL: emit_c17 id=%u\n", id);
                save_repro(id, g_src, slen);
                return false;
            }
            seed_buf_puts(&cb, "#define seed_fn_fuzz_entry seed_fuzz_fn_");
            seed_buf_put_u64(&cb, (uint64_t)i);
            seed_buf_puts(&cb, "\n#define seed_fn_helper_f seed_fuzz_hf_");
            seed_buf_put_u64(&cb, (uint64_t)i);
            seed_buf_puts(&cb, "\n#define seed_pod_FuzzPair seed_fp_");
            seed_buf_put_u64(&cb, (uint64_t)i);
            seed_buf_puts(&cb, "\n#define seed_fn_make_fp seed_mfp_");
            seed_buf_put_u64(&cb, (uint64_t)i);
            seed_buf_putc(&cb, '\n');
            seed_buf_puts(&cb, g_tmp_buf);
            seed_buf_puts(&cb, "\n#undef seed_fn_fuzz_entry\n#undef seed_fn_helper_f"
                               "\n#undef seed_pod_FuzzPair\n#undef seed_fn_make_fp\n\n");
            if (cb.overflow) {
                fprintf(stderr, "FAIL: c17 batch overflow id=%u\n", id);
                return false;
            }

            /* 2. E-Graph optimized C17 */
            g_u_opt = g_u;
            if (!seed_egraph_optimize(&g_u_opt, 8U, NULL, NULL)) {
                fprintf(stderr, "FAIL: egraph_optimize id=%u\n", id);
                save_repro(id, g_src, slen);
                return false;
            }
            seed_buf_init(&tb, g_tmp_buf, sizeof(g_tmp_buf));
            if (!seed_emit_c17(&g_u_opt, &tb, g_u_opt.type_count > 0U) || tb.overflow) {
                fprintf(stderr, "FAIL: emit_c17(opt) id=%u\n", id);
                save_repro(id, g_src, slen);
                return false;
            }
            seed_buf_puts(&ob, "#define seed_fn_fuzz_entry seed_opt_fn_");
            seed_buf_put_u64(&ob, (uint64_t)i);
            seed_buf_puts(&ob, "\n#define seed_fn_helper_f seed_opt_hf_");
            seed_buf_put_u64(&ob, (uint64_t)i);
            seed_buf_puts(&ob, "\n#define seed_pod_FuzzPair seed_ofp_");
            seed_buf_put_u64(&ob, (uint64_t)i);
            seed_buf_puts(&ob, "\n#define seed_fn_make_fp seed_omfp_");
            seed_buf_put_u64(&ob, (uint64_t)i);
            seed_buf_putc(&ob, '\n');
            seed_buf_puts(&ob, g_tmp_buf);
            seed_buf_puts(&ob, "\n#undef seed_fn_fuzz_entry\n#undef seed_fn_helper_f"
                               "\n#undef seed_pod_FuzzPair\n#undef seed_fn_make_fp\n\n");

            /* 3. WASM 1.0 */
            size_t wlen = seed_emit_wasm_ex(&g_u, g_wasm_buf, sizeof(g_wasm_buf), 0U);
            if (wlen == 0U) {
                fprintf(stderr, "FAIL: emit_wasm id=%u\n", id);
                save_repro(id, g_src, slen);
                return false;
            }
            char wp[256];
            snprintf(wp, sizeof(wp), "%s/p_%u.wasm", dir, i);
            if (!write_file(wp, g_wasm_buf, wlen)) return false;
            if (do_spot) {
                uint32_t fam_i = id % 6U;
                if (spot_fam_cnt[fam_i] < 5U && spot_count < 30U) {
                    snprintf(spot_paths[spot_count], sizeof(spot_paths[spot_count]),
                             "%s/spot_%u.wasm", dir, spot_count);
                    (void)write_file(spot_paths[spot_count], g_wasm_buf, wlen);
                    spot_fam_cnt[fam_i]++;
                    spot_count++;
                }
            }

            /* 4. Lean 4 Pure-Init */
            seed_buf_init(&tb, g_tmp_buf, sizeof(g_tmp_buf));
            if (!seed_emit_lean_spec_ex(&g_u, &tb, false) || tb.overflow) {
                fprintf(stderr, "FAIL: emit_lean id=%u\n", id);
                save_repro(id, g_src, slen);
                return false;
            }
            seed_buf_puts(&lb, "namespace Fuzz");
            seed_buf_put_u64(&lb, (uint64_t)i);
            seed_buf_putc(&lb, '\n');
            seed_buf_puts(&lb, g_tmp_buf);
            seed_buf_puts(&lb, "\nend Fuzz");
            seed_buf_put_u64(&lb, (uint64_t)i);
            seed_buf_puts(&lb, "\n\n");
        }

        seed_buf_puts(&cb, "int main(void) {\n");
        seed_buf_puts(&ob, "int main(void) {\n");
        seed_buf_puts(&lb, "def main : IO Unit := do\n");
        for (uint32_t i = 0U; i < bcount; ++i) {
            seed_buf_puts(&cb, "    printf(\"");
            seed_buf_put_u64(&cb, (uint64_t)i);
            seed_buf_puts(&cb, "=%llu\\n\", (unsigned long long)seed_fuzz_fn_");
            seed_buf_put_u64(&cb, (uint64_t)i);
            seed_buf_puts(&cb, "());\n");

            seed_buf_puts(&ob, "    printf(\"");
            seed_buf_put_u64(&ob, (uint64_t)i);
            seed_buf_puts(&ob, "=%llu\\n\", (unsigned long long)seed_opt_fn_");
            seed_buf_put_u64(&ob, (uint64_t)i);
            seed_buf_puts(&ob, "());\n");

            seed_buf_puts(&lb, "  IO.println s!\"");
            seed_buf_put_u64(&lb, (uint64_t)i);
            seed_buf_puts(&lb, "={Fuzz");
            seed_buf_put_u64(&lb, (uint64_t)i);
            seed_buf_puts(&lb, ".seed_fn_fuzz_entry}\"\n");
        }
        seed_buf_puts(&cb, "    return 0;\n}\n");
        seed_buf_puts(&ob, "    return 0;\n}\n");

        char c_path[256], c_bin[256], o_path[256], o_bin[256], l_path[256], j_path[256];
        snprintf(c_path, sizeof(c_path), "%s/c17.c", dir);
        snprintf(c_bin, sizeof(c_bin), "%s/c17", dir);
        snprintf(o_path, sizeof(o_path), "%s/opt.c", dir);
        snprintf(o_bin, sizeof(o_bin), "%s/opt", dir);
        snprintf(l_path, sizeof(l_path), "%s/batch.lean", dir);
        snprintf(j_path, sizeof(j_path), "%s/run_wasm.mjs", dir);

        if (cb.overflow || ob.overflow || lb.overflow) {
            fprintf(stderr, "FAIL: batch buffer overflow\n");
            return false;
        }
        if (!write_file(c_path, g_c_batch, cb.len) || !write_file(o_path, g_opt_batch, ob.len) ||
            !write_file(l_path, g_lean_batch, lb.len)) {
            fprintf(stderr, "FAIL: write batch files\n");
            return false;
        }

        seed_buf_t jb;
        seed_buf_init(&jb, g_tmp_buf, sizeof(g_tmp_buf));
        seed_buf_puts(&jb,
            "import { readFileSync } from 'node:fs';\n"
            "const mask = (1n << 64n) - 1n;\n");
        for (uint32_t i = 0U; i < bcount; ++i) {
            seed_buf_puts(&jb, "const m");
            seed_buf_put_u64(&jb, (uint64_t)i);
            seed_buf_puts(&jb, " = new WebAssembly.Instance(new WebAssembly.Module(readFileSync('");
            seed_buf_puts(&jb, dir);
            seed_buf_puts(&jb, "/p_");
            seed_buf_put_u64(&jb, (uint64_t)i);
            seed_buf_puts(&jb, ".wasm')), {});\nconsole.log('");
            seed_buf_put_u64(&jb, (uint64_t)i);
            seed_buf_puts(&jb, "=' + (BigInt(m");
            seed_buf_put_u64(&jb, (uint64_t)i);
            seed_buf_puts(&jb, ".exports.fuzz_entry()) & mask).toString());\n");
        }
        if (!write_file(j_path, g_tmp_buf, jb.len)) return false;

        char cmd[1024];
        uint64_t c17_val[FUZZ_BATCH] = {0};
        uint64_t opt_val[FUZZ_BATCH] = {0};
        uint64_t wasm_val[FUZZ_BATCH] = {0};
        uint64_t lean_val[FUZZ_BATCH] = {0};

        snprintf(cmd, sizeof(cmd), "cc -std=c17 -O2 -Wno-unused-function %s -o %s && %s",
                 c_path, c_bin, c_bin);
        if (!run_cmd_capture(cmd, c17_val, bcount)) {
            fprintf(stderr, "FAIL: C17 batch failed at start=%u done=%u\n", start, done);
            return false;
        }
        snprintf(cmd, sizeof(cmd), "cc -std=c17 -O2 -Wno-unused-function %s -o %s && %s",
                 o_path, o_bin, o_bin);
        if (!run_cmd_capture(cmd, opt_val, bcount)) {
            fprintf(stderr, "FAIL: E-Graph C17 batch failed at start=%u done=%u\n", start, done);
            return false;
        }
        snprintf(cmd, sizeof(cmd), "bun %s", j_path);
        if (!run_cmd_capture(cmd, wasm_val, bcount)) {
            fprintf(stderr, "FAIL: WASM batch failed at start=%u done=%u\n", start, done);
            return false;
        }
        snprintf(cmd, sizeof(cmd), "%s --run %s", lean_bin, l_path);
        if (!run_cmd_capture(cmd, lean_val, bcount)) {
            fprintf(stderr, "FAIL: Lean batch failed at start=%u done=%u (%s)\n",
                    start, done, l_path);
            return false;
        }

        for (uint32_t i = 0U; i < bcount; ++i) {
            uint32_t id = start + done + i;
            if (c17_val[i] != opt_val[i] || c17_val[i] != wasm_val[i] ||
                c17_val[i] != lean_val[i]) {
                fprintf(stderr,
                        "DIVERGENCE id=%u fam=%u c17=0x%016llx egraph=0x%016llx "
                        "wasm=0x%016llx lean=0x%016llx\n",
                        id, id % 6U,
                        (unsigned long long)c17_val[i],
                        (unsigned long long)opt_val[i],
                        (unsigned long long)wasm_val[i],
                        (unsigned long long)lean_val[i]);
                save_repro(id, g_batch_src[i], g_batch_len[i]);
                return false;
            }
        }
        done += bcount;
    }

    if (do_spot && spot_count > 0U) {
        char acmd[4096];
        seed_buf_t ab;
        seed_buf_init(&ab, acmd, sizeof(acmd));
        seed_buf_puts(&ab, auditor_bin);
        seed_buf_puts(&ab, " wasm");
        for (uint32_t i = 0U; i < spot_count; ++i) {
            seed_buf_putc(&ab, ' ');
            seed_buf_puts(&ab, spot_paths[i]);
        }
        seed_buf_puts(&ab, " --ring0 --no-path-leaks --strict >/dev/null");
        int arc = system(acmd);
        if (arc == -1 || !WIFEXITED(arc) || WEXITSTATUS(arc) != 0) {
            fprintf(stderr, "FAIL: auditor wasm --ring0 spot-check failed\n");
            return false;
        }
    }

    char rmcmd[256];
    snprintf(rmcmd, sizeof(rmcmd), "rm -rf %s", dir);
    (void)system(rmcmd);

    *out_spot = spot_count;
    return true;
}

static bool run_phase2_range(uint32_t start, uint32_t count,
                             uint32_t *out_ep, uint32_t *out_wp) {
    uint32_t tot_ep = 0U, tot_wp = 0U;
    for (uint32_t ti = start; ti < start + count; ++ti) {
        size_t tlen = gen_tv_program(ti, g_src, sizeof(g_src));
        if (tlen == 0U) {
            fprintf(stderr, "FAIL: gen_tv_program overflow ti=%u\n", ti);
            return false;
        }
        if (!seed_parse_source(&g_u, g_src, tlen) || g_u.diag_count != 0U ||
            !seed_air_check_and_erase(&g_u) || g_u.diag_count != 0U) {
            fprintf(stderr, "FAIL: tv parse/air ti=%u fam=%u\n", ti, ti % 5U);
            save_repro(10000U + ti, g_src, tlen);
            return false;
        }
        g_u_opt = g_u;
        if (!seed_egraph_optimize(&g_u_opt, 8U, NULL, NULL)) {
            fprintf(stderr, "FAIL: tv egraph_optimize ti=%u\n", ti);
            save_repro(10000U + ti, g_src, tlen);
            return false;
        }
        uint32_t ep = 0U, es = 0U, er = 0U;
        (void)seed_smt_verify_egraph_equiv(&g_u, &g_u_opt, &ep, &es, &er);
        if (er > 0U || ep < 1U) {
            fprintf(stderr, "FAIL: smt_tv_egraph ti=%u fam=%u proved=%u skip=%u refuted=%u\n",
                    ti, ti % 5U, ep, es, er);
            save_repro(10000U + ti, g_src, tlen);
            return false;
        }
        tot_ep += ep;

        uint32_t wp = 0U, ws = 0U, wr = 0U;
        (void)seed_smt_verify_wasm_equiv(&g_u, &wp, &ws, &wr);
        if (wr > 0U || ((ti % 5U) != 4U && (ti % 5U) != 3U && wp < 1U)) {
            fprintf(stderr, "FAIL: smt_tv_wasm ti=%u fam=%u proved=%u skip=%u refuted=%u\n",
                    ti, ti % 5U, wp, ws, wr);
            save_repro(10000U + ti, g_src, tlen);
            return false;
        }
        tot_wp += wp;
    }
    *out_ep = tot_ep;
    *out_wp = tot_wp;
    return true;
}

int main(int argc, char **argv) {
    uint32_t total = 1200U;
    uint32_t tv_count = 100U;
    if (argc >= 2) {
        long n = strtol(argv[1], NULL, 10);
        if (n > 0 && n <= 100000) total = (uint32_t)n;
    }
    if (argc >= 3) {
        long t = strtol(argv[2], NULL, 10);
        if (t >= 0 && t <= 10000) tv_count = (uint32_t)t;
    }
    char lean_buf[512];
    const char *lean_bin = getenv("LEAN");
    if (!lean_bin || lean_bin[0] == '\0') {
        const char *home = getenv("HOME");
        lean_bin = "lean";
        if (home && home[0] != '\0') {
            int ln = snprintf(lean_buf, sizeof(lean_buf), "%s/.elan/bin/lean", home);
            if (ln > 0 && (size_t)ln < sizeof(lean_buf) && access(lean_buf, X_OK) == 0) {
                lean_bin = lean_buf;
            }
        }
    }
    const char *auditor_bin = getenv("AUDITOR");
    if (!auditor_bin || auditor_bin[0] == '\0') {
        auditor_bin = "../nature/Auditor/build/auditor";
    }

    uint32_t wasm_spot_checked = 0U;
    uint32_t tot_ep = 0U, tot_wp = 0U;

    /* Phase 1: 4-backend differential fuzzing (4 parallel workers when total >= 200) */
    if (total >= 200U) {
        const uint32_t nw = 4U;
        pid_t pids[4];
        int fds[4][2];
        uint32_t chunk = total / nw;
        fflush(stdout);
        fflush(stderr);
        for (uint32_t w = 0U; w < nw; ++w) {
            if (pipe(fds[w]) != 0) {
                fprintf(stderr, "FAIL: pipe failed\n");
                return 1;
            }
            uint32_t w_start = w * chunk;
            uint32_t w_count = (w + 1U == nw) ? (total - w_start) : chunk;
            pid_t pid = fork();
            if (pid < 0) {
                fprintf(stderr, "FAIL: fork failed\n");
                return 1;
            }
            if (pid == 0) {
                close(fds[w][0]);
                uint32_t sp = 0U;
                bool ok = run_phase1_range(w_start, w_count, lean_bin, auditor_bin,
                                           (w == 0U), &sp);
                if (ok) {
                    fuzz_res_t r = {sp, 0U};
                    ssize_t wr = write(fds[w][1], &r, sizeof(r));
                    (void)wr;
                }
                close(fds[w][1]);
                _exit(ok ? 0 : 1);
            }
            close(fds[w][1]);
            pids[w] = pid;
        }
        bool p1_ok = true;
        for (uint32_t w = 0U; w < nw; ++w) {
            int st = 0;
            (void)waitpid(pids[w], &st, 0);
            fuzz_res_t r = {0U, 0U};
            ssize_t rd = read(fds[w][0], &r, sizeof(r));
            close(fds[w][0]);
            if (!WIFEXITED(st) || WEXITSTATUS(st) != 0 || rd != (ssize_t)sizeof(r)) {
                p1_ok = false;
            } else {
                wasm_spot_checked += r.a;
            }
        }
        if (!p1_ok) return 1;
    } else {
        if (!run_phase1_range(0U, total, lean_bin, auditor_bin, true, &wasm_spot_checked)) {
            return 1;
        }
    }

    /* Phase 2: Parameterized SMT QF_BV Translation Validation (4 parallel workers when >= 16) */
    if (tv_count >= 16U) {
        const uint32_t nw = 4U;
        pid_t pids[4];
        int fds[4][2];
        uint32_t chunk = tv_count / nw;
        fflush(stdout);
        fflush(stderr);
        for (uint32_t w = 0U; w < nw; ++w) {
            if (pipe(fds[w]) != 0) {
                fprintf(stderr, "FAIL: pipe failed\n");
                return 1;
            }
            uint32_t w_start = w * chunk;
            uint32_t w_count = (w + 1U == nw) ? (tv_count - w_start) : chunk;
            pid_t pid = fork();
            if (pid < 0) {
                fprintf(stderr, "FAIL: fork failed\n");
                return 1;
            }
            if (pid == 0) {
                close(fds[w][0]);
                uint32_t ep = 0U, wp = 0U;
                bool ok = run_phase2_range(w_start, w_count, &ep, &wp);
                if (ok) {
                    fuzz_res_t r = {ep, wp};
                    ssize_t wr = write(fds[w][1], &r, sizeof(r));
                    (void)wr;
                }
                close(fds[w][1]);
                _exit(ok ? 0 : 1);
            }
            close(fds[w][1]);
            pids[w] = pid;
        }
        bool p2_ok = true;
        for (uint32_t w = 0U; w < nw; ++w) {
            int st = 0;
            (void)waitpid(pids[w], &st, 0);
            fuzz_res_t r = {0U, 0U};
            ssize_t rd = read(fds[w][0], &r, sizeof(r));
            close(fds[w][0]);
            if (!WIFEXITED(st) || WEXITSTATUS(st) != 0 || rd != (ssize_t)sizeof(r)) {
                p2_ok = false;
            } else {
                tot_ep += r.a;
                tot_wp += r.b;
            }
        }
        if (!p2_ok) return 1;
    } else if (tv_count > 0U) {
        if (!run_phase2_range(0U, tv_count, &tot_ep, &tot_wp)) {
            return 1;
        }
    }

    printf("DIFF_FUZZ_PASS programs=%u/%u backends=4(c17,egraph,wasm,lean) "
           "wasm_ring0_audited=%u smt_tv_egraph=%u smt_tv_wasm=%u divergences=0\n",
           total, total, wasm_spot_checked, tot_ep, tot_wp);
    return 0;
}
