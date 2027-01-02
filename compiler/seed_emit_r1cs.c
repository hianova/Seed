/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

#include "seed_common.h"

/* ============================================================================
 * SEED_EMIT_R1CS — SDAG -> Bidirectional-Equivalent R1CS Projection (Zero-Heap)
 * ============================================================================
 * Lowers pure scalar Seed SDAG functions into an explicit Rank-1 Constraint
 * System (R1CS) over the exact 64-bit ring Z_{2^64}:
 *   - Every constraint has explicit form: (A * w) * (B * w) = (C * w) (mod 2^64)
 *   - Wire w0 is constant 1; w1..wK are function input parameters.
 *   - Booleanity:  b * (b - 1) = 0  (in Z_{2^64}, gcd(b, b-1)=1 => b in {0,1})
 *   - Bit-AND:     a * b = c
 *   - Bit-OR:      a * b = a + b - c
 *   - Bit-XOR:     2 * a * b = a + b - c
 *   - Bit-NOT:     (1 - a) * 1 = c
 *   - SELECT:      s * (t - f) = out - f   (exact for all 64-bit t, f)
 *   - Ring ops:    ADD/SUB/NEG/MUL/SHL-const exact mod 2^64
 *   - Bitwise/Cmp/POPCNT/SHR/ROTL/ROTR: cached unique 64-bit decomposition
 *
 * `seed_r1cs_verify_equiv` builds self-contained QF_BV SMT-LIB2 proofs via z3:
 *   1. Soundness    (zero under-constrained): UNSAT(R1CS_sat(w) && w_out != SDAG(w_in))
 *   2. Completeness (zero over-constrained):  UNSAT(!R1CS_sat(wit(w_in)))
 * ============================================================================ */

#define R1CS_MAX_VARS       (8192U)
#define R1CS_MAX_CONS       (16384U)
#define R1CS_MAX_TERMS      (131072U)
#define R1CS_MAX_LOCALS     (96U)
#define R1CS_MAX_CALL_DEP   (16U)
#define R1CS_MAX_AST_DEP    (160U)
#define R1CS_SMT_BUF_CAP    (1048576U)
#define R1CS_POOL_CAP       (64U)
#define R1CS_NO_WIRE        UINT32_C(0xFFFFFFFF)

typedef struct {
    uint32_t wire;
    uint64_t coeff;
} r1cs_term_t;

typedef struct {
    uint32_t a_off;
    uint32_t a_len;
    uint32_t b_off;
    uint32_t b_len;
    uint32_t c_off;
    uint32_t c_len;
} r1cs_con_t;

typedef enum {
    RW_ONE = 0,
    RW_CONST,
    RW_PARAM,
    RW_BIT,
    RW_ADD,
    RW_SUB,
    RW_MUL,
    RW_AND,
    RW_OR,
    RW_XOR,
    RW_NOT_BIT,
    RW_SHL_C,
    RW_SHR_C,
    RW_ROTL_C,
    RW_ROTR_C,
    RW_POPCNT,
    RW_SELECT,
    RW_EQZ,
    RW_ULT,
    RW_SLT,
    RW_IS_NZ,
    RW_LIN_PACK_SHR,
    RW_SUM_BITS
} r1cs_wit_op_t;

typedef struct {
    uint8_t op;
    uint8_t is_bool;
    uint8_t is_const;
    uint8_t pad;
    uint32_t a;
    uint32_t b;
    uint32_t c;
    uint64_t val;
} r1cs_var_t;

typedef struct {
    bool overflow;
    uint32_t var_count;
    uint32_t con_count;
    uint32_t term_count;
    uint32_t param_count;
    uint32_t out_wire;
    uint32_t decomp_base[R1CS_MAX_VARS]; /* 0 means not decomposed; else base + i */
    uint8_t has_bits[R1CS_MAX_VARS];
    r1cs_var_t vars[R1CS_MAX_VARS];
    r1cs_con_t cons[R1CS_MAX_CONS];
    r1cs_term_t terms[R1CS_MAX_TERMS];
    uint32_t locals_pool[R1CS_POOL_CAP][R1CS_MAX_LOCALS];
    uint32_t pool_top;
} r1cs_sys_t;

static r1cs_sys_t g_r1cs;
static uint32_t g_r1cs_bits[R1CS_MAX_VARS][64];
static char g_r1cs_smt_buf[R1CS_SMT_BUF_CAP];
static char g_r1cs_aux_buf[R1CS_SMT_BUF_CAP];

/* --- Independent QF_BV SDAG Encoder State (for seed_r1cs_verify_equiv) --- */

typedef struct {
    seed_buf_t sb;
    uint32_t next_id;
    uint32_t next_bid;
    uint32_t locals_pool[R1CS_POOL_CAP][R1CS_MAX_LOCALS];
    uint32_t pool_top;
} r1cs_smt_t;

static r1cs_smt_t g_rsmt;

/* --- System Helpers --- */

static void r1cs_reset(r1cs_sys_t *sys) {
    sys->overflow = false;
    sys->var_count = 0U;
    sys->con_count = 0U;
    sys->term_count = 0U;
    sys->param_count = 0U;
    sys->out_wire = 0U;
    sys->pool_top = 0U;
    for (uint32_t i = 0U; i < R1CS_MAX_VARS; ++i) {
        sys->decomp_base[i] = 0U;
        sys->has_bits[i] = 0U;
    }
    /* Wire 0 is constant 1 */
    sys->vars[0].op = (uint8_t)RW_ONE;
    sys->vars[0].is_bool = 1U;
    sys->vars[0].is_const = 1U;
    sys->vars[0].pad = 0U;
    sys->vars[0].a = 0U;
    sys->vars[0].b = 0U;
    sys->vars[0].c = 0U;
    sys->vars[0].val = UINT64_C(1);
    sys->var_count = 1U;
}

static uint32_t r1cs_new_var(r1cs_sys_t *sys, uint8_t op, uint8_t is_bool, uint8_t is_const,
                             uint32_t a, uint32_t b, uint32_t c, uint64_t val) {
    if (sys->overflow || sys->var_count >= R1CS_MAX_VARS) {
        sys->overflow = true;
        return 0U;
    }
    uint32_t id = sys->var_count++;
    r1cs_var_t *v = &sys->vars[id];
    v->op = op;
    v->is_bool = is_bool;
    v->is_const = is_const;
    v->pad = 0U;
    v->a = a;
    v->b = b;
    v->c = c;
    v->val = val;
    return id;
}

static void r1cs_push_term(r1cs_sys_t *sys, uint32_t wire, uint64_t coeff) {
    if (coeff == UINT64_C(0) || sys->overflow) {
        return;
    }
    if (sys->term_count >= R1CS_MAX_TERMS) {
        sys->overflow = true;
        return;
    }
    r1cs_term_t *t = &sys->terms[sys->term_count++];
    t->wire = wire;
    t->coeff = coeff;
}

static uint32_t r1cs_begin_con(r1cs_sys_t *sys, r1cs_con_t *out) {
    if (sys->overflow || sys->con_count >= R1CS_MAX_CONS) {
        sys->overflow = true;
        return R1CS_NO_WIRE;
    }
    out->a_off = sys->term_count;
    out->a_len = 0U;
    out->b_off = 0U;
    out->b_len = 0U;
    out->c_off = 0U;
    out->c_len = 0U;
    return sys->con_count++;
}

static void r1cs_mark_b(r1cs_sys_t *sys, r1cs_con_t *con) {
    if (!sys->overflow) {
        con->a_len = sys->term_count - con->a_off;
        con->b_off = sys->term_count;
    }
}

static void r1cs_mark_c(r1cs_sys_t *sys, r1cs_con_t *con) {
    if (!sys->overflow) {
        con->b_len = sys->term_count - con->b_off;
        con->c_off = sys->term_count;
    }
}

static void r1cs_finish_con(r1cs_sys_t *sys, uint32_t idx, r1cs_con_t *con) {
    if (!sys->overflow && idx < R1CS_MAX_CONS) {
        con->c_len = sys->term_count - con->c_off;
        sys->cons[idx] = *con;
    }
}

static void r1cs_con_bool(r1cs_sys_t *sys, uint32_t b) {
    r1cs_con_t c;
    uint32_t idx = r1cs_begin_con(sys, &c);
    if (idx == R1CS_NO_WIRE) return;
    r1cs_push_term(sys, b, UINT64_C(1));
    r1cs_mark_b(sys, &c);
    r1cs_push_term(sys, b, UINT64_C(1));
    r1cs_push_term(sys, 0U, UINT64_C(0) - UINT64_C(1));
    r1cs_mark_c(sys, &c);
    r1cs_finish_con(sys, idx, &c);
}

static void r1cs_con_mul(r1cs_sys_t *sys, uint32_t a, uint32_t b, uint32_t out) {
    r1cs_con_t c;
    uint32_t idx = r1cs_begin_con(sys, &c);
    if (idx == R1CS_NO_WIRE) return;
    r1cs_push_term(sys, a, UINT64_C(1));
    r1cs_mark_b(sys, &c);
    r1cs_push_term(sys, b, UINT64_C(1));
    r1cs_mark_c(sys, &c);
    r1cs_push_term(sys, out, UINT64_C(1));
    r1cs_finish_con(sys, idx, &c);
}

static void r1cs_con_lin_eq(r1cs_sys_t *sys, uint32_t out,
                            uint32_t a, uint64_t ca, uint32_t b, uint64_t cb) {
    r1cs_con_t c;
    uint32_t idx = r1cs_begin_con(sys, &c);
    if (idx == R1CS_NO_WIRE) return;
    r1cs_push_term(sys, a, ca);
    if (cb != UINT64_C(0)) {
        r1cs_push_term(sys, b, cb);
    }
    r1cs_mark_b(sys, &c);
    r1cs_push_term(sys, 0U, UINT64_C(1));
    r1cs_mark_c(sys, &c);
    r1cs_push_term(sys, out, UINT64_C(1));
    r1cs_finish_con(sys, idx, &c);
}

static void r1cs_con_select(r1cs_sys_t *sys, uint32_t s, uint32_t t, uint32_t f, uint32_t out) {
    /* s * (t - f) = out - f  (mod 2^64) */
    r1cs_con_t c;
    uint32_t idx = r1cs_begin_con(sys, &c);
    if (idx == R1CS_NO_WIRE) return;
    r1cs_push_term(sys, s, UINT64_C(1));
    r1cs_mark_b(sys, &c);
    r1cs_push_term(sys, t, UINT64_C(1));
    r1cs_push_term(sys, f, UINT64_C(0) - UINT64_C(1));
    r1cs_mark_c(sys, &c);
    r1cs_push_term(sys, out, UINT64_C(1));
    r1cs_push_term(sys, f, UINT64_C(0) - UINT64_C(1));
    r1cs_finish_con(sys, idx, &c);
}

static void r1cs_con_or(r1cs_sys_t *sys, uint32_t a, uint32_t b, uint32_t out) {
    /* a * b = a + b - out */
    r1cs_con_t c;
    uint32_t idx = r1cs_begin_con(sys, &c);
    if (idx == R1CS_NO_WIRE) return;
    r1cs_push_term(sys, a, UINT64_C(1));
    r1cs_mark_b(sys, &c);
    r1cs_push_term(sys, b, UINT64_C(1));
    r1cs_mark_c(sys, &c);
    r1cs_push_term(sys, a, UINT64_C(1));
    r1cs_push_term(sys, b, UINT64_C(1));
    r1cs_push_term(sys, out, UINT64_C(0) - UINT64_C(1));
    r1cs_finish_con(sys, idx, &c);
}

static void r1cs_con_xor(r1cs_sys_t *sys, uint32_t a, uint32_t b, uint32_t out) {
    /* 2 * a * b = a + b - out */
    r1cs_con_t c;
    uint32_t idx = r1cs_begin_con(sys, &c);
    if (idx == R1CS_NO_WIRE) return;
    r1cs_push_term(sys, a, UINT64_C(2));
    r1cs_mark_b(sys, &c);
    r1cs_push_term(sys, b, UINT64_C(1));
    r1cs_mark_c(sys, &c);
    r1cs_push_term(sys, a, UINT64_C(1));
    r1cs_push_term(sys, b, UINT64_C(1));
    r1cs_push_term(sys, out, UINT64_C(0) - UINT64_C(1));
    r1cs_finish_con(sys, idx, &c);
}

/* --- Smart Gate Builders (constant folding + exact R1CS constraints) --- */

static uint32_t r1cs_const(r1cs_sys_t *sys, uint64_t val) {
    if (val == UINT64_C(1)) {
        return 0U;
    }
    /* Reuse existing constant wire when already emitted */
    for (uint32_t i = 1U; i < sys->var_count; ++i) {
        if (sys->vars[i].op == (uint8_t)RW_CONST && sys->vars[i].val == val) {
            return i;
        }
    }
    uint8_t is_b = (val == UINT64_C(0)) ? 1U : 0U;
    uint32_t w = r1cs_new_var(sys, (uint8_t)RW_CONST, is_b, 1U, 0U, 0U, 0U, val);
    r1cs_con_lin_eq(sys, w, 0U, val, 0U, UINT64_C(0));
    return w;
}

static uint32_t r1cs_add(r1cs_sys_t *sys, uint32_t a, uint32_t b) {
    if (sys->vars[a].is_const && sys->vars[b].is_const) {
        return r1cs_const(sys, sys->vars[a].val + sys->vars[b].val);
    }
    if (sys->vars[a].is_const && sys->vars[a].val == UINT64_C(0)) return b;
    if (sys->vars[b].is_const && sys->vars[b].val == UINT64_C(0)) return a;
    uint32_t w = r1cs_new_var(sys, (uint8_t)RW_ADD, 0U, 0U, a, b, 0U, UINT64_C(0));
    r1cs_con_lin_eq(sys, w, a, UINT64_C(1), b, UINT64_C(1));
    return w;
}

static uint32_t r1cs_sub(r1cs_sys_t *sys, uint32_t a, uint32_t b) {
    if (sys->vars[a].is_const && sys->vars[b].is_const) {
        return r1cs_const(sys, sys->vars[a].val - sys->vars[b].val);
    }
    if (sys->vars[b].is_const && sys->vars[b].val == UINT64_C(0)) return a;
    if (a == b) return r1cs_const(sys, UINT64_C(0));
    uint32_t w = r1cs_new_var(sys, (uint8_t)RW_SUB, 0U, 0U, a, b, 0U, UINT64_C(0));
    r1cs_con_lin_eq(sys, w, a, UINT64_C(1), b, UINT64_C(0) - UINT64_C(1));
    return w;
}

static uint32_t r1cs_neg(r1cs_sys_t *sys, uint32_t a) {
    return r1cs_sub(sys, r1cs_const(sys, UINT64_C(0)), a);
}

static uint32_t r1cs_mul(r1cs_sys_t *sys, uint32_t a, uint32_t b) {
    if (sys->vars[a].is_const && sys->vars[b].is_const) {
        return r1cs_const(sys, sys->vars[a].val * sys->vars[b].val);
    }
    if (sys->vars[a].is_const && sys->vars[a].val == UINT64_C(0)) return r1cs_const(sys, 0U);
    if (sys->vars[b].is_const && sys->vars[b].val == UINT64_C(0)) return r1cs_const(sys, 0U);
    if (sys->vars[a].is_const && sys->vars[a].val == UINT64_C(1)) return b;
    if (sys->vars[b].is_const && sys->vars[b].val == UINT64_C(1)) return a;
    uint8_t both_b = (sys->vars[a].is_bool && sys->vars[b].is_bool) ? 1U : 0U;
    uint32_t w = r1cs_new_var(sys, (uint8_t)RW_MUL, both_b, 0U, a, b, 0U, UINT64_C(0));
    r1cs_con_mul(sys, a, b, w);
    return w;
}

static uint32_t r1cs_not_bit(r1cs_sys_t *sys, uint32_t b) {
    if (sys->vars[b].is_const) {
        return r1cs_const(sys, (sys->vars[b].val == UINT64_C(0)) ? UINT64_C(1) : UINT64_C(0));
    }
    uint32_t w = r1cs_new_var(sys, (uint8_t)RW_NOT_BIT, 1U, 0U, b, 0U, 0U, UINT64_C(0));
    r1cs_con_lin_eq(sys, w, 0U, UINT64_C(1), b, UINT64_C(0) - UINT64_C(1));
    return w;
}

static uint32_t r1cs_and_bit(r1cs_sys_t *sys, uint32_t a, uint32_t b) {
    if (sys->vars[a].is_const && sys->vars[b].is_const) {
        return r1cs_const(sys, (sys->vars[a].val & sys->vars[b].val) & UINT64_C(1));
    }
    if (sys->vars[a].is_const) return (sys->vars[a].val & 1U) ? b : r1cs_const(sys, 0U);
    if (sys->vars[b].is_const) return (sys->vars[b].val & 1U) ? a : r1cs_const(sys, 0U);
    if (a == b) return a;
    uint32_t w = r1cs_new_var(sys, (uint8_t)RW_AND, 1U, 0U, a, b, 0U, UINT64_C(0));
    r1cs_con_mul(sys, a, b, w);
    return w;
}

static uint32_t r1cs_or_bit(r1cs_sys_t *sys, uint32_t a, uint32_t b) {
    if (sys->vars[a].is_const && sys->vars[b].is_const) {
        return r1cs_const(sys, (sys->vars[a].val | sys->vars[b].val) & UINT64_C(1));
    }
    if (sys->vars[a].is_const) return (sys->vars[a].val & 1U) ? r1cs_const(sys, 1U) : b;
    if (sys->vars[b].is_const) return (sys->vars[b].val & 1U) ? r1cs_const(sys, 1U) : a;
    if (a == b) return a;
    uint32_t w = r1cs_new_var(sys, (uint8_t)RW_OR, 1U, 0U, a, b, 0U, UINT64_C(0));
    r1cs_con_or(sys, a, b, w);
    return w;
}

static uint32_t r1cs_xor_bit(r1cs_sys_t *sys, uint32_t a, uint32_t b) {
    if (sys->vars[a].is_const && sys->vars[b].is_const) {
        return r1cs_const(sys, (sys->vars[a].val ^ sys->vars[b].val) & UINT64_C(1));
    }
    if (sys->vars[a].is_const) return (sys->vars[a].val & 1U) ? r1cs_not_bit(sys, b) : b;
    if (sys->vars[b].is_const) return (sys->vars[b].val & 1U) ? r1cs_not_bit(sys, a) : a;
    if (a == b) return r1cs_const(sys, 0U);
    uint32_t w = r1cs_new_var(sys, (uint8_t)RW_XOR, 1U, 0U, a, b, 0U, UINT64_C(0));
    r1cs_con_xor(sys, a, b, w);
    return w;
}

static uint32_t r1cs_select_raw(r1cs_sys_t *sys, uint32_t s, uint32_t t, uint32_t f) {
    if (t == f) return t;
    if (sys->vars[s].is_const) {
        return (sys->vars[s].val != UINT64_C(0)) ? t : f;
    }
    uint8_t is_b = (sys->vars[t].is_bool && sys->vars[f].is_bool) ? 1U : 0U;
    uint32_t w = r1cs_new_var(sys, (uint8_t)RW_SELECT, is_b, 0U, s, t, f, UINT64_C(0));
    r1cs_con_select(sys, s, t, f, w);
    return w;
}

/* Cached exact 64-bit decomposition: emits b_i*(b_i-1)=0 and sum(2^i*b_i)=x */
static uint32_t r1cs_decompose(r1cs_sys_t *sys, uint32_t x, uint32_t bits_out[64]) {
    if (sys->vars[x].is_const) {
        uint64_t v = sys->vars[x].val;
        for (uint32_t i = 0U; i < 64U; ++i) {
            bits_out[i] = r1cs_const(sys, (v >> i) & UINT64_C(1));
        }
        return 0U;
    }
    if (sys->vars[x].is_bool) {
        uint32_t z = r1cs_const(sys, UINT64_C(0));
        bits_out[0] = x;
        for (uint32_t i = 1U; i < 64U; ++i) {
            bits_out[i] = z;
        }
        return 0U;
    }
    if (sys->has_bits[x] != 0U) {
        for (uint32_t i = 0U; i < 64U; ++i) {
            bits_out[i] = g_r1cs_bits[x][i];
        }
        return sys->decomp_base[x];
    }
    if (sys->decomp_base[x] != 0U) {
        uint32_t base = sys->decomp_base[x];
        for (uint32_t i = 0U; i < 64U; ++i) {
            bits_out[i] = base + i;
            g_r1cs_bits[x][i] = base + i;
        }
        sys->has_bits[x] = 1U;
        return base;
    }
    uint32_t base = sys->var_count;
    for (uint32_t i = 0U; i < 64U; ++i) {
        uint32_t bw = r1cs_new_var(sys, (uint8_t)RW_BIT, 1U, 0U, x, i, 0U, UINT64_C(0));
        r1cs_con_bool(sys, bw);
        bits_out[i] = bw;
        g_r1cs_bits[x][i] = bw;
    }
    /* Reconstruction: (sum_{i=0}^{63} 2^i * b_i) * 1 = x */
    r1cs_con_t c;
    uint32_t idx = r1cs_begin_con(sys, &c);
    if (idx != R1CS_NO_WIRE) {
        for (uint32_t i = 0U; i < 64U; ++i) {
            r1cs_push_term(sys, bits_out[i], UINT64_C(1) << i);
        }
        r1cs_mark_b(sys, &c);
        r1cs_push_term(sys, 0U, UINT64_C(1));
        r1cs_mark_c(sys, &c);
        r1cs_push_term(sys, x, UINT64_C(1));
        r1cs_finish_con(sys, idx, &c);
    }
    sys->decomp_base[x] = base;
    sys->has_bits[x] = 1U;
    return base;
}

static uint32_t r1cs_pack_bits(r1cs_sys_t *sys, const uint32_t bits[64], uint8_t wit_op,
                               uint32_t wa, uint32_t wb) {
    bool all_const = true;
    uint64_t cv = UINT64_C(0);
    for (uint32_t i = 0U; i < 64U; ++i) {
        if (!sys->vars[bits[i]].is_const) {
            all_const = false;
            break;
        }
        cv |= ((sys->vars[bits[i]].val & UINT64_C(1)) << i);
    }
    if (all_const) {
        return r1cs_const(sys, cv);
    }
    bool upper_zero = true;
    for (uint32_t i = 1U; i < 64U; ++i) {
        if (!(sys->vars[bits[i]].is_const && sys->vars[bits[i]].val == UINT64_C(0))) {
            upper_zero = false;
            break;
        }
    }
    if (upper_zero) {
        return bits[0];
    }
    uint32_t w = r1cs_new_var(sys, wit_op, 0U, 0U, wa, wb, 0U, UINT64_C(0));
    r1cs_con_t c;
    uint32_t idx = r1cs_begin_con(sys, &c);
    if (idx != R1CS_NO_WIRE) {
        for (uint32_t i = 0U; i < 64U; ++i) {
            if (!(sys->vars[bits[i]].is_const && sys->vars[bits[i]].val == UINT64_C(0))) {
                r1cs_push_term(sys, bits[i], UINT64_C(1) << i);
            }
        }
        r1cs_mark_b(sys, &c);
        r1cs_push_term(sys, 0U, UINT64_C(1));
        r1cs_mark_c(sys, &c);
        r1cs_push_term(sys, w, UINT64_C(1));
        r1cs_finish_con(sys, idx, &c);
    }
    if (w < R1CS_MAX_VARS) {
        for (uint32_t i = 0U; i < 64U; ++i) {
            g_r1cs_bits[w][i] = bits[i];
        }
        sys->has_bits[w] = 1U;
    }
    return w;
}

static uint32_t r1cs_get_bit(r1cs_sys_t *sys, uint32_t x, uint32_t idx) {
    /* Return exact bit `idx` of `x` without needlessly emitting XOR/AND gates for upper bits */
    if (idx >= 64U) return r1cs_const(sys, UINT64_C(0));
    if (sys->vars[x].is_const) {
        return r1cs_const(sys, (sys->vars[x].val >> idx) & UINT64_C(1));
    }
    if (sys->vars[x].is_bool) {
        return (idx == 0U) ? x : r1cs_const(sys, UINT64_C(0));
    }
    if (sys->has_bits[x] != 0U) {
        return g_r1cs_bits[x][idx];
    }
    if (sys->decomp_base[x] != 0U) {
        return sys->decomp_base[x] + idx;
    }
    if (sys->vars[x].op == (uint8_t)RW_XOR || sys->vars[x].op == (uint8_t)RW_AND ||
        sys->vars[x].op == (uint8_t)RW_OR) {
        uint32_t ba = r1cs_get_bit(sys, sys->vars[x].a, idx);
        uint32_t bb = r1cs_get_bit(sys, sys->vars[x].b, idx);
        if (sys->vars[x].op == (uint8_t)RW_XOR) return r1cs_xor_bit(sys, ba, bb);
        if (sys->vars[x].op == (uint8_t)RW_AND) return r1cs_and_bit(sys, ba, bb);
        return r1cs_or_bit(sys, ba, bb);
    }
    uint32_t bx[64];
    (void)r1cs_decompose(sys, x, bx);
    return bx[idx];
}

static uint32_t r1cs_bitwise(r1cs_sys_t *sys, seed_op_t op, uint32_t a, uint32_t b) {
    if (sys->vars[a].is_const && sys->vars[b].is_const) {
        uint64_t va = sys->vars[a].val;
        uint64_t vb = sys->vars[b].val;
        if (op == SEED_OP_BAND) return r1cs_const(sys, va & vb);
        if (op == SEED_OP_BOR) return r1cs_const(sys, va | vb);
        return r1cs_const(sys, va ^ vb);
    }
    /* Fast path for boolean operands */
    if (sys->vars[a].is_bool && sys->vars[b].is_bool) {
        if (op == SEED_OP_BAND) return r1cs_and_bit(sys, a, b);
        if (op == SEED_OP_BOR) return r1cs_or_bit(sys, a, b);
        return r1cs_xor_bit(sys, a, b);
    }
    /* Fast path for `x & mask` where mask is a low-bit constant (e.g., 1, 0x3F, 0xFF) */
    if (op == SEED_OP_BAND && (sys->vars[b].is_const || sys->vars[a].is_const)) {
        uint32_t x = sys->vars[b].is_const ? a : b;
        uint64_t m = sys->vars[b].is_const ? sys->vars[b].val : sys->vars[a].val;
        if (m == UINT64_C(0)) return r1cs_const(sys, UINT64_C(0));
        if (m == UINT64_C(0xFFFFFFFFFFFFFFFF)) return x;
        if (m == UINT64_C(1)) return r1cs_get_bit(sys, x, 0U);
        uint32_t bc[64];
        uint32_t z = r1cs_const(sys, UINT64_C(0));
        for (uint32_t i = 0U; i < 64U; ++i) {
            bc[i] = (((m >> i) & UINT64_C(1)) != UINT64_C(0)) ? r1cs_get_bit(sys, x, i) : z;
        }
        return r1cs_pack_bits(sys, bc, (uint8_t)RW_AND, a, b);
    }
    uint32_t ba[64], bb[64], bc[64];
    (void)r1cs_decompose(sys, a, ba);
    (void)r1cs_decompose(sys, b, bb);
    uint8_t wop = (uint8_t)RW_XOR;
    if (op == SEED_OP_BAND) wop = (uint8_t)RW_AND;
    else if (op == SEED_OP_BOR) wop = (uint8_t)RW_OR;
    for (uint32_t i = 0U; i < 64U; ++i) {
        if (op == SEED_OP_BAND) bc[i] = r1cs_and_bit(sys, ba[i], bb[i]);
        else if (op == SEED_OP_BOR) bc[i] = r1cs_or_bit(sys, ba[i], bb[i]);
        else bc[i] = r1cs_xor_bit(sys, ba[i], bb[i]);
    }
    return r1cs_pack_bits(sys, bc, wop, a, b);
}

static uint32_t r1cs_bnot(r1cs_sys_t *sys, uint32_t a) {
    if (sys->vars[a].is_const) {
        return r1cs_const(sys, ~sys->vars[a].val);
    }
    /* In Z_{2^64}, ~a = (2^64 - 1) - a = -1 - a (single linear constraint!) */
    return r1cs_sub(sys, r1cs_const(sys, UINT64_C(0xFFFFFFFFFFFFFFFF)), a);
}

static uint32_t r1cs_shl_const(r1cs_sys_t *sys, uint32_t a, uint64_t k_raw) {
    uint32_t k = (uint32_t)(k_raw & UINT64_C(63));
    if (k == 0U) return a;
    if (sys->vars[a].is_const) return r1cs_const(sys, sys->vars[a].val << k);
    uint32_t w = r1cs_new_var(sys, (uint8_t)RW_SHL_C, 0U, 0U, a, k, 0U, UINT64_C(0));
    r1cs_con_lin_eq(sys, w, a, UINT64_C(1) << k, 0U, UINT64_C(0));
    return w;
}

static uint32_t r1cs_shr_const(r1cs_sys_t *sys, uint32_t a, uint64_t k_raw) {
    uint32_t k = (uint32_t)(k_raw & UINT64_C(63));
    if (k == 0U) return a;
    if (sys->vars[a].is_const) return r1cs_const(sys, sys->vars[a].val >> k);
    uint32_t ba[64], bc[64];
    (void)r1cs_decompose(sys, a, ba);
    uint32_t z = r1cs_const(sys, UINT64_C(0));
    for (uint32_t i = 0U; i < 64U; ++i) {
        bc[i] = (i + k < 64U) ? ba[i + k] : z;
    }
    return r1cs_pack_bits(sys, bc, (uint8_t)RW_SHR_C, a, k);
}

static uint32_t r1cs_rotl_const(r1cs_sys_t *sys, uint32_t a, uint64_t k_raw) {
    uint32_t k = (uint32_t)(k_raw & UINT64_C(63));
    if (k == 0U) return a;
    if (sys->vars[a].is_const) {
        uint64_t v = sys->vars[a].val;
        return r1cs_const(sys, (v << k) | (v >> (64U - k)));
    }
    uint32_t ba[64], bc[64];
    (void)r1cs_decompose(sys, a, ba);
    for (uint32_t i = 0U; i < 64U; ++i) {
        bc[i] = ba[(i + 64U - k) & 63U];
    }
    return r1cs_pack_bits(sys, bc, (uint8_t)RW_ROTL_C, a, k);
}

static uint32_t r1cs_rotr_const(r1cs_sys_t *sys, uint32_t a, uint64_t k_raw) {
    uint32_t k = (uint32_t)(k_raw & UINT64_C(63));
    if (k == 0U) return a;
    if (sys->vars[a].is_const) {
        uint64_t v = sys->vars[a].val;
        return r1cs_const(sys, (v >> k) | (v << (64U - k)));
    }
    uint32_t ba[64], bc[64];
    (void)r1cs_decompose(sys, a, ba);
    for (uint32_t i = 0U; i < 64U; ++i) {
        bc[i] = ba[(i + k) & 63U];
    }
    return r1cs_pack_bits(sys, bc, (uint8_t)RW_ROTR_C, a, k);
}

static uint32_t r1cs_shl_var(r1cs_sys_t *sys, uint32_t a, uint32_t k) {
    if (sys->vars[k].is_const) {
        return r1cs_shl_const(sys, a, sys->vars[k].val);
    }
    uint32_t bk[64];
    (void)r1cs_decompose(sys, k, bk);
    uint32_t cur = a;
    for (uint32_t stage = 0U; stage < 6U; ++stage) {
        uint32_t sh = 1U << stage;
        uint32_t shifted = r1cs_shl_const(sys, cur, (uint64_t)sh);
        cur = r1cs_select_raw(sys, bk[stage], shifted, cur);
    }
    return cur;
}

static uint32_t r1cs_shr_var(r1cs_sys_t *sys, uint32_t a, uint32_t k) {
    if (sys->vars[k].is_const) {
        return r1cs_shr_const(sys, a, sys->vars[k].val);
    }
    uint32_t ba[64], bk[64];
    (void)r1cs_decompose(sys, a, ba);
    (void)r1cs_decompose(sys, k, bk);
    uint32_t z = r1cs_const(sys, UINT64_C(0));
    uint32_t cur[64];
    for (uint32_t i = 0U; i < 64U; ++i) cur[i] = ba[i];
    for (uint32_t stage = 0U; stage < 6U; ++stage) {
        uint32_t sh = 1U << stage;
        uint32_t nxt[64];
        for (uint32_t i = 0U; i < 64U; ++i) {
            uint32_t src = (i + sh < 64U) ? cur[i + sh] : z;
            nxt[i] = r1cs_select_raw(sys, bk[stage], src, cur[i]);
        }
        for (uint32_t i = 0U; i < 64U; ++i) cur[i] = nxt[i];
    }
    return r1cs_pack_bits(sys, cur, (uint8_t)RW_LIN_PACK_SHR, a, k);
}

static uint32_t r1cs_popcnt(r1cs_sys_t *sys, uint32_t a) {
    if (sys->vars[a].is_const) {
        uint64_t v = sys->vars[a].val;
        uint64_t cnt = UINT64_C(0);
        for (uint32_t i = 0U; i < 64U; ++i) {
            cnt += (v >> i) & UINT64_C(1);
        }
        return r1cs_const(sys, cnt);
    }
    if (sys->vars[a].is_bool) return a;
    uint32_t ba[64];
    (void)r1cs_decompose(sys, a, ba);
    uint32_t w = r1cs_new_var(sys, (uint8_t)RW_POPCNT, 0U, 0U, a, 0U, 0U, UINT64_C(0));
    r1cs_con_t c;
    uint32_t idx = r1cs_begin_con(sys, &c);
    if (idx != R1CS_NO_WIRE) {
        for (uint32_t i = 0U; i < 64U; ++i) {
            r1cs_push_term(sys, ba[i], UINT64_C(1));
        }
        r1cs_mark_b(sys, &c);
        r1cs_push_term(sys, 0U, UINT64_C(1));
        r1cs_mark_c(sys, &c);
        r1cs_push_term(sys, w, UINT64_C(1));
        r1cs_finish_con(sys, idx, &c);
    }
    return w;
}

/* Exact zero test in Z_{2^64}: decompose x -> 64 bits, sum -> [0..64], 7-bit decomp, OR7 */
static uint32_t r1cs_eqz(r1cs_sys_t *sys, uint32_t x) {
    if (sys->vars[x].is_const) {
        return r1cs_const(sys, (sys->vars[x].val == UINT64_C(0)) ? UINT64_C(1) : UINT64_C(0));
    }
    if (sys->vars[x].is_bool) {
        return r1cs_not_bit(sys, x);
    }
    uint32_t bx[64];
    (void)r1cs_decompose(sys, x, bx);
    /* s = sum_{i=0}^{63} bx[i] in [0, 64] */
    uint32_t s = r1cs_new_var(sys, (uint8_t)RW_SUM_BITS, 0U, 0U, x, 0U, 0U, UINT64_C(0));
    r1cs_con_t c;
    uint32_t idx = r1cs_begin_con(sys, &c);
    if (idx != R1CS_NO_WIRE) {
        for (uint32_t i = 0U; i < 64U; ++i) {
            r1cs_push_term(sys, bx[i], UINT64_C(1));
        }
        r1cs_mark_b(sys, &c);
        r1cs_push_term(sys, 0U, UINT64_C(1));
        r1cs_mark_c(sys, &c);
        r1cs_push_term(sys, s, UINT64_C(1));
        r1cs_finish_con(sys, idx, &c);
    }
    /* Decompose s into exactly 7 bits (since 0 <= s <= 64 < 128) */
    uint32_t sb[7];
    for (uint32_t j = 0U; j < 7U; ++j) {
        sb[j] = r1cs_new_var(sys, (uint8_t)RW_BIT, 1U, 0U, s, j, 0U, UINT64_C(0));
        r1cs_con_bool(sys, sb[j]);
    }
    idx = r1cs_begin_con(sys, &c);
    if (idx != R1CS_NO_WIRE) {
        for (uint32_t j = 0U; j < 7U; ++j) {
            r1cs_push_term(sys, sb[j], UINT64_C(1) << j);
        }
        r1cs_mark_b(sys, &c);
        r1cs_push_term(sys, 0U, UINT64_C(1));
        r1cs_mark_c(sys, &c);
        r1cs_push_term(sys, s, UINT64_C(1));
        r1cs_finish_con(sys, idx, &c);
    }
    uint32_t nz = sb[0];
    for (uint32_t j = 1U; j < 7U; ++j) {
        nz = r1cs_or_bit(sys, nz, sb[j]);
    }
    return r1cs_not_bit(sys, nz);
}

static uint32_t r1cs_to_bool(r1cs_sys_t *sys, uint32_t x) {
    if (sys->vars[x].is_bool) return x;
    return r1cs_not_bit(sys, r1cs_eqz(sys, x));
}

static uint32_t r1cs_lt_const(r1cs_sys_t *sys, uint32_t a, uint64_t cb, bool cmp_a_lt_c,
                              bool is_unsigned) {
    /* Exact 64-bit ripple borrow against constant `cb`:
     *   cmp_a_lt_c == true  -> computes (a < cb)
     *   cmp_a_lt_c == false -> computes (cb < a)
     * Uses only 1 constraint per bit instead of 2 (and 0 for leading 0-bits). */
    uint32_t ba[64];
    (void)r1cs_decompose(sys, a, ba);
    if (!is_unsigned) {
        ba[63] = r1cs_not_bit(sys, ba[63]);
        cb ^= UINT64_C(0x8000000000000000);
    }
    uint32_t borrow = r1cs_const(sys, UINT64_C(0));
    for (uint32_t i = 0U; i < 64U; ++i) {
        uint64_t bbit = (cb >> i) & UINT64_C(1);
        if (cmp_a_lt_c) {
            /* borrow' = (bbit == 0) ? ((1 - a_i) & borrow) : (1 - (a_i & (1 - borrow))) */
            if (bbit == UINT64_C(0)) {
                borrow = r1cs_and_bit(sys, r1cs_not_bit(sys, ba[i]), borrow);
            } else {
                borrow = r1cs_not_bit(sys, r1cs_and_bit(sys, ba[i], r1cs_not_bit(sys, borrow)));
            }
        } else {
            /* cb < a: borrow' = (bbit == 0) ? (a_i | borrow) : (a_i & borrow) */
            if (bbit == UINT64_C(0)) {
                borrow = r1cs_or_bit(sys, ba[i], borrow);
            } else {
                borrow = r1cs_and_bit(sys, ba[i], borrow);
            }
        }
    }
    return borrow;
}

static uint32_t r1cs_lt(r1cs_sys_t *sys, uint32_t a, uint32_t b, bool is_unsigned) {
    if (sys->vars[a].is_const && sys->vars[b].is_const) {
        uint64_t va = sys->vars[a].val;
        uint64_t vb = sys->vars[b].val;
        bool r = is_unsigned ? (va < vb) : ((int64_t)va < (int64_t)vb);
        return r1cs_const(sys, r ? UINT64_C(1) : UINT64_C(0));
    }
    if (a == b) return r1cs_const(sys, UINT64_C(0));
    if (sys->vars[a].is_bool && sys->vars[b].is_bool) {
        /* 0 < 1 is the only true case for both signed and unsigned */
        return r1cs_and_bit(sys, r1cs_not_bit(sys, a), b);
    }
    if (sys->vars[b].is_const) {
        return r1cs_lt_const(sys, a, sys->vars[b].val, true, is_unsigned);
    }
    if (sys->vars[a].is_const) {
        return r1cs_lt_const(sys, b, sys->vars[a].val, false, is_unsigned);
    }
    uint32_t ba[64], bb[64];
    (void)r1cs_decompose(sys, a, ba);
    (void)r1cs_decompose(sys, b, bb);
    if (!is_unsigned) {
        /* Two's-complement flip of sign bit maps signed order to unsigned order */
        ba[63] = r1cs_not_bit(sys, ba[63]);
        bb[63] = r1cs_not_bit(sys, bb[63]);
    }
    /* Exact 64-bit ripple borrow: borrow_{i+1} = SELECT(a_i ^ b_i, b_i, borrow_i) */
    uint32_t borrow = r1cs_const(sys, UINT64_C(0));
    for (uint32_t i = 0U; i < 64U; ++i) {
        uint32_t d = r1cs_xor_bit(sys, ba[i], bb[i]);
        borrow = r1cs_select_raw(sys, d, bb[i], borrow);
    }
    return borrow;
}

static uint32_t r1cs_cmp(r1cs_sys_t *sys, seed_op_t op, uint32_t a, uint32_t b, bool is_unsigned) {
    if (op == SEED_OP_CMP_EQ) {
        if (sys->vars[a].is_bool && sys->vars[b].is_bool) {
            return r1cs_not_bit(sys, r1cs_xor_bit(sys, a, b));
        }
        return r1cs_eqz(sys, r1cs_sub(sys, a, b));
    }
    if (op == SEED_OP_CMP_NE) {
        if (sys->vars[a].is_bool && sys->vars[b].is_bool) {
            return r1cs_xor_bit(sys, a, b);
        }
        return r1cs_not_bit(sys, r1cs_eqz(sys, r1cs_sub(sys, a, b)));
    }
    if (op == SEED_OP_CMP_LT) return r1cs_lt(sys, a, b, is_unsigned);
    if (op == SEED_OP_CMP_GT) return r1cs_lt(sys, b, a, is_unsigned);
    if (op == SEED_OP_CMP_LE) return r1cs_not_bit(sys, r1cs_lt(sys, b, a, is_unsigned));
    return r1cs_not_bit(sys, r1cs_lt(sys, a, b, is_unsigned));
}

/* --- SDAG Lowering Helpers --- */

static uint32_t *r1cs_pool_alloc(r1cs_sys_t *sys) {
    if (sys->pool_top >= R1CS_POOL_CAP) return NULL;
    return sys->locals_pool[sys->pool_top++];
}

static int32_t r1cs_find_fn(const seed_unit_t *u, const char *fn_name) {
    if (!u || !fn_name) return -1;
    for (uint32_t i = 0U; i < u->fn_count; ++i) {
        if (u->fns[i].is_test || u->fns[i].is_prop) continue;
        char n[SEED_MAX_IDENT];
        seed_sym_read(u, u->fns[i].name_sym, n, sizeof(n));
        if (seed_streq(n, fn_name)) return (int32_t)i;
    }
    return -1;
}

static int32_t r1cs_find_fn_sym(const seed_unit_t *u, uint32_t sym) {
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, sym, target, sizeof(target));
    return r1cs_find_fn(u, target);
}

static bool r1cs_slot_is_scalar(const seed_unit_t *u, uint32_t slot_idx) {
    if (!u || slot_idx >= u->slot_count) return true;
    uint8_t tk = u->slots[slot_idx].type_kind;
    if (tk == (uint8_t)SEED_TY_SLICE || tk == (uint8_t)SEED_TY_ARENA ||
        tk == (uint8_t)SEED_TY_STRUCT || tk == (uint8_t)SEED_TY_CELL64 ||
        tk == (uint8_t)SEED_TY_VECTOR || tk == (uint8_t)SEED_TY_R4 ||
        tk == (uint8_t)SEED_TY_PROJECTIVE || tk == (uint8_t)SEED_TY_INTERVAL64 ||
        tk == (uint8_t)SEED_TY_EXT_F32 || tk == (uint8_t)SEED_TY_EXT_F64) {
        return false;
    }
    return true;
}

static uint32_t r1cs_flatten_block(const seed_unit_t *u, uint32_t node, uint32_t *stmts,
                                   uint32_t cap) {
    return seed_sdag_flatten_block(u, node, stmts, cap);
}

static bool r1cs_lower_node(r1cs_sys_t *sys, const seed_unit_t *u, const seed_fn_decl_t *fn,
                            uint32_t node, uint32_t *locals, uint32_t call_dep,
                            uint32_t ast_dep, uint32_t *out);

static bool r1cs_lower_fn_inline(r1cs_sys_t *sys, const seed_unit_t *u, const seed_fn_decl_t *fn,
                                 const uint32_t *args, uint32_t argc, uint32_t call_dep,
                                 uint32_t *out) {
    if (!fn || call_dep > R1CS_MAX_CALL_DEP) return false;
    if ((fn->effect_mask & (SEED_EFF_GPU | SEED_EFF_HOST_IO | SEED_EFF_ENTROPY)) != 0U) {
        return false;
    }
    if (!r1cs_slot_is_scalar(u, fn->ret_slot)) return false;
    uint32_t saved_top = sys->pool_top;
    uint32_t *locals = r1cs_pool_alloc(sys);
    if (!locals) return false;
    uint32_t z = r1cs_const(sys, UINT64_C(0));
    for (uint32_t i = 0U; i < R1CS_MAX_LOCALS; ++i) locals[i] = z;
    for (uint32_t pi = 0U; pi < fn->param_count && pi < argc && pi < R1CS_MAX_LOCALS; ++pi) {
        if (!r1cs_slot_is_scalar(u, fn->params[pi].slot_idx)) {
            sys->pool_top = saved_top;
            return false;
        }
        locals[pi] = args[pi];
    }
    bool ok = r1cs_lower_node(sys, u, fn, fn->body_root, locals, call_dep, 0U, out);
    sys->pool_top = saved_top;
    return ok && !sys->overflow;
}

static bool r1cs_lower_node(r1cs_sys_t *sys, const seed_unit_t *u, const seed_fn_decl_t *fn,
                            uint32_t node, uint32_t *locals, uint32_t call_dep,
                            uint32_t ast_dep, uint32_t *out) {
    if (sys->overflow || ast_dep > R1CS_MAX_AST_DEP) return false;
    if (node == 0U || node >= u->skel_count) {
        *out = r1cs_const(sys, UINT64_C(0));
        return !sys->overflow;
    }
    const seed_skel_node_t *n = &u->skel[node];
    uint32_t va = 0U, vb = 0U, vc = 0U;
    switch ((seed_op_t)n->op) {
    case SEED_OP_NOP:
        return r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, out);
    case SEED_OP_CONST:
        *out = r1cs_const(sys, (uint64_t)n->a | ((uint64_t)n->b << 32U));
        return !sys->overflow;
    case SEED_OP_BOOL:
        *out = r1cs_const(sys, n->a ? UINT64_C(1) : UINT64_C(0));
        return !sys->overflow;
    case SEED_OP_BVAR:
    case SEED_OP_PARAM:
        if (n->a >= R1CS_MAX_LOCALS) return false;
        *out = locals[n->a];
        return true;
    case SEED_OP_BLOCK: {
        uint32_t stmts[256];
        uint32_t sc = r1cs_flatten_block(u, node, stmts, 256U);
        uint32_t last = r1cs_const(sys, UINT64_C(0));
        for (uint32_t i = 0U; i < sc; ++i) {
            if (!r1cs_lower_node(sys, u, fn, stmts[i], locals, call_dep, ast_dep + 1U, &last)) {
                return false;
            }
        }
        *out = last;
        return !sys->overflow;
    }
    case SEED_OP_LET:
        if (n->a >= R1CS_MAX_LOCALS) return false;
        if (n->slot_idx > 0U && !r1cs_slot_is_scalar(u, n->slot_idx)) return false;
        if (!r1cs_lower_node(sys, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        locals[n->a] = vb;
        *out = vb;
        return !sys->overflow;
    case SEED_OP_ASSIGN:
        if (n->a == 0U || n->a >= u->skel_count || u->skel[n->a].op != SEED_OP_BVAR) return false;
        if (u->skel[n->a].a >= R1CS_MAX_LOCALS) return false;
        if (!r1cs_lower_node(sys, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        locals[u->skel[n->a].a] = vb;
        *out = r1cs_const(sys, UINT64_C(0));
        return !sys->overflow;
    case SEED_OP_ADD:
    case SEED_OP_ADD_WRAP:
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !r1cs_lower_node(sys, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = r1cs_add(sys, va, vb);
        return !sys->overflow;
    case SEED_OP_SUB:
    case SEED_OP_SUB_WRAP:
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !r1cs_lower_node(sys, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = r1cs_sub(sys, va, vb);
        return !sys->overflow;
    case SEED_OP_MUL:
    case SEED_OP_MUL_WRAP:
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !r1cs_lower_node(sys, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = r1cs_mul(sys, va, vb);
        return !sys->overflow;
    case SEED_OP_NEG:
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va)) return false;
        *out = r1cs_neg(sys, va);
        return !sys->overflow;
    case SEED_OP_BAND:
    case SEED_OP_BOR:
    case SEED_OP_BXOR:
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !r1cs_lower_node(sys, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = r1cs_bitwise(sys, (seed_op_t)n->op, va, vb);
        return !sys->overflow;
    case SEED_OP_BNOT:
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va)) return false;
        *out = r1cs_bnot(sys, va);
        return !sys->overflow;
    case SEED_OP_SHL:
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !r1cs_lower_node(sys, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = r1cs_shl_var(sys, va, vb);
        return !sys->overflow;
    case SEED_OP_SHR:
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !r1cs_lower_node(sys, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = r1cs_shr_var(sys, va, vb);
        return !sys->overflow;
    case SEED_OP_ROTL:
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !r1cs_lower_node(sys, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        if (!sys->vars[vb].is_const) return false;
        *out = r1cs_rotl_const(sys, va, sys->vars[vb].val);
        return !sys->overflow;
    case SEED_OP_ROTR:
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !r1cs_lower_node(sys, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        if (!sys->vars[vb].is_const) return false;
        *out = r1cs_rotr_const(sys, va, sys->vars[vb].val);
        return !sys->overflow;
    case SEED_OP_POPCNT:
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va)) return false;
        *out = r1cs_popcnt(sys, va);
        return !sys->overflow;
    case SEED_OP_LNOT:
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va)) return false;
        *out = r1cs_not_bit(sys, r1cs_to_bool(sys, va));
        return !sys->overflow;
    case SEED_OP_LAND:
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !r1cs_lower_node(sys, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = r1cs_and_bit(sys, r1cs_to_bool(sys, va), r1cs_to_bool(sys, vb));
        return !sys->overflow;
    case SEED_OP_LOR:
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !r1cs_lower_node(sys, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = r1cs_or_bit(sys, r1cs_to_bool(sys, va), r1cs_to_bool(sys, vb));
        return !sys->overflow;
    case SEED_OP_CMP_EQ:
    case SEED_OP_CMP_NE:
    case SEED_OP_CMP_LT:
    case SEED_OP_CMP_LE:
    case SEED_OP_CMP_GT:
    case SEED_OP_CMP_GE: {
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !r1cs_lower_node(sys, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        bool is_uns = (n->flags & SEED_CMP_UNSIGNED) != 0U;
        *out = r1cs_cmp(sys, (seed_op_t)n->op, va, vb, is_uns);
        return !sys->overflow;
    }
    case SEED_OP_SELECT:
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !r1cs_lower_node(sys, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb) ||
            !r1cs_lower_node(sys, u, fn, n->c, locals, call_dep, ast_dep + 1U, &vc)) return false;
        *out = r1cs_select_raw(sys, r1cs_to_bool(sys, va), vb, vc);
        return !sys->overflow;
    case SEED_OP_MUX:
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !r1cs_lower_node(sys, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = r1cs_select_raw(sys, r1cs_to_bool(sys, va), vb, r1cs_const(sys, UINT64_C(0)));
        return !sys->overflow;
    case SEED_OP_PROVIDE_SCOPE:
        return r1cs_lower_node(sys, u, fn, n->c, locals, call_dep, ast_dep + 1U, out);
    case SEED_OP_ASSERT_EQ:
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !r1cs_lower_node(sys, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = r1cs_cmp(sys, SEED_OP_CMP_EQ, va, vb, true);
        return !sys->overflow;
    case SEED_OP_IF: {
        if (!r1cs_lower_node(sys, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va)) return false;
        uint32_t s = r1cs_to_bool(sys, va);
        uint32_t saved_top = sys->pool_top;
        uint32_t *tl = r1cs_pool_alloc(sys);
        uint32_t *fl = r1cs_pool_alloc(sys);
        if (!tl || !fl) {
            sys->pool_top = saved_top;
            return false;
        }
        seed_memcpy_s(tl, locals, R1CS_MAX_LOCALS * sizeof(uint32_t));
        seed_memcpy_s(fl, locals, R1CS_MAX_LOCALS * sizeof(uint32_t));
        uint32_t tr = r1cs_const(sys, UINT64_C(0));
        uint32_t fr = tr;
        if (!r1cs_lower_node(sys, u, fn, n->b, tl, call_dep, ast_dep + 1U, &tr)) {
            sys->pool_top = saved_top;
            return false;
        }
        uint32_t el = n->c & 0xFFFFU;
        if (el != 0U) {
            if (!r1cs_lower_node(sys, u, fn, el, fl, call_dep, ast_dep + 1U, &fr)) {
                sys->pool_top = saved_top;
                return false;
            }
        }
        for (uint32_t i = 0U; i < R1CS_MAX_LOCALS; ++i) {
            if (tl[i] != fl[i]) {
                locals[i] = r1cs_select_raw(sys, s, tl[i], fl[i]);
            } else {
                locals[i] = tl[i];
            }
        }
        *out = r1cs_select_raw(sys, s, tr, fr);
        sys->pool_top = saved_top;
        return !sys->overflow;
    }
    case SEED_OP_CALL: {
        int32_t cfi = r1cs_find_fn_sym(u, n->a);
        if (cfi < 0) return false;
        uint32_t args[SEED_MAX_PARAMS];
        uint32_t ac = 0U;
        uint32_t cur = n->b;
        while (cur > 0U && cur < u->skel_count && ac < SEED_MAX_PARAMS) {
            uint32_t an = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
            if (!r1cs_lower_node(sys, u, fn, an, locals, call_dep, ast_dep + 1U, &args[ac])) {
                return false;
            }
            ac++;
            cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
        }
        return r1cs_lower_fn_inline(sys, u, &u->fns[(uint32_t)cfi], args, ac, call_dep + 1U, out);
    }
    default:
        return false;
    }
}

static bool r1cs_build_fn(r1cs_sys_t *sys, const seed_unit_t *u, const char *fn_name,
                          int32_t *out_fi) {
    int32_t fi = r1cs_find_fn(u, fn_name);
    if (fi < 0) return false;
    const seed_fn_decl_t *fn = &u->fns[(uint32_t)fi];
    if ((fn->effect_mask & (SEED_EFF_GPU | SEED_EFF_HOST_IO | SEED_EFF_ENTROPY)) != 0U) {
        return false;
    }
    if (!r1cs_slot_is_scalar(u, fn->ret_slot)) return false;
    r1cs_reset(sys);
    uint32_t args[SEED_MAX_PARAMS];
    uint32_t pc = fn->param_count;
    if (pc > SEED_MAX_PARAMS) return false;
    for (uint32_t i = 0U; i < pc; ++i) {
        if (!r1cs_slot_is_scalar(u, fn->params[i].slot_idx)) return false;
        uint8_t is_b = 0U;
        uint32_t sl = fn->params[i].slot_idx;
        if (sl < u->slot_count && u->slots[sl].type_kind == (uint8_t)SEED_TY_BOOL) {
            is_b = 1U;
        }
        uint32_t pw = r1cs_new_var(sys, (uint8_t)RW_PARAM, is_b, 0U, i, 0U, 0U, UINT64_C(0));
        if (is_b != 0U) {
            r1cs_con_bool(sys, pw);
        }
        args[i] = pw;
    }
    sys->param_count = pc;
    uint32_t out_w = 0U;
    if (!r1cs_lower_fn_inline(sys, u, fn, args, pc, 0U, &out_w)) {
        return false;
    }
    sys->out_wire = out_w;
    if (out_fi) *out_fi = fi;
    return !sys->overflow;
}

/* --- Text R1CS Serializer --- */

static void r1cs_fmt_lin(const r1cs_sys_t *sys, uint32_t off, uint32_t len, seed_buf_t *out) {
    if (len == 0U) {
        seed_buf_putc(out, '0');
        return;
    }
    for (uint32_t i = 0U; i < len; ++i) {
        const r1cs_term_t *t = &sys->terms[off + i];
        uint64_t coeff = t->coeff;
        bool is_neg = (coeff == (UINT64_C(0) - UINT64_C(1)));
        if (i > 0U) {
            seed_buf_puts(out, is_neg ? " - " : " + ");
        } else if (is_neg) {
            seed_buf_putc(out, '-');
        }
        uint64_t abs_c = is_neg ? UINT64_C(1) : coeff;
        if (abs_c != UINT64_C(1)) {
            if (abs_c <= UINT64_C(1024)) {
                seed_buf_put_u64(out, abs_c);
            } else {
                seed_buf_put_hex64(out, abs_c);
            }
            seed_buf_putc(out, '*');
        }
        seed_buf_putc(out, 'w');
        seed_buf_put_u64(out, (uint64_t)t->wire);
    }
}

bool seed_emit_r1cs(const seed_unit_t *u, const char *fn_name, seed_buf_t *out,
                    uint32_t *out_vars, uint32_t *out_cons) {
    if (!u || !fn_name || !out) return false;
    int32_t fi = -1;
    if (!r1cs_build_fn(&g_r1cs, u, fn_name, &fi)) return false;
    const r1cs_sys_t *sys = &g_r1cs;
    const seed_fn_decl_t *fn = &u->fns[(uint32_t)fi];

    if (out_vars) *out_vars = sys->var_count;
    if (out_cons) *out_cons = sys->con_count;

    seed_buf_puts(out, "R1CS v1 fn=");
    seed_buf_puts(out, fn_name);
    seed_buf_puts(out, " ring=Z_2^64 vars=");
    seed_buf_put_u64(out, (uint64_t)sys->var_count);
    seed_buf_puts(out, " cons=");
    seed_buf_put_u64(out, (uint64_t)sys->con_count);
    seed_buf_puts(out, " inputs=");
    seed_buf_put_u64(out, (uint64_t)sys->param_count);
    seed_buf_puts(out, " output=w");
    seed_buf_put_u64(out, (uint64_t)sys->out_wire);
    seed_buf_putc(out, '\n');

    seed_buf_puts(out, "wire w0 = 1 (const)\n");
    for (uint32_t i = 0U; i < sys->param_count; ++i) {
        char pn[SEED_MAX_IDENT];
        seed_sym_read(u, fn->params[i].name_sym, pn, sizeof(pn));
        seed_buf_puts(out, "wire w");
        seed_buf_put_u64(out, (uint64_t)(i + 1U));
        seed_buf_puts(out, " = param[");
        seed_buf_put_u64(out, (uint64_t)i);
        seed_buf_puts(out, "] (");
        seed_buf_puts(out, pn);
        seed_buf_puts(out, ")\n");
    }
    seed_buf_puts(out, "wire w");
    seed_buf_put_u64(out, (uint64_t)sys->out_wire);
    seed_buf_puts(out, " = output\n");

    for (uint32_t i = 0U; i < sys->con_count && !out->overflow; ++i) {
        const r1cs_con_t *c = &sys->cons[i];
        seed_buf_putc(out, 'c');
        seed_buf_put_u64(out, (uint64_t)i);
        seed_buf_puts(out, ": (");
        r1cs_fmt_lin(sys, c->a_off, c->a_len, out);
        seed_buf_puts(out, ") * (");
        r1cs_fmt_lin(sys, c->b_off, c->b_len, out);
        seed_buf_puts(out, ") = (");
        r1cs_fmt_lin(sys, c->c_off, c->c_len, out);
        seed_buf_puts(out, ")\n");
    }
    return !out->overflow;
}

/* --- Self-Contained QF_BV SMT-LIB2 Encoder & Z3 Runner --- */

static void rsmt_put_hex64(seed_buf_t *b, uint64_t v) {
    static const char kHex[17] = "0123456789abcdef";
    seed_buf_puts(b, "#x");
    for (int i = 15; i >= 0; --i) {
        seed_buf_putc(b, kHex[(v >> (uint32_t)(i * 4)) & 0xFU]);
    }
}

static void rsmt_put_w(seed_buf_t *b, uint32_t id) {
    seed_buf_putc(b, 'w');
    seed_buf_put_u64(b, (uint64_t)id);
}

static void rsmt_put_s(seed_buf_t *b, uint32_t id) {
    seed_buf_putc(b, 's');
    seed_buf_put_u64(b, (uint64_t)id);
}

static void rsmt_put_b(seed_buf_t *b, uint32_t id) {
    seed_buf_putc(b, 'b');
    seed_buf_put_u64(b, (uint64_t)id);
}

static void rsmt_emit_popcnt_tree(seed_buf_t *b, uint32_t lo, uint32_t hi) {
    if (!b || !b->buf || b->overflow) {
        return;
    }
    if (lo == hi) {
        seed_buf_puts(b, "((_ zero_extend 6) ((_ extract ");
        seed_buf_put_u64(b, (uint64_t)lo);
        seed_buf_putc(b, ' ');
        seed_buf_put_u64(b, (uint64_t)lo);
        seed_buf_puts(b, ") x))");
        return;
    }
    uint32_t mid = lo + ((hi - lo) >> 1U);
    seed_buf_puts(b, "(bvadd ");
    rsmt_emit_popcnt_tree(b, lo, mid);
    seed_buf_putc(b, ' ');
    rsmt_emit_popcnt_tree(b, mid + 1U, hi);
    seed_buf_putc(b, ')');
}

static void rsmt_prelude(seed_buf_t *b) {
    seed_buf_puts(b,
        "(set-logic QF_BV)\n"
        "(define-fun r_mask_sh ((k (_ BitVec 64))) (_ BitVec 64) (bvand k #x000000000000003f))\n"
        "(define-fun r_rotl ((x (_ BitVec 64)) (k (_ BitVec 64))) (_ BitVec 64)\n"
        "  (let ((s (r_mask_sh k)))\n"
        "    (bvor (bvshl x s) (bvlshr x (bvand (bvsub #x0000000000000040 s) #x000000000000003f)))))\n"
        "(define-fun r_rotr ((x (_ BitVec 64)) (k (_ BitVec 64))) (_ BitVec 64)\n"
        "  (let ((s (r_mask_sh k)))\n"
        "    (bvor (bvlshr x s) (bvshl x (bvand (bvsub #x0000000000000040 s) #x000000000000003f)))))\n"
        "(define-fun r_popcnt ((x (_ BitVec 64))) (_ BitVec 64)\n"
        "  ((_ zero_extend 57) ");
    rsmt_emit_popcnt_tree(b, 0U, 63U);
    seed_buf_puts(b, "))\n\n");
}

static bool rsmt_pow2_shift(uint64_t coeff, uint32_t *out_sh) {
    if (coeff == UINT64_C(0) || (coeff & (coeff - UINT64_C(1))) != UINT64_C(0)) {
        return false;
    }
    uint32_t sh = 0U;
    uint64_t t = coeff;
    while (t > UINT64_C(1)) {
        t >>= 1U;
        sh++;
    }
    *out_sh = sh;
    return true;
}

static void rsmt_emit_lin_range(const r1cs_sys_t *sys, uint32_t off, uint32_t len,
                                seed_buf_t *b) {
    /* Balanced binary tree of bvadd (associative, exact mod 2^64) for fast Z3 matching */
    if (len == 0U) {
        seed_buf_puts(b, "#x0000000000000000");
        return;
    }
    if (len == 1U) {
        const r1cs_term_t *t = &sys->terms[off];
        uint32_t sh = 0U;
        if (t->coeff == UINT64_C(1)) {
            rsmt_put_w(b, t->wire);
        } else if (t->coeff == (UINT64_C(0) - UINT64_C(1))) {
            seed_buf_puts(b, "(bvneg ");
            rsmt_put_w(b, t->wire);
            seed_buf_putc(b, ')');
        } else if (rsmt_pow2_shift(t->coeff, &sh)) {
            seed_buf_puts(b, "(bvshl ");
            rsmt_put_w(b, t->wire);
            seed_buf_putc(b, ' ');
            rsmt_put_hex64(b, (uint64_t)sh);
            seed_buf_putc(b, ')');
        } else {
            seed_buf_puts(b, "(bvmul ");
            rsmt_put_hex64(b, t->coeff);
            seed_buf_putc(b, ' ');
            rsmt_put_w(b, t->wire);
            seed_buf_putc(b, ')');
        }
        return;
    }
    uint32_t mid = len >> 1U;
    seed_buf_puts(b, "(bvadd ");
    rsmt_emit_lin_range(sys, off, mid, b);
    seed_buf_putc(b, ' ');
    rsmt_emit_lin_range(sys, off + mid, len - mid, b);
    seed_buf_putc(b, ')');
}

static void rsmt_emit_lin(const r1cs_sys_t *sys, uint32_t off, uint32_t len, seed_buf_t *b) {
    rsmt_emit_lin_range(sys, off, len, b);
}

static bool rsmt_is_bool_con(const r1cs_sys_t *sys, const r1cs_con_t *c, uint32_t *out_w) {
    /* Detects exact constraint w * (w - 1) = 0 */
    if (c->a_len == 1U && c->b_len == 2U && c->c_len == 0U) {
        const r1cs_term_t *a0 = &sys->terms[c->a_off];
        const r1cs_term_t *b0 = &sys->terms[c->b_off];
        const r1cs_term_t *b1 = &sys->terms[c->b_off + 1U];
        if (a0->coeff == UINT64_C(1) && b0->wire == a0->wire &&
            b0->coeff == UINT64_C(1) && b1->wire == 0U &&
            b1->coeff == (UINT64_C(0) - UINT64_C(1))) {
            if (out_w) *out_w = a0->wire;
            return true;
        }
    }
    return false;
}

static bool rsmt_is_bit_decomp_con(const r1cs_sys_t *sys, const r1cs_con_t *c,
                                   const uint8_t *bool_proved) {
    /* Exact algebraic identity: when all terms in A have distinct power-of-2
     * weights 2^k and proved boolean wires b_k in {0,1}, and B = 1, C = w_target,
     * sum(2^k * b_k) = w_target is equivalent to bit-by-bit equality
     * ((_ extract k k) w_target) = ((_ extract 0 0) b_k) (and 0 for missing k). */
    if (c->b_len != 1U || c->c_len != 1U || c->a_len == 0U || c->a_len > 64U) return false;
    const r1cs_term_t *b0 = &sys->terms[c->b_off];
    if (b0->wire != 0U || b0->coeff != UINT64_C(1)) return false;
    if (sys->terms[c->c_off].coeff != UINT64_C(1)) return false;
    uint64_t seen = UINT64_C(0);
    for (uint32_t i = 0U; i < c->a_len; ++i) {
        const r1cs_term_t *t = &sys->terms[c->a_off + i];
        uint32_t sh = 0U;
        if (t->wire >= R1CS_MAX_VARS || bool_proved[t->wire] == 0U) return false;
        if (!rsmt_pow2_shift(t->coeff, &sh) || sh >= 64U) return false;
        uint64_t bit = UINT64_C(1) << sh;
        if ((seen & bit) != UINT64_C(0)) return false;
        seen |= bit;
    }
    return true;
}

static uint32_t rsmt_const(r1cs_smt_t *c, uint64_t v) {
    uint32_t id = c->next_id++;
    seed_buf_puts(&c->sb, "(define-const ");
    rsmt_put_s(&c->sb, id);
    seed_buf_puts(&c->sb, " (_ BitVec 64) ");
    rsmt_put_hex64(&c->sb, v);
    seed_buf_puts(&c->sb, ")\n");
    return id;
}

static uint32_t rsmt_un(r1cs_smt_t *c, const char *op, uint32_t a) {
    uint32_t id = c->next_id++;
    seed_buf_puts(&c->sb, "(define-const ");
    rsmt_put_s(&c->sb, id);
    seed_buf_puts(&c->sb, " (_ BitVec 64) (");
    seed_buf_puts(&c->sb, op);
    seed_buf_putc(&c->sb, ' ');
    rsmt_put_s(&c->sb, a);
    seed_buf_puts(&c->sb, "))\n");
    return id;
}

static uint32_t rsmt_bin(r1cs_smt_t *c, const char *op, uint32_t a, uint32_t b) {
    uint32_t id = c->next_id++;
    seed_buf_puts(&c->sb, "(define-const ");
    rsmt_put_s(&c->sb, id);
    seed_buf_puts(&c->sb, " (_ BitVec 64) (");
    seed_buf_puts(&c->sb, op);
    seed_buf_putc(&c->sb, ' ');
    rsmt_put_s(&c->sb, a);
    seed_buf_putc(&c->sb, ' ');
    rsmt_put_s(&c->sb, b);
    seed_buf_puts(&c->sb, "))\n");
    return id;
}

static uint32_t rsmt_sh(r1cs_smt_t *c, const char *op, uint32_t a, uint32_t k) {
    uint32_t id = c->next_id++;
    seed_buf_puts(&c->sb, "(define-const ");
    rsmt_put_s(&c->sb, id);
    seed_buf_puts(&c->sb, " (_ BitVec 64) (");
    seed_buf_puts(&c->sb, op);
    seed_buf_putc(&c->sb, ' ');
    rsmt_put_s(&c->sb, a);
    seed_buf_puts(&c->sb, " (r_mask_sh ");
    rsmt_put_s(&c->sb, k);
    seed_buf_puts(&c->sb, ")))\n");
    return id;
}

static uint32_t rsmt_bnz(r1cs_smt_t *c, uint32_t a) {
    uint32_t bid = c->next_bid++;
    seed_buf_puts(&c->sb, "(define-const ");
    rsmt_put_b(&c->sb, bid);
    seed_buf_puts(&c->sb, " Bool (not (= ");
    rsmt_put_s(&c->sb, a);
    seed_buf_puts(&c->sb, " #x0000000000000000)))\n");
    return bid;
}

static uint32_t rsmt_bcmp(r1cs_smt_t *c, const char *op, uint32_t a, uint32_t b) {
    uint32_t bid = c->next_bid++;
    seed_buf_puts(&c->sb, "(define-const ");
    rsmt_put_b(&c->sb, bid);
    seed_buf_puts(&c->sb, " Bool (");
    seed_buf_puts(&c->sb, op);
    seed_buf_putc(&c->sb, ' ');
    rsmt_put_s(&c->sb, a);
    seed_buf_putc(&c->sb, ' ');
    rsmt_put_s(&c->sb, b);
    seed_buf_puts(&c->sb, "))\n");
    return bid;
}

static uint32_t rsmt_bop2(r1cs_smt_t *c, const char *op, uint32_t a, uint32_t b) {
    uint32_t bid = c->next_bid++;
    seed_buf_puts(&c->sb, "(define-const ");
    rsmt_put_b(&c->sb, bid);
    seed_buf_puts(&c->sb, " Bool (");
    seed_buf_puts(&c->sb, op);
    seed_buf_putc(&c->sb, ' ');
    rsmt_put_b(&c->sb, a);
    seed_buf_putc(&c->sb, ' ');
    rsmt_put_b(&c->sb, b);
    seed_buf_puts(&c->sb, "))\n");
    return bid;
}

static uint32_t rsmt_bnot(r1cs_smt_t *c, uint32_t a) {
    uint32_t bid = c->next_bid++;
    seed_buf_puts(&c->sb, "(define-const ");
    rsmt_put_b(&c->sb, bid);
    seed_buf_puts(&c->sb, " Bool (not ");
    rsmt_put_b(&c->sb, a);
    seed_buf_puts(&c->sb, "))\n");
    return bid;
}

static uint32_t rsmt_extb(r1cs_smt_t *c, uint32_t bid) {
    uint32_t id = c->next_id++;
    seed_buf_puts(&c->sb, "(define-const ");
    rsmt_put_s(&c->sb, id);
    seed_buf_puts(&c->sb, " (_ BitVec 64) (ite ");
    rsmt_put_b(&c->sb, bid);
    seed_buf_puts(&c->sb, " #x0000000000000001 #x0000000000000000))\n");
    return id;
}

static uint32_t rsmt_ite(r1cs_smt_t *c, uint32_t cond_b, uint32_t tv, uint32_t fv) {
    return seed_smt_emit_ite(&c->sb, &c->next_id, cond_b, tv, fv);
}

static bool rsmt_eval_node(r1cs_smt_t *c, const seed_unit_t *u, const seed_fn_decl_t *fn,
                           uint32_t node, uint32_t *locals, uint32_t call_dep,
                           uint32_t ast_dep, uint32_t *out);

static bool rsmt_eval_fn(r1cs_smt_t *c, const seed_unit_t *u, const seed_fn_decl_t *fn,
                         const uint32_t *args, uint32_t argc, uint32_t call_dep, uint32_t *out) {
    if (!fn || call_dep > R1CS_MAX_CALL_DEP || c->pool_top >= R1CS_POOL_CAP) return false;
    uint32_t saved_top = c->pool_top;
    uint32_t *locals = c->locals_pool[c->pool_top++];
    uint32_t z = rsmt_const(c, UINT64_C(0));
    for (uint32_t i = 0U; i < R1CS_MAX_LOCALS; ++i) locals[i] = z;
    for (uint32_t i = 0U; i < fn->param_count && i < argc && i < R1CS_MAX_LOCALS; ++i) {
        locals[i] = args[i];
    }
    bool ok = rsmt_eval_node(c, u, fn, fn->body_root, locals, call_dep, 0U, out);
    c->pool_top = saved_top;
    return ok && !c->sb.overflow;
}

static bool rsmt_eval_node(r1cs_smt_t *c, const seed_unit_t *u, const seed_fn_decl_t *fn,
                           uint32_t node, uint32_t *locals, uint32_t call_dep,
                           uint32_t ast_dep, uint32_t *out) {
    if (c->sb.overflow || ast_dep > R1CS_MAX_AST_DEP) return false;
    if (node == 0U || node >= u->skel_count) {
        *out = rsmt_const(c, UINT64_C(0));
        return true;
    }
    const seed_skel_node_t *n = &u->skel[node];
    uint32_t va = 0U, vb = 0U, vc = 0U;
    switch ((seed_op_t)n->op) {
    case SEED_OP_NOP:
        return rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, out);
    case SEED_OP_CONST:
        *out = rsmt_const(c, (uint64_t)n->a | ((uint64_t)n->b << 32U));
        return true;
    case SEED_OP_BOOL:
        *out = rsmt_const(c, n->a ? UINT64_C(1) : UINT64_C(0));
        return true;
    case SEED_OP_BVAR:
    case SEED_OP_PARAM:
        if (n->a >= R1CS_MAX_LOCALS) return false;
        *out = locals[n->a];
        return true;
    case SEED_OP_BLOCK: {
        uint32_t stmts[256];
        uint32_t sc = r1cs_flatten_block(u, node, stmts, 256U);
        uint32_t last = rsmt_const(c, UINT64_C(0));
        for (uint32_t i = 0U; i < sc; ++i) {
            if (!rsmt_eval_node(c, u, fn, stmts[i], locals, call_dep, ast_dep + 1U, &last)) {
                return false;
            }
        }
        *out = last;
        return true;
    }
    case SEED_OP_LET:
        if (n->a >= R1CS_MAX_LOCALS) return false;
        if (!rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        locals[n->a] = vb;
        *out = vb;
        return true;
    case SEED_OP_ASSIGN:
        if (n->a == 0U || n->a >= u->skel_count || u->skel[n->a].op != SEED_OP_BVAR) return false;
        if (u->skel[n->a].a >= R1CS_MAX_LOCALS) return false;
        if (!rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        locals[u->skel[n->a].a] = vb;
        *out = rsmt_const(c, UINT64_C(0));
        return true;
    case SEED_OP_ADD:
    case SEED_OP_ADD_WRAP:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = rsmt_bin(c, "bvadd", va, vb);
        return true;
    case SEED_OP_SUB:
    case SEED_OP_SUB_WRAP:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = rsmt_bin(c, "bvsub", va, vb);
        return true;
    case SEED_OP_MUL:
    case SEED_OP_MUL_WRAP:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = rsmt_bin(c, "bvmul", va, vb);
        return true;
    case SEED_OP_NEG:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va)) return false;
        *out = rsmt_un(c, "bvneg", va);
        return true;
    case SEED_OP_BAND:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = rsmt_bin(c, "bvand", va, vb);
        return true;
    case SEED_OP_BOR:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = rsmt_bin(c, "bvor", va, vb);
        return true;
    case SEED_OP_BXOR:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = rsmt_bin(c, "bvxor", va, vb);
        return true;
    case SEED_OP_BNOT:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va)) return false;
        *out = rsmt_un(c, "bvnot", va);
        return true;
    case SEED_OP_SHL:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = rsmt_sh(c, "bvshl", va, vb);
        return true;
    case SEED_OP_SHR:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = rsmt_sh(c, "bvlshr", va, vb);
        return true;
    case SEED_OP_ROTL:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = rsmt_bin(c, "r_rotl", va, vb);
        return true;
    case SEED_OP_ROTR:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = rsmt_bin(c, "r_rotr", va, vb);
        return true;
    case SEED_OP_POPCNT:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va)) return false;
        *out = rsmt_un(c, "r_popcnt", va);
        return true;
    case SEED_OP_LNOT:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va)) return false;
        *out = rsmt_extb(c, rsmt_bcmp(c, "=", va, rsmt_const(c, UINT64_C(0))));
        return true;
    case SEED_OP_LAND:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = rsmt_extb(c, rsmt_bop2(c, "and", rsmt_bnz(c, va), rsmt_bnz(c, vb)));
        return true;
    case SEED_OP_LOR:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = rsmt_extb(c, rsmt_bop2(c, "or", rsmt_bnz(c, va), rsmt_bnz(c, vb)));
        return true;
    case SEED_OP_CMP_EQ:
    case SEED_OP_CMP_NE:
    case SEED_OP_CMP_LT:
    case SEED_OP_CMP_LE:
    case SEED_OP_CMP_GT:
    case SEED_OP_CMP_GE: {
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        bool is_uns = (n->flags & SEED_CMP_UNSIGNED) != 0U;
        uint32_t bid = 0U;
        if (n->op == SEED_OP_CMP_EQ) bid = rsmt_bcmp(c, "=", va, vb);
        else if (n->op == SEED_OP_CMP_NE) bid = rsmt_bnot(c, rsmt_bcmp(c, "=", va, vb));
        else if (n->op == SEED_OP_CMP_LT) bid = rsmt_bcmp(c, is_uns ? "bvult" : "bvslt", va, vb);
        else if (n->op == SEED_OP_CMP_LE) bid = rsmt_bcmp(c, is_uns ? "bvule" : "bvsle", va, vb);
        else if (n->op == SEED_OP_CMP_GT) bid = rsmt_bcmp(c, is_uns ? "bvugt" : "bvsgt", va, vb);
        else bid = rsmt_bcmp(c, is_uns ? "bvuge" : "bvsge", va, vb);
        *out = rsmt_extb(c, bid);
        return true;
    }
    case SEED_OP_ASSERT_EQ:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = rsmt_extb(c, rsmt_bcmp(c, "=", va, vb));
        return true;
    case SEED_OP_SELECT:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb) ||
            !rsmt_eval_node(c, u, fn, n->c, locals, call_dep, ast_dep + 1U, &vc)) return false;
        *out = rsmt_ite(c, rsmt_bnz(c, va), vb, vc);
        return true;
    case SEED_OP_MUX:
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va) ||
            !rsmt_eval_node(c, u, fn, n->b, locals, call_dep, ast_dep + 1U, &vb)) return false;
        *out = rsmt_ite(c, rsmt_bnz(c, va), vb, rsmt_const(c, UINT64_C(0)));
        return true;
    case SEED_OP_PROVIDE_SCOPE:
        return rsmt_eval_node(c, u, fn, n->c, locals, call_dep, ast_dep + 1U, out);
    case SEED_OP_IF: {
        if (!rsmt_eval_node(c, u, fn, n->a, locals, call_dep, ast_dep + 1U, &va)) return false;
        uint32_t cond_b = rsmt_bnz(c, va);
        if (c->pool_top + 2U > R1CS_POOL_CAP) return false;
        uint32_t saved_top = c->pool_top;
        uint32_t *tl = c->locals_pool[c->pool_top++];
        uint32_t *fl = c->locals_pool[c->pool_top++];
        seed_memcpy_s(tl, locals, R1CS_MAX_LOCALS * sizeof(uint32_t));
        seed_memcpy_s(fl, locals, R1CS_MAX_LOCALS * sizeof(uint32_t));
        uint32_t tr = rsmt_const(c, UINT64_C(0));
        uint32_t fr = tr;
        if (!rsmt_eval_node(c, u, fn, n->b, tl, call_dep, ast_dep + 1U, &tr)) {
            c->pool_top = saved_top;
            return false;
        }
        uint32_t el = n->c & 0xFFFFU;
        if (el != 0U) {
            if (!rsmt_eval_node(c, u, fn, el, fl, call_dep, ast_dep + 1U, &fr)) {
                c->pool_top = saved_top;
                return false;
            }
        }
        for (uint32_t i = 0U; i < R1CS_MAX_LOCALS; ++i) {
            locals[i] = rsmt_ite(c, cond_b, tl[i], fl[i]);
        }
        *out = rsmt_ite(c, cond_b, tr, fr);
        c->pool_top = saved_top;
        return true;
    }
    case SEED_OP_CALL: {
        int32_t cfi = r1cs_find_fn_sym(u, n->a);
        if (cfi < 0) return false;
        uint32_t args[SEED_MAX_PARAMS];
        uint32_t ac = 0U;
        uint32_t cur = n->b;
        while (cur > 0U && cur < u->skel_count && ac < SEED_MAX_PARAMS) {
            uint32_t an = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
            if (!rsmt_eval_node(c, u, fn, an, locals, call_dep, ast_dep + 1U, &args[ac])) {
                return false;
            }
            ac++;
            cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
        }
        return rsmt_eval_fn(c, u, &u->fns[(uint32_t)cfi], args, ac, call_dep + 1U, out);
    }
    default:
        return false;
    }
}

static void rsmt_emit_witness_def(const r1cs_sys_t *sys, uint32_t i, seed_buf_t *b) {
    const r1cs_var_t *v = &sys->vars[i];
    if (v->op == (uint8_t)RW_PARAM) {
        seed_buf_puts(b, "(declare-const ");
        rsmt_put_w(b, i);
        seed_buf_puts(b, " (_ BitVec 64))\n");
        if (v->is_bool != 0U) {
            seed_buf_puts(b, "(assert (or (= ");
            rsmt_put_w(b, i);
            seed_buf_puts(b, " #x0000000000000000) (= ");
            rsmt_put_w(b, i);
            seed_buf_puts(b, " #x0000000000000001)))\n");
        }
        return;
    }
    seed_buf_puts(b, "(define-const ");
    rsmt_put_w(b, i);
    seed_buf_puts(b, " (_ BitVec 64) ");
    switch ((r1cs_wit_op_t)v->op) {
    case RW_ONE:
        seed_buf_puts(b, "#x0000000000000001");
        break;
    case RW_CONST:
        rsmt_put_hex64(b, v->val);
        break;
    case RW_BIT:
        seed_buf_puts(b, "(bvand (bvlshr ");
        rsmt_put_w(b, v->a);
        seed_buf_putc(b, ' ');
        rsmt_put_hex64(b, (uint64_t)v->b);
        seed_buf_puts(b, ") #x0000000000000001)");
        break;
    case RW_ADD:
        seed_buf_puts(b, "(bvadd ");
        rsmt_put_w(b, v->a);
        seed_buf_putc(b, ' ');
        rsmt_put_w(b, v->b);
        seed_buf_putc(b, ')');
        break;
    case RW_SUB:
        seed_buf_puts(b, "(bvsub ");
        rsmt_put_w(b, v->a);
        seed_buf_putc(b, ' ');
        rsmt_put_w(b, v->b);
        seed_buf_putc(b, ')');
        break;
    case RW_MUL:
        seed_buf_puts(b, "(bvmul ");
        rsmt_put_w(b, v->a);
        seed_buf_putc(b, ' ');
        rsmt_put_w(b, v->b);
        seed_buf_putc(b, ')');
        break;
    case RW_AND:
        seed_buf_puts(b, "(bvand ");
        rsmt_put_w(b, v->a);
        seed_buf_putc(b, ' ');
        rsmt_put_w(b, v->b);
        seed_buf_putc(b, ')');
        break;
    case RW_OR:
        seed_buf_puts(b, "(bvor ");
        rsmt_put_w(b, v->a);
        seed_buf_putc(b, ' ');
        rsmt_put_w(b, v->b);
        seed_buf_putc(b, ')');
        break;
    case RW_XOR:
        seed_buf_puts(b, "(bvxor ");
        rsmt_put_w(b, v->a);
        seed_buf_putc(b, ' ');
        rsmt_put_w(b, v->b);
        seed_buf_putc(b, ')');
        break;
    case RW_NOT_BIT:
        seed_buf_puts(b, "(bvsub #x0000000000000001 ");
        rsmt_put_w(b, v->a);
        seed_buf_putc(b, ')');
        break;
    case RW_SHL_C:
        seed_buf_puts(b, "(bvshl ");
        rsmt_put_w(b, v->a);
        seed_buf_putc(b, ' ');
        rsmt_put_hex64(b, (uint64_t)v->b);
        seed_buf_putc(b, ')');
        break;
    case RW_SHR_C:
        seed_buf_puts(b, "(bvlshr ");
        rsmt_put_w(b, v->a);
        seed_buf_putc(b, ' ');
        rsmt_put_hex64(b, (uint64_t)v->b);
        seed_buf_putc(b, ')');
        break;
    case RW_LIN_PACK_SHR:
        seed_buf_puts(b, "(bvlshr ");
        rsmt_put_w(b, v->a);
        seed_buf_puts(b, " (r_mask_sh ");
        rsmt_put_w(b, v->b);
        seed_buf_puts(b, "))");
        break;
    case RW_ROTL_C:
        seed_buf_puts(b, "(r_rotl ");
        rsmt_put_w(b, v->a);
        seed_buf_putc(b, ' ');
        rsmt_put_hex64(b, (uint64_t)v->b);
        seed_buf_putc(b, ')');
        break;
    case RW_ROTR_C:
        seed_buf_puts(b, "(r_rotr ");
        rsmt_put_w(b, v->a);
        seed_buf_putc(b, ' ');
        rsmt_put_hex64(b, (uint64_t)v->b);
        seed_buf_putc(b, ')');
        break;
    case RW_POPCNT:
    case RW_SUM_BITS:
        seed_buf_puts(b, "(r_popcnt ");
        rsmt_put_w(b, v->a);
        seed_buf_putc(b, ')');
        break;
    case RW_SELECT:
        seed_buf_puts(b, "(ite (= ");
        rsmt_put_w(b, v->a);
        seed_buf_puts(b, " #x0000000000000001) ");
        rsmt_put_w(b, v->b);
        seed_buf_putc(b, ' ');
        rsmt_put_w(b, v->c);
        seed_buf_putc(b, ')');
        break;
    default:
        seed_buf_puts(b, "#x0000000000000000");
        break;
    }
    seed_buf_puts(b, ")\n");
}

static int32_t r1cs_run_z3(const char *script, size_t len) {
    /* 0 = unsat (PROVED), 1 = sat (REFUTED), 2 = unknown/error */
    char path[128];
    snprintf(path, sizeof(path), "/tmp/seed_r1cs_%ld.smt2", (long)getpid());
    FILE *fp = fopen(path, "wb");
    if (!fp) return 2;
    size_t w = fwrite(script, 1U, len, fp);
    fclose(fp);
    if (w != len) {
        (void)remove(path);
        return 2;
    }
    const char *z3 = getenv("SEED_Z3");
    if (!z3 || z3[0] == '\0') z3 = "z3";
    char cmd[256];
    snprintf(cmd, sizeof(cmd), "%s -T:15 %s 2>/dev/null", z3, path);
    FILE *pp = popen(cmd, "r");
    if (!pp) {
        (void)remove(path);
        return 2;
    }
    char line[128];
    int32_t res = 2;
    if (fgets(line, (int)sizeof(line), pp) != NULL) {
        if (line[0] == 'u' && line[1] == 'n' && line[2] == 's' && line[3] == 'a' && line[4] == 't') {
            res = 0;
        } else if (line[0] == 's' && line[1] == 'a' && line[2] == 't') {
            res = 1;
        }
    }
    (void)pclose(pp);
    (void)remove(path);
    return res;
}

static uint8_t g_r1cs_bool_proved[R1CS_MAX_VARS];

static bool rsmt_is_const_con(const r1cs_sys_t *sys, const r1cs_con_t *c,
                              uint32_t *out_w, uint64_t *out_val) {
    if (c->a_len == 1U && c->b_len == 1U && c->c_len == 1U) {
        const r1cs_term_t *a0 = &sys->terms[c->a_off];
        const r1cs_term_t *b0 = &sys->terms[c->b_off];
        const r1cs_term_t *c0 = &sys->terms[c->c_off];
        if (a0->wire == 0U && b0->wire == 0U && b0->coeff == UINT64_C(1) &&
            c0->coeff == UINT64_C(1)) {
            if (out_w) *out_w = c0->wire;
            if (out_val) *out_val = a0->coeff;
            return true;
        }
    }
    return false;
}

static bool rsmt_is_bool_gate_out(const r1cs_sys_t *sys, const r1cs_con_t *c,
                                  const uint8_t *bp, uint32_t *out_w) {
    /* Recognizes exact AND (a*b=c), OR (a*b=a+b-c), XOR (2*a*b=a+b-c), NOT (1-a=c),
     * and boolean SELECT (s*(t-f)=c-f) outputs when inputs are already proved in {0,1}. */
    if (c->a_len == 1U && c->b_len == 1U && c->c_len == 1U) {
        const r1cs_term_t *a0 = &sys->terms[c->a_off];
        const r1cs_term_t *b0 = &sys->terms[c->b_off];
        const r1cs_term_t *c0 = &sys->terms[c->c_off];
        if (a0->coeff == UINT64_C(1) && b0->coeff == UINT64_C(1) && c0->coeff == UINT64_C(1) &&
            bp[a0->wire] != 0U && bp[b0->wire] != 0U) {
            *out_w = c0->wire;
            return true;
        }
    }
    if (c->a_len == 1U && c->b_len == 1U && c->c_len == 3U) {
        const r1cs_term_t *a0 = &sys->terms[c->a_off];
        const r1cs_term_t *b0 = &sys->terms[c->b_off];
        const r1cs_term_t *c2 = &sys->terms[c->c_off + 2U];
        if ((a0->coeff == UINT64_C(1) || a0->coeff == UINT64_C(2)) &&
            b0->coeff == UINT64_C(1) && bp[a0->wire] != 0U && bp[b0->wire] != 0U &&
            c2->coeff == (UINT64_C(0) - UINT64_C(1))) {
            *out_w = c2->wire;
            return true;
        }
    }
    if (c->a_len == 2U && c->b_len == 1U && c->c_len == 1U) {
        const r1cs_term_t *a0 = &sys->terms[c->a_off];
        const r1cs_term_t *a1 = &sys->terms[c->a_off + 1U];
        const r1cs_term_t *b0 = &sys->terms[c->b_off];
        const r1cs_term_t *c0 = &sys->terms[c->c_off];
        if (a0->wire == 0U && a0->coeff == UINT64_C(1) &&
            a1->coeff == (UINT64_C(0) - UINT64_C(1)) && bp[a1->wire] != 0U &&
            b0->wire == 0U && b0->coeff == UINT64_C(1) && c0->coeff == UINT64_C(1)) {
            *out_w = c0->wire;
            return true;
        }
    }
    return false;
}

static bool rsmt_is_select_con(const r1cs_sys_t *sys, const r1cs_con_t *c,
                               const uint8_t *bp, uint32_t *out_s, uint32_t *out_t,
                               uint32_t *out_f, uint32_t *out_w) {
    /* Exact SELECT constraint: s * (t - f) = out - f, with s proved in {0, 1} */
    if (c->a_len == 1U && c->b_len == 2U && c->c_len == 2U) {
        const r1cs_term_t *a0 = &sys->terms[c->a_off];
        const r1cs_term_t *b0 = &sys->terms[c->b_off];
        const r1cs_term_t *b1 = &sys->terms[c->b_off + 1U];
        const r1cs_term_t *c0 = &sys->terms[c->c_off];
        const r1cs_term_t *c1 = &sys->terms[c->c_off + 1U];
        if (a0->coeff == UINT64_C(1) && bp[a0->wire] != 0U &&
            b0->coeff == UINT64_C(1) && b1->coeff == (UINT64_C(0) - UINT64_C(1)) &&
            c0->coeff == UINT64_C(1) && c1->coeff == (UINT64_C(0) - UINT64_C(1)) &&
            b1->wire == c1->wire) {
            if (out_s) *out_s = a0->wire;
            if (out_t) *out_t = b0->wire;
            if (out_f) *out_f = b1->wire;
            if (out_w) *out_w = c0->wire;
            return true;
        }
    }
    return false;
}

static bool rsmt_is_bit_sum_con(const r1cs_sys_t *sys, const r1cs_con_t *c,
                                const uint8_t *bp) {
    /* Detects exact popcnt/sum-of-bits constraint: (sum_{i} 1*b_i) * 1 = w with all b_i in {0,1} */
    if (c->b_len != 1U || c->c_len != 1U || c->a_len < 2U || c->a_len > 64U) return false;
    if (sys->terms[c->b_off].wire != 0U || sys->terms[c->b_off].coeff != UINT64_C(1)) return false;
    if (sys->terms[c->c_off].coeff != UINT64_C(1)) return false;
    for (uint32_t i = 0U; i < c->a_len; ++i) {
        const r1cs_term_t *t = &sys->terms[c->a_off + i];
        if (t->coeff != UINT64_C(1) || t->wire >= R1CS_MAX_VARS || bp[t->wire] == 0U) {
            return false;
        }
    }
    return true;
}

static void rsmt_emit_bit_sum_range(const r1cs_sys_t *sys, uint32_t off, uint32_t len,
                                    seed_buf_t *b) {
    if (len == 1U) {
        seed_buf_puts(b, "((_ zero_extend 6) ((_ extract 0 0) ");
        rsmt_put_w(b, sys->terms[off].wire);
        seed_buf_puts(b, "))");
        return;
    }
    uint32_t mid = len >> 1U;
    seed_buf_puts(b, "(bvadd ");
    rsmt_emit_bit_sum_range(sys, off, mid, b);
    seed_buf_putc(b, ' ');
    rsmt_emit_bit_sum_range(sys, off + mid, len - mid, b);
    seed_buf_putc(b, ')');
}

static void rsmt_emit_constraint_assert(const r1cs_sys_t *sys, const r1cs_con_t *c,
                                        uint8_t *bp, bool emit_assert, seed_buf_t *b) {
    /* Emit exact algebraic equivalent of constraint c: (A*w)*(B*w) = (C*w) mod 2^64.
     * When emit_assert==false, emits only the Bool formula (for completeness negation). */
    uint32_t bw = 0U, ws = 0U, wt = 0U, wf = 0U, ww = 0U;
    uint64_t cv = UINT64_C(0);
    if (emit_assert) seed_buf_puts(b, "(assert ");

    if (rsmt_is_bool_con(sys, c, &bw)) {
        bp[bw] = 1U;
        seed_buf_puts(b, "(or (= ");
        rsmt_put_w(b, bw);
        seed_buf_puts(b, " #x0000000000000000) (= ");
        rsmt_put_w(b, bw);
        seed_buf_puts(b, " #x0000000000000001))");
    } else if (rsmt_is_select_con(sys, c, bp, &ws, &wt, &wf, &ww)) {
        if (bp[wt] != 0U && bp[wf] != 0U) bp[ww] = 1U;
        seed_buf_puts(b, "(= ");
        rsmt_put_w(b, ww);
        seed_buf_puts(b, " (ite (= ");
        rsmt_put_w(b, ws);
        seed_buf_puts(b, " #x0000000000000001) ");
        rsmt_put_w(b, wt);
        seed_buf_putc(b, ' ');
        rsmt_put_w(b, wf);
        seed_buf_puts(b, "))");
    } else {
        if (rsmt_is_const_con(sys, c, &bw, &cv) && (cv == UINT64_C(0) || cv == UINT64_C(1))) {
            bp[bw] = 1U;
        }
        /* Check exact AND / OR / XOR boolean gates when both inputs proved in {0,1} */
        bool handled = false;
        if (c->a_len == 1U && c->b_len == 1U &&
            bp[sys->terms[c->a_off].wire] != 0U && bp[sys->terms[c->b_off].wire] != 0U) {
            const r1cs_term_t *a0 = &sys->terms[c->a_off];
            const r1cs_term_t *b0 = &sys->terms[c->b_off];
            if (c->c_len == 1U && a0->coeff == UINT64_C(1) && b0->coeff == UINT64_C(1) &&
                sys->terms[c->c_off].coeff == UINT64_C(1)) {
                uint32_t cwire = sys->terms[c->c_off].wire;
                bp[cwire] = 1U;
                seed_buf_puts(b, "(= ");
                rsmt_put_w(b, cwire);
                seed_buf_puts(b, " (ite (= ");
                rsmt_put_w(b, a0->wire);
                seed_buf_puts(b, " #x0000000000000001) ");
                rsmt_put_w(b, b0->wire);
                seed_buf_puts(b, " #x0000000000000000))");
                handled = true;
            } else if (c->c_len == 3U && (a0->coeff == UINT64_C(1) || a0->coeff == UINT64_C(2)) &&
                       b0->coeff == UINT64_C(1) &&
                       sys->terms[c->c_off + 2U].coeff == (UINT64_C(0) - UINT64_C(1))) {
                const r1cs_term_t *c0 = &sys->terms[c->c_off];
                const r1cs_term_t *c1 = &sys->terms[c->c_off + 1U];
                const r1cs_term_t *c2 = &sys->terms[c->c_off + 2U];
                if (c0->coeff == UINT64_C(1) && c1->coeff == UINT64_C(1) &&
                    c0->wire == a0->wire && c1->wire == b0->wire) {
                    bp[c2->wire] = 1U;
                    bool is_xor = (a0->coeff == UINT64_C(2));
                    seed_buf_puts(b, "(= ");
                    rsmt_put_w(b, c2->wire);
                    seed_buf_puts(b, " (ite (= ");
                    rsmt_put_w(b, a0->wire);
                    seed_buf_puts(b, " #x0000000000000001) ");
                    if (is_xor) {
                        seed_buf_puts(b, "(bvsub #x0000000000000001 ");
                        rsmt_put_w(b, b0->wire);
                        seed_buf_putc(b, ')');
                    } else {
                        seed_buf_puts(b, "#x0000000000000001");
                    }
                    seed_buf_putc(b, ' ');
                    rsmt_put_w(b, b0->wire);
                    seed_buf_puts(b, "))");
                    handled = true;
                }
            }
        }
        if (!handled && rsmt_is_bool_gate_out(sys, c, bp, &bw)) {
            bp[bw] = 1U;
        }
        if (!handled && rsmt_is_bit_sum_con(sys, c, bp)) {
            /* Exact 7-bit sum matching r_popcnt when all b_i are proved in {0,1} (max sum=64<128) */
            seed_buf_puts(b, "(= ");
            rsmt_put_w(b, sys->terms[c->c_off].wire);
            seed_buf_puts(b, " ((_ zero_extend 57) ");
            rsmt_emit_bit_sum_range(sys, c->a_off, c->a_len, b);
            seed_buf_puts(b, "))");
            handled = true;
        }
        if (!handled && rsmt_is_bit_decomp_con(sys, c, bp)) {
            /* Emit exact bit-concat equality as Bool formula */
            uint32_t bit_wire[64];
            uint8_t has_bit[64];
            for (uint32_t k = 0U; k < 64U; ++k) {
                bit_wire[k] = 0U;
                has_bit[k] = 0U;
            }
            for (uint32_t i = 0U; i < c->a_len; ++i) {
                const r1cs_term_t *t = &sys->terms[c->a_off + i];
                uint32_t sh = 0U;
                if (rsmt_pow2_shift(t->coeff, &sh) && sh < 64U) {
                    bit_wire[sh] = t->wire;
                    has_bit[sh] = 1U;
                }
            }
            seed_buf_puts(b, "(= ");
            rsmt_put_w(b, sys->terms[c->c_off].wire);
            seed_buf_putc(b, ' ');
            for (uint32_t i = 63U; i > 0U; --i) seed_buf_puts(b, "(concat ");
            for (int k = 63; k >= 0; --k) {
                if (has_bit[k] != 0U) {
                    seed_buf_puts(b, "((_ extract 0 0) ");
                    rsmt_put_w(b, bit_wire[k]);
                    seed_buf_putc(b, ')');
                } else {
                    seed_buf_puts(b, "#b0");
                }
                if (k > 0) seed_buf_putc(b, ' ');
            }
            for (uint32_t i = 63U; i > 0U; --i) seed_buf_putc(b, ')');
            seed_buf_putc(b, ')');
            handled = true;
        }
        if (!handled && c->b_len == 1U && sys->terms[c->b_off].wire == 0U &&
            sys->terms[c->b_off].coeff == UINT64_C(1)) {
            seed_buf_puts(b, "(= ");
            rsmt_emit_lin(sys, c->a_off, c->a_len, b);
            seed_buf_putc(b, ' ');
            rsmt_emit_lin(sys, c->c_off, c->c_len, b);
            seed_buf_putc(b, ')');
            handled = true;
        }
        if (!handled && c->a_len == 1U && bp[sys->terms[c->a_off].wire] != 0U &&
            (sys->terms[c->a_off].coeff == UINT64_C(1) ||
             sys->terms[c->a_off].coeff == UINT64_C(2))) {
            bool dbl = (sys->terms[c->a_off].coeff == UINT64_C(2));
            seed_buf_puts(b, "(= (ite (= ");
            rsmt_put_w(b, sys->terms[c->a_off].wire);
            seed_buf_puts(b, " #x0000000000000001) ");
            if (dbl) seed_buf_puts(b, "(bvshl ");
            rsmt_emit_lin(sys, c->b_off, c->b_len, b);
            if (dbl) seed_buf_puts(b, " #x0000000000000001)");
            seed_buf_puts(b, " #x0000000000000000) ");
            rsmt_emit_lin(sys, c->c_off, c->c_len, b);
            seed_buf_putc(b, ')');
            handled = true;
        }
        if (!handled) {
            seed_buf_puts(b, "(= (bvmul ");
            rsmt_emit_lin(sys, c->a_off, c->a_len, b);
            seed_buf_putc(b, ' ');
            rsmt_emit_lin(sys, c->b_off, c->b_len, b);
            seed_buf_puts(b, ") ");
            rsmt_emit_lin(sys, c->c_off, c->c_len, b);
            seed_buf_putc(b, ')');
        }
    }

    if (emit_assert) seed_buf_puts(b, ")\n");
}

static int32_t r1cs_prove_soundness(const r1cs_sys_t *sys, const seed_unit_t *u,
                                    const seed_fn_decl_t *fn) {
    seed_buf_init(&g_rsmt.sb, g_r1cs_smt_buf, sizeof(g_r1cs_smt_buf));
    g_rsmt.next_id = 0U;
    g_rsmt.next_bid = 0U;
    g_rsmt.pool_top = 0U;
    rsmt_prelude(&g_rsmt.sb);

    for (uint32_t i = 0U; i < sys->var_count; ++i) {
        g_r1cs_bool_proved[i] = 0U;
    }
    g_r1cs_bool_proved[0] = 1U; /* w0 = 1 */

    /* Declare all R1CS wires as free 64-bit ring variables.
     * Pre-scan exact booleanity constraints b*(b-1)=0 so boolean wires can be
     * declared via an isomorphic 1-bit parameter (eliminates 64-bit disjunctions). */
    seed_buf_puts(&g_rsmt.sb, "(define-const w0 (_ BitVec 64) #x0000000000000001)\n");
    for (uint32_t i = 0U; i < sys->con_count; ++i) {
        uint32_t bw = 0U;
        if (rsmt_is_bool_con(sys, &sys->cons[i], &bw) && bw > 0U && bw < sys->var_count) {
            g_r1cs_bool_proved[bw] = 2U; /* 2 = has explicit b*(b-1)=0 constraint */
        }
    }
    for (uint32_t i = 1U; i < sys->var_count; ++i) {
        if (g_r1cs_bool_proved[i] == 2U) {
            seed_buf_puts(&g_rsmt.sb, "(declare-const p");
            seed_buf_put_u64(&g_rsmt.sb, (uint64_t)i);
            seed_buf_puts(&g_rsmt.sb, " Bool)\n(define-const ");
            rsmt_put_w(&g_rsmt.sb, i);
            seed_buf_puts(&g_rsmt.sb, " (_ BitVec 64) (ite p");
            seed_buf_put_u64(&g_rsmt.sb, (uint64_t)i);
            seed_buf_puts(&g_rsmt.sb, " #x0000000000000001 #x0000000000000000))\n");
            g_r1cs_bool_proved[i] = 1U;
        } else {
            seed_buf_puts(&g_rsmt.sb, "(declare-const ");
            rsmt_put_w(&g_rsmt.sb, i);
            seed_buf_puts(&g_rsmt.sb, " (_ BitVec 64))\n");
        }
    }

    /* Assert every R1CS constraint A*w * B*w = C*w (mod 2^64). */
    for (uint32_t i = 0U; i < sys->con_count; ++i) {
        uint32_t bw = 0U;
        if (rsmt_is_bool_con(sys, &sys->cons[i], &bw)) {
            continue; /* Already enforced by exact isomorphic Bool declaration */
        }
        rsmt_emit_constraint_assert(sys, &sys->cons[i], g_r1cs_bool_proved, true, &g_rsmt.sb);
    }

    /* Independently evaluate SDAG semantics on the input wires w1..wK */
    uint32_t sargs[SEED_MAX_PARAMS];
    for (uint32_t i = 0U; i < sys->param_count; ++i) {
        uint32_t sid = g_rsmt.next_id++;
        seed_buf_puts(&g_rsmt.sb, "(define-const ");
        rsmt_put_s(&g_rsmt.sb, sid);
        seed_buf_puts(&g_rsmt.sb, " (_ BitVec 64) ");
        rsmt_put_w(&g_rsmt.sb, i + 1U);
        seed_buf_puts(&g_rsmt.sb, ")\n");
        sargs[i] = sid;
    }
    uint32_t sdag_out = 0U;
    if (!rsmt_eval_fn(&g_rsmt, u, fn, sargs, sys->param_count, 0U, &sdag_out)) {
        return 2;
    }
    seed_buf_puts(&g_rsmt.sb, "(assert (not (= ");
    rsmt_put_w(&g_rsmt.sb, sys->out_wire);
    seed_buf_putc(&g_rsmt.sb, ' ');
    rsmt_put_s(&g_rsmt.sb, sdag_out);
    seed_buf_puts(&g_rsmt.sb, ")))\n(check-sat)\n");
    if (g_rsmt.sb.overflow) return 2;
    return r1cs_run_z3(g_rsmt.sb.buf, g_rsmt.sb.len);
}

static int32_t r1cs_prove_completeness(const r1cs_sys_t *sys) {
    seed_buf_t sb;
    seed_buf_init(&sb, g_r1cs_aux_buf, sizeof(g_r1cs_aux_buf));
    rsmt_prelude(&sb);

    for (uint32_t i = 0U; i < sys->var_count; ++i) {
        g_r1cs_bool_proved[i] = 0U;
    }
    g_r1cs_bool_proved[0] = 1U;

    /* Define constructive witness wit(w_in) for every wire */
    for (uint32_t i = 0U; i < sys->var_count; ++i) {
        rsmt_emit_witness_def(sys, i, &sb);
    }

    /* Check UNSAT(!R1CS_sat(wit(w_in))) using exact algebraic constraint forms */
    if (sys->con_count == 0U) {
        seed_buf_puts(&sb, "(assert false)\n(check-sat)\n");
    } else {
        seed_buf_puts(&sb, "(assert (or\n");
        for (uint32_t i = 0U; i < sys->con_count; ++i) {
            seed_buf_puts(&sb, "  (not ");
            rsmt_emit_constraint_assert(sys, &sys->cons[i], g_r1cs_bool_proved, false, &sb);
            seed_buf_puts(&sb, ")\n");
        }
        seed_buf_puts(&sb, "))\n(check-sat)\n");
    }
    if (sb.overflow) return 2;
    return r1cs_run_z3(sb.buf, sb.len);
}

int seed_r1cs_verify_equiv(const seed_unit_t *u, const char *fn_name, seed_buf_t *report) {
    if (!u || !fn_name || !report) return 2;
    int32_t fi = -1;
    if (!r1cs_build_fn(&g_r1cs, u, fn_name, &fi)) {
        seed_buf_puts(report, "R1CS_VERIFY_FAIL fn=");
        seed_buf_puts(report, fn_name);
        seed_buf_puts(report, " reason=UNSUPPORTED_OR_NOT_FOUND\n");
        return 2;
    }
    const r1cs_sys_t *sys = &g_r1cs;
    const seed_fn_decl_t *fn = &u->fns[(uint32_t)fi];

    int32_t snd = r1cs_prove_soundness(sys, u, fn);
    int32_t cmp = r1cs_prove_completeness(sys);
    if (snd == 0 && cmp == 0) {
        seed_buf_puts(report, "R1CS_VERIFY_OK fn=");
        seed_buf_puts(report, fn_name);
        seed_buf_puts(report, " vars=");
        seed_buf_put_u64(report, (uint64_t)sys->var_count);
        seed_buf_puts(report, " cons=");
        seed_buf_put_u64(report, (uint64_t)sys->con_count);
        seed_buf_puts(report, " soundness=PROVED completeness=PROVED under_constrained=0\n");
        return 0;
    }
    seed_buf_puts(report, "R1CS_VERIFY_FAIL fn=");
    seed_buf_puts(report, fn_name);
    seed_buf_puts(report, " vars=");
    seed_buf_put_u64(report, (uint64_t)sys->var_count);
    seed_buf_puts(report, " cons=");
    seed_buf_put_u64(report, (uint64_t)sys->con_count);
    seed_buf_puts(report, " soundness=");
    seed_buf_puts(report, (snd == 0) ? "PROVED" : (snd == 1 ? "REFUTED" : "UNKNOWN"));
    seed_buf_puts(report, " completeness=");
    seed_buf_puts(report, (cmp == 0) ? "PROVED" : (cmp == 1 ? "REFUTED" : "UNKNOWN"));
    seed_buf_putc(report, '\n');
    return (snd == 1 || cmp == 1) ? 1 : 2;
}
