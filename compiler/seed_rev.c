/* SPDX-License-Identifier: MIT */
#include <stdio.h>

#include "seed_common.h"

/* ============================================================================
 * SEED_REV — Pillar 3: Bidirectional Reversible Adjoint / Inverse Compiler
 * ============================================================================
 * Pure C17, zero-heap, zero-float, NSW-clean unsigned arithmetic.
 *
 * Analyzes pure Seed functions (`effect_mask == 0`) over:
 *   1. Single 64-bit scalar invertible chains (ARX/affine/XOR/rotate/neg/bnot):
 *        ADD / ADD_WRAP / SUB / SUB_WRAP / BXOR / ROTL / ROTR / NEG / BNOT
 *   2. 2-scalar Feistel bijections (`fn(p: Pair64) -> Pair64` or
 *      `fn(a: u64, b: u64) -> Pair64`):
 *        lane_i = lane_i (^ | wrap+ | wrap-) f(lane_j), plus single-lane
 *        invertible steps and swaps `(a, b) |-> (b, a)`.
 *
 * Cleanly rejects non-pure or lossy operations (`BAND`, `BOR`, shifts, `MUL`,
 * saturating ops, conditionals, etc.) as non-bijective with Landauer diagnostics.
 *
 * Synthesizes exact inverse `<fn>_inv` plus roundtrip `property "<fn>_bij_roundtrip"`,
 * optionally writes combined `-o <out_inv.seed>`, and with `--prove` invokes
 * `seed_smt_prove_prop_guarded` to universally prove bijectivity over all 2^64 inputs.
 * ============================================================================ */

#define REV_MAX_STEPS  128U
#define REV_MAX_LOCALS 64U
#define REV_MAX_STMTS  256U
#define REV_MAX_DEPTH  64U
#define REV_MAX_FNS    64U

typedef enum {
    REV_OP_NONE = 0,
    REV_OP_ADD_K,     /* v = v wrap+ k       <=> v = v wrap- k */
    REV_OP_SUB_K,     /* v = v wrap- k       <=> v = v wrap+ k */
    REV_OP_RSUB_K,    /* v = k wrap- v       <=> v = k wrap- v (self-inv) */
    REV_OP_XOR_K,     /* v = v ^ k           <=> v = v ^ k     (self-inv) */
    REV_OP_ROTL_K,    /* v = rotl(v, k & 63) <=> v = rotr(v, k & 63) */
    REV_OP_ROTR_K,    /* v = rotr(v, k & 63) <=> v = rotl(v, k & 63) */
    REV_OP_NEG,       /* v = -v              <=> v = -v        (self-inv) */
    REV_OP_BNOT,      /* v = ~v              <=> v = ~v        (self-inv) */
    REV_OP_SWAP,      /* (a, b) = (b, a)     <=> (a, b) = (b, a) */
    REV_OP_FEISTEL_XOR,  /* lane = lane ^ expr(other)     (self-inv) */
    REV_OP_FEISTEL_ADD,  /* lane = lane wrap+ expr(other) <=> wrap- */
    REV_OP_FEISTEL_SUB,  /* lane = lane wrap- expr(other) <=> wrap+ */
    REV_OP_FEISTEL_RSUB  /* lane = expr(other) wrap- lane (self-inv) */
} rev_op_t;

typedef enum {
    REV_KIND_NONE = 0,
    REV_KIND_SCALAR = 1,
    REV_KIND_FEISTEL_STRUCT = 2,
    REV_KIND_FEISTEL_PARAMS = 3
} rev_kind_t;

typedef struct {
    uint8_t op;
    uint8_t lane;      /* 0 or 1 (used in Feistel mode) */
    uint8_t reserved[2];
    uint32_t expr_node; /* SDAG node for Feistel round function f(other) */
    uint32_t other_lidx; /* original local idx representing 'other' inside expr_node */
    uint64_t imm;
} rev_step_t;

typedef struct {
    uint32_t fn_idx;
    char name[SEED_MAX_IDENT];
    char inv_name[SEED_MAX_IDENT + 8U];
    char prop_name[SEED_MAX_IDENT + 20U];
    uint8_t kind;
    uint8_t ty_kind;   /* SEED_TY_U64 or SEED_TY_I64 */
    uint8_t ty0_kind;  /* Feistel lane 0 type */
    uint8_t ty1_kind;  /* Feistel lane 1 type */
    uint32_t struct_ti;
    char struct_name[SEED_MAX_IDENT];
    char f0_name[SEED_MAX_IDENT];
    char f1_name[SEED_MAX_IDENT];
    uint32_t step_count;
    rev_step_t steps[REV_MAX_STEPS];
    bool is_const[REV_MAX_LOCALS];
    uint64_t const_val[REV_MAX_LOCALS];
} rev_plan_t;

static seed_unit_t g_rev_unit;
static seed_unit_t g_rev_out_unit;
static char g_rev_src[SEED_MAX_SRC];
static char g_rev_out[SEED_MAX_SRC];
static rev_plan_t g_rev_plans[REV_MAX_FNS];
static char g_rev_err[256];

static uint64_t rev_rotl64(uint64_t x, uint64_t k) {
    uint32_t r = (uint32_t)(k & UINT64_C(63));
    if (r == 0U) return x;
    return (x << r) | (x >> (64U - r));
}

static uint64_t rev_rotr64(uint64_t x, uint64_t k) {
    uint32_t r = (uint32_t)(k & UINT64_C(63));
    if (r == 0U) return x;
    return (x >> r) | (x << (64U - r));
}

static const char *rev_op_name(uint8_t op) {
    switch (op) {
    case SEED_OP_CONST:      return "CONST (erases input)";
    case SEED_OP_BAND:       return "BAND (&)";
    case SEED_OP_BOR:        return "BOR (|)";
    case SEED_OP_SHL:        return "SHL (<<)";
    case SEED_OP_SHR:        return "SHR (>>)";
    case SEED_OP_ASHR:       return "ASHR";
    case SEED_OP_SYM_SHR:    return "SYM_SHR";
    case SEED_OP_MUL:        return "MUL (*)";
    case SEED_OP_MUL_WRAP:   return "MUL_WRAP (wrap*)";
    case SEED_OP_MUL_SHR:    return "MUL_SHR";
    case SEED_OP_ADD_SAT:    return "ADD_SAT (sat+)";
    case SEED_OP_SUB_SAT:    return "SUB_SAT (sat-)";
    case SEED_OP_CLZ:        return "CLZ";
    case SEED_OP_CTZ:        return "CTZ";
    case SEED_OP_POPCNT:     return "POPCNT";
    case SEED_OP_SELECT:     return "SELECT";
    case SEED_OP_MUX:        return "MUX";
    case SEED_OP_IF:         return "IF";
    case SEED_OP_MATCH:      return "MATCH";
    case SEED_OP_STEP:       return "STEP";
    case SEED_OP_CALL:       return "CALL";
    case SEED_OP_OBSERVE:    return "OBSERVE";
    case SEED_OP_ENTROPY:    return "ENTROPY";
    case SEED_OP_CMP_EQ:
    case SEED_OP_CMP_NE:
    case SEED_OP_CMP_LT:
    case SEED_OP_CMP_LE:
    case SEED_OP_CMP_GT:
    case SEED_OP_CMP_GE:     return "CMP";
    case SEED_OP_LAND:
    case SEED_OP_LOR:
    case SEED_OP_LNOT:       return "LOGIC";
    default:                 return "UNSUPPORTED_OP";
    }
}

static void rev_set_err(uint16_t code, const char *fn_name, uint32_t line, const char *reason) {
    seed_buf_t b;
    seed_buf_init(&b, g_rev_err, sizeof(g_rev_err));
    seed_buf_putc(&b, 'E');
    if (code < 1000U) seed_buf_putc(&b, '0');
    seed_buf_put_u64(&b, (uint64_t)code);
    seed_buf_putc(&b, ' ');
    seed_buf_puts(&b, fn_name ? fn_name : "unit");
    seed_buf_putc(&b, ':');
    seed_buf_put_u64(&b, (uint64_t)line);
    seed_buf_putc(&b, ' ');
    seed_buf_puts(&b, reason ? reason : "non-reversible");
    seed_buf_puts(&b, " | fix: use pure invertible ARX/XOR/rotate/Feistel ops");
}

static bool rev_is_scalar64(uint8_t tk) {
    return tk == (uint8_t)SEED_TY_U64 || tk == (uint8_t)SEED_TY_I64;
}

static const char *rev_type_str(uint8_t tk) {
    return (tk == (uint8_t)SEED_TY_I64) ? "i64" : "u64";
}

static uint32_t rev_unwrap_nop_ret(const seed_unit_t *u, uint32_t node) {
    uint32_t cur = node;
    for (uint32_t i = 0U; i < 64U; ++i) {
        if (cur == 0U || cur >= u->skel_count) break;
        uint8_t op = u->skel[cur].op;
        if (op == SEED_OP_NOP || op == SEED_OP_RET) {
            cur = u->skel[cur].a;
        } else {
            break;
        }
    }
    return cur;
}

static uint32_t rev_flatten_block(const seed_unit_t *u, uint32_t root,
                                  uint32_t *out, uint32_t cap) {
    if (!u || !out || cap == 0U || root == 0U || root >= u->skel_count) {
        return 0U;
    }
    uint32_t tmp[REV_MAX_STMTS];
    uint32_t cnt = 0U;
    uint32_t cur = root;
    while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK &&
           cnt + 1U < REV_MAX_STMTS) {
        tmp[cnt++] = u->skel[cur].b;
        cur = u->skel[cur].a;
    }
    if (cur > 0U && cur < u->skel_count && cnt < REV_MAX_STMTS) {
        tmp[cnt++] = cur;
    }
    uint32_t out_n = (cnt < cap) ? cnt : cap;
    for (uint32_t i = 0U; i < out_n; ++i) {
        uint32_t src_idx = (cnt - 1U) - i;
        out[i] = tmp[src_idx];
    }
    return out_n;
}

static bool rev_eval_const(const seed_unit_t *u, uint32_t node,
                           const bool *is_const, const uint64_t *const_val,
                           uint32_t depth, uint64_t *out_val) {
    if (!u || !out_val || depth > REV_MAX_DEPTH || node == 0U || node >= u->skel_count) {
        return false;
    }
    const seed_skel_node_t *n = &u->skel[node];
    uint64_t va = UINT64_C(0);
    uint64_t vb = UINT64_C(0);
    switch (n->op) {
    case SEED_OP_NOP:
        return rev_eval_const(u, n->a, is_const, const_val, depth + 1U, out_val);
    case SEED_OP_CONST:
        *out_val = (uint64_t)n->a | ((uint64_t)n->b << 32U);
        return true;
    case SEED_OP_BVAR:
        if (is_const && const_val && n->a < REV_MAX_LOCALS && is_const[n->a]) {
            *out_val = const_val[n->a];
            return true;
        }
        return false;
    case SEED_OP_NEG:
        if (!rev_eval_const(u, n->a, is_const, const_val, depth + 1U, &va)) return false;
        *out_val = UINT64_C(0) - va;
        return true;
    case SEED_OP_BNOT:
        if (!rev_eval_const(u, n->a, is_const, const_val, depth + 1U, &va)) return false;
        *out_val = ~va;
        return true;
    case SEED_OP_ADD:
    case SEED_OP_ADD_WRAP:
        if (!rev_eval_const(u, n->a, is_const, const_val, depth + 1U, &va) ||
            !rev_eval_const(u, n->b, is_const, const_val, depth + 1U, &vb)) return false;
        *out_val = va + vb;
        return true;
    case SEED_OP_SUB:
    case SEED_OP_SUB_WRAP:
        if (!rev_eval_const(u, n->a, is_const, const_val, depth + 1U, &va) ||
            !rev_eval_const(u, n->b, is_const, const_val, depth + 1U, &vb)) return false;
        *out_val = va - vb;
        return true;
    case SEED_OP_BXOR:
        if (!rev_eval_const(u, n->a, is_const, const_val, depth + 1U, &va) ||
            !rev_eval_const(u, n->b, is_const, const_val, depth + 1U, &vb)) return false;
        *out_val = va ^ vb;
        return true;
    case SEED_OP_BAND:
        if (!rev_eval_const(u, n->a, is_const, const_val, depth + 1U, &va) ||
            !rev_eval_const(u, n->b, is_const, const_val, depth + 1U, &vb)) return false;
        *out_val = va & vb;
        return true;
    case SEED_OP_BOR:
        if (!rev_eval_const(u, n->a, is_const, const_val, depth + 1U, &va) ||
            !rev_eval_const(u, n->b, is_const, const_val, depth + 1U, &vb)) return false;
        *out_val = va | vb;
        return true;
    case SEED_OP_SHL:
        if (!rev_eval_const(u, n->a, is_const, const_val, depth + 1U, &va) ||
            !rev_eval_const(u, n->b, is_const, const_val, depth + 1U, &vb)) return false;
        *out_val = va << (uint32_t)(vb & UINT64_C(63));
        return true;
    case SEED_OP_SHR:
        if (!rev_eval_const(u, n->a, is_const, const_val, depth + 1U, &va) ||
            !rev_eval_const(u, n->b, is_const, const_val, depth + 1U, &vb)) return false;
        *out_val = va >> (uint32_t)(vb & UINT64_C(63));
        return true;
    case SEED_OP_ROTL:
        if (!rev_eval_const(u, n->a, is_const, const_val, depth + 1U, &va) ||
            !rev_eval_const(u, n->b, is_const, const_val, depth + 1U, &vb)) return false;
        *out_val = rev_rotl64(va, vb);
        return true;
    case SEED_OP_ROTR:
        if (!rev_eval_const(u, n->a, is_const, const_val, depth + 1U, &va) ||
            !rev_eval_const(u, n->b, is_const, const_val, depth + 1U, &vb)) return false;
        *out_val = rev_rotr64(va, vb);
        return true;
    case SEED_OP_MUL:
    case SEED_OP_MUL_WRAP:
        if (!rev_eval_const(u, n->a, is_const, const_val, depth + 1U, &va) ||
            !rev_eval_const(u, n->b, is_const, const_val, depth + 1U, &vb)) return false;
        *out_val = va * vb;
        return true;
    default:
        return false;
    }
}

static bool rev_push_step(rev_plan_t *plan, uint8_t op, uint8_t lane,
                          uint64_t imm, uint32_t expr_node, uint32_t other_lidx) {
    if (!plan || plan->step_count >= REV_MAX_STEPS) {
        rev_set_err(503U, plan ? plan->name : "fn", 0U, "too many reversible steps");
        return false;
    }
    rev_step_t *st = &plan->steps[plan->step_count++];
    st->op = op;
    st->lane = lane;
    st->reserved[0] = 0U;
    st->reserved[1] = 0U;
    st->expr_node = expr_node;
    st->other_lidx = other_lidx;
    st->imm = imm;
    return true;
}

static bool rev_extract_chain(const seed_unit_t *u, rev_plan_t *plan,
                              uint32_t node, uint32_t target_lidx, uint8_t lane,
                              uint32_t depth) {
    if (!u || !plan || depth > REV_MAX_DEPTH || node == 0U || node >= u->skel_count) {
        rev_set_err(502U, plan ? plan->name : "fn", 0U, "invalid expression in reversible chain");
        return false;
    }
    const seed_skel_node_t *n = &u->skel[node];
    uint64_t kv = UINT64_C(0);
    switch (n->op) {
    case SEED_OP_NOP:
        return rev_extract_chain(u, plan, n->a, target_lidx, lane, depth + 1U);
    case SEED_OP_BVAR:
        if (n->a == target_lidx) {
            return true;
        }
        rev_set_err(502U, plan->name, n->c, "expression breaks active bijection lineage");
        return false;
    case SEED_OP_NEG:
        if (!rev_extract_chain(u, plan, n->a, target_lidx, lane, depth + 1U)) return false;
        return rev_push_step(plan, (uint8_t)REV_OP_NEG, lane, UINT64_C(0), 0U, 0U);
    case SEED_OP_BNOT:
        if (!rev_extract_chain(u, plan, n->a, target_lidx, lane, depth + 1U)) return false;
        return rev_push_step(plan, (uint8_t)REV_OP_BNOT, lane, UINT64_C(0), 0U, 0U);
    case SEED_OP_ADD:
    case SEED_OP_ADD_WRAP:
        if (rev_eval_const(u, n->b, plan->is_const, plan->const_val, 0U, &kv)) {
            if (!rev_extract_chain(u, plan, n->a, target_lidx, lane, depth + 1U)) return false;
            return rev_push_step(plan, (uint8_t)REV_OP_ADD_K, lane, kv, 0U, 0U);
        }
        if (rev_eval_const(u, n->a, plan->is_const, plan->const_val, 0U, &kv)) {
            if (!rev_extract_chain(u, plan, n->b, target_lidx, lane, depth + 1U)) return false;
            return rev_push_step(plan, (uint8_t)REV_OP_ADD_K, lane, kv, 0U, 0U);
        }
        rev_set_err(502U, plan->name, n->c, "non-bijective ADD of two non-constant terms");
        return false;
    case SEED_OP_SUB:
    case SEED_OP_SUB_WRAP:
        if (rev_eval_const(u, n->b, plan->is_const, plan->const_val, 0U, &kv)) {
            if (!rev_extract_chain(u, plan, n->a, target_lidx, lane, depth + 1U)) return false;
            return rev_push_step(plan, (uint8_t)REV_OP_SUB_K, lane, kv, 0U, 0U);
        }
        if (rev_eval_const(u, n->a, plan->is_const, plan->const_val, 0U, &kv)) {
            if (!rev_extract_chain(u, plan, n->b, target_lidx, lane, depth + 1U)) return false;
            return rev_push_step(plan, (uint8_t)REV_OP_RSUB_K, lane, kv, 0U, 0U);
        }
        rev_set_err(502U, plan->name, n->c, "non-bijective SUB of two non-constant terms");
        return false;
    case SEED_OP_BXOR:
        if (rev_eval_const(u, n->b, plan->is_const, plan->const_val, 0U, &kv)) {
            if (!rev_extract_chain(u, plan, n->a, target_lidx, lane, depth + 1U)) return false;
            return rev_push_step(plan, (uint8_t)REV_OP_XOR_K, lane, kv, 0U, 0U);
        }
        if (rev_eval_const(u, n->a, plan->is_const, plan->const_val, 0U, &kv)) {
            if (!rev_extract_chain(u, plan, n->b, target_lidx, lane, depth + 1U)) return false;
            return rev_push_step(plan, (uint8_t)REV_OP_XOR_K, lane, kv, 0U, 0U);
        }
        rev_set_err(502U, plan->name, n->c, "non-bijective XOR of two non-constant terms");
        return false;
    case SEED_OP_ROTL:
        if (rev_eval_const(u, n->b, plan->is_const, plan->const_val, 0U, &kv)) {
            if (!rev_extract_chain(u, plan, n->a, target_lidx, lane, depth + 1U)) return false;
            return rev_push_step(plan, (uint8_t)REV_OP_ROTL_K, lane, kv & UINT64_C(63), 0U, 0U);
        }
        rev_set_err(502U, plan->name, n->c, "non-bijective variable rotate amount");
        return false;
    case SEED_OP_ROTR:
        if (rev_eval_const(u, n->b, plan->is_const, plan->const_val, 0U, &kv)) {
            if (!rev_extract_chain(u, plan, n->a, target_lidx, lane, depth + 1U)) return false;
            return rev_push_step(plan, (uint8_t)REV_OP_ROTR_K, lane, kv & UINT64_C(63), 0U, 0U);
        }
        rev_set_err(502U, plan->name, n->c, "non-bijective variable rotate amount");
        return false;
    default: {
        char msg[128];
        seed_buf_t mb;
        seed_buf_init(&mb, msg, sizeof(msg));
        seed_buf_puts(&mb, "non-bijective lossy op ");
        seed_buf_puts(&mb, rev_op_name(n->op));
        rev_set_err(502U, plan->name, n->c, msg);
        return false;
    }
    }
}

/* Check that a Feistel round function expression depends ONLY on constants and `other_lidx`
 * and uses only pure total arithmetic/bitwise ops. */
static bool rev_expr_is_pure_feistel_fn(const seed_unit_t *u, uint32_t node,
                                        uint32_t other_lidx, const bool *is_const,
                                        uint32_t depth) {
    if (!u || depth > REV_MAX_DEPTH || node == 0U || node >= u->skel_count) {
        return false;
    }
    const seed_skel_node_t *n = &u->skel[node];
    switch (n->op) {
    case SEED_OP_NOP:
        return rev_expr_is_pure_feistel_fn(u, n->a, other_lidx, is_const, depth + 1U);
    case SEED_OP_CONST:
        return true;
    case SEED_OP_BVAR:
        if (n->a == other_lidx) return true;
        if (is_const && n->a < REV_MAX_LOCALS && is_const[n->a]) return true;
        return false;
    case SEED_OP_NEG:
    case SEED_OP_BNOT:
        return rev_expr_is_pure_feistel_fn(u, n->a, other_lidx, is_const, depth + 1U);
    case SEED_OP_ADD:
    case SEED_OP_ADD_WRAP:
    case SEED_OP_SUB:
    case SEED_OP_SUB_WRAP:
    case SEED_OP_MUL:
    case SEED_OP_MUL_WRAP:
    case SEED_OP_BAND:
    case SEED_OP_BOR:
    case SEED_OP_BXOR:
    case SEED_OP_SHL:
    case SEED_OP_SHR:
    case SEED_OP_ROTL:
    case SEED_OP_ROTR:
        return rev_expr_is_pure_feistel_fn(u, n->a, other_lidx, is_const, depth + 1U) &&
               rev_expr_is_pure_feistel_fn(u, n->b, other_lidx, is_const, depth + 1U);
    default:
        return false;
    }
}

static bool rev_extract_feistel_update(const seed_unit_t *u, rev_plan_t *plan,
                                       uint32_t rhs, uint32_t lane_lidx,
                                       uint32_t other_lidx, uint8_t lane) {
    if (!u || !plan || rhs == 0U || rhs >= u->skel_count) return false;
    uint32_t r = rev_unwrap_nop_ret(u, rhs);
    if (r == 0U || r >= u->skel_count) return false;
    const seed_skel_node_t *n = &u->skel[r];
    if (n->op == SEED_OP_BVAR && n->a == lane_lidx) {
        return true; /* no-op */
    }
    uint32_t na = rev_unwrap_nop_ret(u, n->a);
    uint32_t nb = rev_unwrap_nop_ret(u, n->b);
    bool a_is_lane = (na > 0U && na < u->skel_count &&
                      u->skel[na].op == SEED_OP_BVAR && u->skel[na].a == lane_lidx);
    bool b_is_lane = (nb > 0U && nb < u->skel_count &&
                      u->skel[nb].op == SEED_OP_BVAR && u->skel[nb].a == lane_lidx);
    if (n->op == SEED_OP_BXOR) {
        if (a_is_lane && rev_expr_is_pure_feistel_fn(u, nb, other_lidx, plan->is_const, 0U)) {
            uint64_t kv = UINT64_C(0);
            if (rev_eval_const(u, nb, plan->is_const, plan->const_val, 0U, &kv)) {
                return rev_push_step(plan, (uint8_t)REV_OP_XOR_K, lane, kv, 0U, 0U);
            }
            return rev_push_step(plan, (uint8_t)REV_OP_FEISTEL_XOR, lane, UINT64_C(0), nb, other_lidx);
        }
        if (b_is_lane && rev_expr_is_pure_feistel_fn(u, na, other_lidx, plan->is_const, 0U)) {
            uint64_t kv = UINT64_C(0);
            if (rev_eval_const(u, na, plan->is_const, plan->const_val, 0U, &kv)) {
                return rev_push_step(plan, (uint8_t)REV_OP_XOR_K, lane, kv, 0U, 0U);
            }
            return rev_push_step(plan, (uint8_t)REV_OP_FEISTEL_XOR, lane, UINT64_C(0), na, other_lidx);
        }
    }
    if (n->op == SEED_OP_ADD || n->op == SEED_OP_ADD_WRAP) {
        if (a_is_lane && rev_expr_is_pure_feistel_fn(u, nb, other_lidx, plan->is_const, 0U)) {
            uint64_t kv = UINT64_C(0);
            if (rev_eval_const(u, nb, plan->is_const, plan->const_val, 0U, &kv)) {
                return rev_push_step(plan, (uint8_t)REV_OP_ADD_K, lane, kv, 0U, 0U);
            }
            return rev_push_step(plan, (uint8_t)REV_OP_FEISTEL_ADD, lane, UINT64_C(0), nb, other_lidx);
        }
        if (b_is_lane && rev_expr_is_pure_feistel_fn(u, na, other_lidx, plan->is_const, 0U)) {
            uint64_t kv = UINT64_C(0);
            if (rev_eval_const(u, na, plan->is_const, plan->const_val, 0U, &kv)) {
                return rev_push_step(plan, (uint8_t)REV_OP_ADD_K, lane, kv, 0U, 0U);
            }
            return rev_push_step(plan, (uint8_t)REV_OP_FEISTEL_ADD, lane, UINT64_C(0), na, other_lidx);
        }
    }
    if (n->op == SEED_OP_SUB || n->op == SEED_OP_SUB_WRAP) {
        if (a_is_lane && rev_expr_is_pure_feistel_fn(u, nb, other_lidx, plan->is_const, 0U)) {
            uint64_t kv = UINT64_C(0);
            if (rev_eval_const(u, nb, plan->is_const, plan->const_val, 0U, &kv)) {
                return rev_push_step(plan, (uint8_t)REV_OP_SUB_K, lane, kv, 0U, 0U);
            }
            return rev_push_step(plan, (uint8_t)REV_OP_FEISTEL_SUB, lane, UINT64_C(0), nb, other_lidx);
        }
        if (b_is_lane && rev_expr_is_pure_feistel_fn(u, na, other_lidx, plan->is_const, 0U)) {
            uint64_t kv = UINT64_C(0);
            if (rev_eval_const(u, na, plan->is_const, plan->const_val, 0U, &kv)) {
                return rev_push_step(plan, (uint8_t)REV_OP_RSUB_K, lane, kv, 0U, 0U);
            }
            return rev_push_step(plan, (uint8_t)REV_OP_FEISTEL_RSUB, lane, UINT64_C(0), na, other_lidx);
        }
    }
    /* Fall back to single-lane invertible chain (does not reference other_lidx). */
    return rev_extract_chain(u, plan, r, lane_lidx, lane, 0U);
}

static int32_t rev_find_struct_type(const seed_unit_t *u, uint32_t slot_idx) {
    if (!u || slot_idx >= u->slot_count) return -1;
    const seed_slot_rec_t *sl = &u->slots[slot_idx];
    if (sl->type_kind != (uint8_t)SEED_TY_STRUCT) return -1;
    if (sl->aux < u->type_count) return (int32_t)sl->aux;
    return -1;
}

static bool rev_extract_struct_pair(const seed_unit_t *u, uint32_t node, uint32_t struct_ti,
                                    uint32_t *out_e0, uint32_t *out_e1) {
    if (!u || struct_ti >= u->type_count || !out_e0 || !out_e1) return false;
    uint32_t r = rev_unwrap_nop_ret(u, node);
    if (r == 0U || r >= u->skel_count) return false;
    const seed_skel_node_t *n = &u->skel[r];
    if (n->op != SEED_OP_STRUCT_LIT || n->c != 2U) return false;
    const seed_type_decl_t *td = &u->types[struct_ti];
    if (td->field_count != 2U) return false;
    bool got0 = false;
    bool got1 = false;
    uint32_t cur = n->b;
    uint32_t idx = 0U;
    while (cur > 0U && cur < u->skel_count && idx < 2U) {
        const seed_skel_node_t *arg = &u->skel[cur];
        if (arg->op != SEED_OP_ARG) return false;
        if (arg->c == td->fields[0].name_sym) {
            *out_e0 = arg->a;
            got0 = true;
        } else if (arg->c == td->fields[1].name_sym) {
            *out_e1 = arg->a;
            got1 = true;
        } else {
            return false;
        }
        cur = arg->b;
        idx++;
    }
    return got0 && got1;
}

static bool rev_analyze_scalar_fn(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                  rev_plan_t *plan) {
    uint32_t stmts[REV_MAX_STMTS];
    uint32_t sc = rev_flatten_block(u, fn->body_root, stmts, REV_MAX_STMTS);
    if (sc == 0U) {
        rev_set_err(501U, plan->name, fn->line, "empty function body");
        return false;
    }
    uint32_t active_lidx = 0U; /* param 0 */
    plan->kind = (uint8_t)REV_KIND_SCALAR;
    plan->ty_kind = u->slots[fn->params[0].slot_idx].type_kind;

    for (uint32_t i = 0U; i < sc; ++i) {
        uint32_t sn = stmts[i];
        if (sn == 0U || sn >= u->skel_count) return false;
        const seed_skel_node_t *n = &u->skel[sn];
        bool is_last = (i + 1U == sc);

        if (n->op == SEED_OP_LET) {
            if (n->a >= REV_MAX_LOCALS) {
                rev_set_err(503U, plan->name, n->c, "local index exceeds reversible cap");
                return false;
            }
            uint64_t kv = UINT64_C(0);
            if (rev_eval_const(u, n->b, plan->is_const, plan->const_val, 0U, &kv)) {
                plan->is_const[n->a] = true;
                plan->const_val[n->a] = kv;
                if (is_last) {
                    rev_set_err(502U, plan->name, n->c, "constant return erases all input bits");
                    return false;
                }
                continue;
            }
            if (!rev_extract_chain(u, plan, n->b, active_lidx, 0U, 0U)) {
                return false;
            }
            plan->is_const[n->a] = false;
            active_lidx = n->a;
            continue;
        }
        if (n->op == SEED_OP_ASSIGN) {
            if (n->a == 0U || n->a >= u->skel_count || u->skel[n->a].op != SEED_OP_BVAR) {
                rev_set_err(502U, plan->name, n->c, "unsupported assignment target");
                return false;
            }
            uint32_t dst_lidx = u->skel[n->a].a;
            if (dst_lidx >= REV_MAX_LOCALS) {
                rev_set_err(503U, plan->name, n->c, "local index exceeds reversible cap");
                return false;
            }
            uint64_t kv = UINT64_C(0);
            if (rev_eval_const(u, n->b, plan->is_const, plan->const_val, 0U, &kv)) {
                if (dst_lidx == active_lidx) {
                    rev_set_err(502U, plan->name, n->c, "overwriting active value with constant erases information");
                    return false;
                }
                plan->is_const[dst_lidx] = true;
                plan->const_val[dst_lidx] = kv;
                continue;
            }
            if (!rev_extract_chain(u, plan, n->b, active_lidx, 0U, 0U)) {
                return false;
            }
            plan->is_const[dst_lidx] = false;
            active_lidx = dst_lidx;
            continue;
        }
        if (is_last) {
            uint32_t ret_expr = rev_unwrap_nop_ret(u, sn);
            if (!rev_extract_chain(u, plan, ret_expr, active_lidx, 0U, 0U)) {
                return false;
            }
            continue;
        }
        rev_set_err(502U, plan->name, n->c, "non-reversible statement in scalar bijection");
        return false;
    }
    return true;
}

static bool rev_is_field_get_of(const seed_unit_t *u, uint32_t node,
                                uint32_t obj_lidx, uint32_t field_sym) {
    uint32_t r = rev_unwrap_nop_ret(u, node);
    if (r == 0U || r >= u->skel_count) return false;
    const seed_skel_node_t *n = &u->skel[r];
    if (n->op != SEED_OP_FIELD_GET) return false;
    uint32_t base = rev_unwrap_nop_ret(u, n->a);
    if (base == 0U || base >= u->skel_count) return false;
    return u->skel[base].op == SEED_OP_BVAR && u->skel[base].a == obj_lidx &&
           n->b == field_sym;
}

static bool rev_analyze_feistel_fn(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                   uint32_t struct_ti, bool struct_param,
                                   rev_plan_t *plan) {
    const seed_type_decl_t *td = &u->types[struct_ti];
    if (td->field_count != 2U) {
        rev_set_err(501U, plan->name, fn->line, "Feistel struct must have exactly 2 fields");
        return false;
    }
    if (!rev_is_scalar64(td->fields[0].type_kind) || !rev_is_scalar64(td->fields[1].type_kind)) {
        rev_set_err(501U, plan->name, fn->line, "Feistel struct fields must be 64-bit scalars (u64/i64)");
        return false;
    }
    plan->kind = struct_param ? (uint8_t)REV_KIND_FEISTEL_STRUCT : (uint8_t)REV_KIND_FEISTEL_PARAMS;
    plan->struct_ti = struct_ti;
    plan->ty0_kind = td->fields[0].type_kind;
    plan->ty1_kind = td->fields[1].type_kind;
    seed_sym_read(u, td->name_sym, plan->struct_name, sizeof(plan->struct_name));
    seed_sym_read(u, td->fields[0].name_sym, plan->f0_name, sizeof(plan->f0_name));
    seed_sym_read(u, td->fields[1].name_sym, plan->f1_name, sizeof(plan->f1_name));

    uint32_t stmts[REV_MAX_STMTS];
    uint32_t sc = rev_flatten_block(u, fn->body_root, stmts, REV_MAX_STMTS);
    if (sc == 0U) {
        rev_set_err(501U, plan->name, fn->line, "empty Feistel body");
        return false;
    }

    uint32_t l0 = UINT32_C(0xFFFFFFFF);
    uint32_t l1 = UINT32_C(0xFFFFFFFF);
    if (!struct_param) {
        l0 = 0U;
        l1 = 1U;
    }

    for (uint32_t i = 0U; i < sc; ++i) {
        uint32_t sn = stmts[i];
        if (sn == 0U || sn >= u->skel_count) return false;
        const seed_skel_node_t *n = &u->skel[sn];
        bool is_last = (i + 1U == sc);

        if (n->op == SEED_OP_LET) {
            if (n->a >= REV_MAX_LOCALS) return false;
            if (struct_param && l0 == UINT32_C(0xFFFFFFFF) &&
                rev_is_field_get_of(u, n->b, 0U, td->fields[0].name_sym)) {
                l0 = n->a;
                plan->is_const[n->a] = false;
                continue;
            }
            if (struct_param && l1 == UINT32_C(0xFFFFFFFF) &&
                rev_is_field_get_of(u, n->b, 0U, td->fields[1].name_sym)) {
                l1 = n->a;
                plan->is_const[n->a] = false;
                continue;
            }
            uint64_t kv = UINT64_C(0);
            if (rev_eval_const(u, n->b, plan->is_const, plan->const_val, 0U, &kv)) {
                plan->is_const[n->a] = true;
                plan->const_val[n->a] = kv;
                continue;
            }
            if (l0 == UINT32_C(0xFFFFFFFF) || l1 == UINT32_C(0xFFFFFFFF)) {
                rev_set_err(502U, plan->name, n->c, "Feistel struct param must unpack both fields first");
                return false;
            }
            /* Allow SSA let binding referencing lane0 or lane1 via Feistel update */
            if (rev_extract_feistel_update(u, plan, n->b, l0, l1, 0U)) {
                l0 = n->a;
                plan->is_const[n->a] = false;
                continue;
            }
            g_rev_err[0] = '\0';
            if (rev_extract_feistel_update(u, plan, n->b, l1, l0, 1U)) {
                l1 = n->a;
                plan->is_const[n->a] = false;
                continue;
            }
            rev_set_err(502U, plan->name, n->c, "unsupported let binding in Feistel body");
            return false;
        }
        if (n->op == SEED_OP_ASSIGN) {
            if (l0 == UINT32_C(0xFFFFFFFF) || l1 == UINT32_C(0xFFFFFFFF)) {
                rev_set_err(502U, plan->name, n->c, "Feistel lanes not initialized");
                return false;
            }
            if (n->a == 0U || n->a >= u->skel_count || u->skel[n->a].op != SEED_OP_BVAR) {
                rev_set_err(502U, plan->name, n->c, "unsupported assignment target in Feistel");
                return false;
            }
            uint32_t dst = u->skel[n->a].a;
            if (dst == l0) {
                if (!rev_extract_feistel_update(u, plan, n->b, l0, l1, 0U)) return false;
                continue;
            }
            if (dst == l1) {
                if (!rev_extract_feistel_update(u, plan, n->b, l1, l0, 1U)) return false;
                continue;
            }
            uint64_t kv = UINT64_C(0);
            if (dst < REV_MAX_LOCALS && rev_eval_const(u, n->b, plan->is_const, plan->const_val, 0U, &kv)) {
                plan->is_const[dst] = true;
                plan->const_val[dst] = kv;
                continue;
            }
            rev_set_err(502U, plan->name, n->c, "Feistel assignment must target lane 0 or lane 1");
            return false;
        }
        if (is_last) {
            uint32_t e0 = 0U;
            uint32_t e1 = 0U;
            if (!rev_extract_struct_pair(u, sn, struct_ti, &e0, &e1)) {
                rev_set_err(502U, plan->name, n->c, "Feistel must return 2-field struct literal");
                return false;
            }
            uint32_t r0 = rev_unwrap_nop_ret(u, e0);
            uint32_t r1 = rev_unwrap_nop_ret(u, e1);
            if (l0 == UINT32_C(0xFFFFFFFF) || l1 == UINT32_C(0xFFFFFFFF)) {
                if (struct_param &&
                    rev_is_field_get_of(u, r0, 0U, td->fields[0].name_sym)) {
                    /* Inline single-expression struct Feistel: Pair { a: p.a, b: p.b ^ f(p.a) } */
                    rev_set_err(502U, plan->name, n->c, "unpack fields with let a = p.a; let b = p.b for struct Feistel");
                } else {
                    rev_set_err(502U, plan->name, n->c, "Feistel lanes not initialized");
                }
                return false;
            }
            bool r0_is_l0 = (r0 > 0U && r0 < u->skel_count && u->skel[r0].op == SEED_OP_BVAR && u->skel[r0].a == l0);
            bool r1_is_l1 = (r1 > 0U && r1 < u->skel_count && u->skel[r1].op == SEED_OP_BVAR && u->skel[r1].a == l1);
            bool r0_is_l1 = (r0 > 0U && r0 < u->skel_count && u->skel[r0].op == SEED_OP_BVAR && u->skel[r0].a == l1);
            bool r1_is_l0 = (r1 > 0U && r1 < u->skel_count && u->skel[r1].op == SEED_OP_BVAR && u->skel[r1].a == l0);
            if (r0_is_l0 && r1_is_l1) {
                return true;
            }
            if (r0_is_l1 && r1_is_l0) {
                return rev_push_step(plan, (uint8_t)REV_OP_SWAP, 0U, UINT64_C(0), 0U, 0U);
            }
            if (r0_is_l0) {
                return rev_extract_feistel_update(u, plan, r1, l1, l0, 1U);
            }
            if (r1_is_l1) {
                return rev_extract_feistel_update(u, plan, r0, l0, l1, 0U);
            }
            /* Independent single-lane bijections in both return fields */
            if (!rev_extract_chain(u, plan, r0, l0, 0U, 0U)) return false;
            if (!rev_extract_chain(u, plan, r1, l1, 1U, 0U)) return false;
            return true;
        }
        rev_set_err(502U, plan->name, n->c, "unsupported statement in Feistel body");
        return false;
    }
    return false;
}

static bool rev_analyze_fn(const seed_unit_t *u, uint32_t fi, rev_plan_t *plan) {
    seed_memset_s(plan, 0U, sizeof(*plan));
    if (!u || fi >= u->fn_count) return false;
    const seed_fn_decl_t *fn = &u->fns[fi];
    plan->fn_idx = fi;
    seed_sym_read(u, fn->name_sym, plan->name, sizeof(plan->name));
    {
        seed_buf_t nb;
        seed_buf_init(&nb, plan->inv_name, sizeof(plan->inv_name));
        seed_buf_puts(&nb, plan->name);
        seed_buf_puts(&nb, "_inv");
    }
    {
        seed_buf_t pb;
        seed_buf_init(&pb, plan->prop_name, sizeof(plan->prop_name));
        seed_buf_puts(&pb, plan->name);
        seed_buf_puts(&pb, "_bij_roundtrip");
    }

    if (fn->is_test || fn->is_prop) {
        rev_set_err(501U, plan->name, fn->line, "cannot invert test/property declaration");
        return false;
    }
    if (fn->effect_mask != UINT16_C(0)) {
        rev_set_err(501U, plan->name, fn->line, "impure function (effect_mask != 0) is not reversible");
        return false;
    }
    if (fn->param_count == 1U) {
        uint32_t ps = fn->params[0].slot_idx;
        uint32_t rs = fn->ret_slot;
        if (ps < u->slot_count && rs < u->slot_count) {
            uint8_t ptk = u->slots[ps].type_kind;
            uint8_t rtk = u->slots[rs].type_kind;
            if (rev_is_scalar64(ptk) && ptk == rtk) {
                return rev_analyze_scalar_fn(u, fn, plan);
            }
            int32_t pti = rev_find_struct_type(u, ps);
            int32_t rti = rev_find_struct_type(u, rs);
            if (pti >= 0 && pti == rti) {
                return rev_analyze_feistel_fn(u, fn, (uint32_t)pti, true, plan);
            }
        }
        rev_set_err(501U, plan->name, fn->line, "signature must be T->T (u64/i64) or 2-field Feistel struct");
        return false;
    }
    if (fn->param_count == 2U) {
        uint32_t p0 = fn->params[0].slot_idx;
        uint32_t p1 = fn->params[1].slot_idx;
        uint32_t rs = fn->ret_slot;
        if (p0 < u->slot_count && p1 < u->slot_count && rs < u->slot_count) {
            int32_t rti = rev_find_struct_type(u, rs);
            if (rti >= 0 &&
                rev_is_scalar64(u->slots[p0].type_kind) &&
                rev_is_scalar64(u->slots[p1].type_kind)) {
                return rev_analyze_feistel_fn(u, fn, (uint32_t)rti, false, plan);
            }
        }
        rev_set_err(501U, plan->name, fn->line, "2-param function must return matching 2-field Feistel struct");
        return false;
    }
    rev_set_err(501U, plan->name, fn->line, "only 1-scalar (T->T) and 2-scalar Feistel bijections supported");
    return false;
}

static void rev_emit_const(seed_buf_t *out, uint64_t val, uint8_t ty_kind) {
    if (ty_kind == (uint8_t)SEED_TY_I64 && val > UINT64_C(0x7FFFFFFFFFFFFFFF)) {
        seed_buf_puts(out, "(~");
        seed_buf_put_u64(out, ~val);
        seed_buf_putc(out, ')');
    } else {
        seed_buf_put_u64(out, val);
    }
}

static void rev_emit_feistel_expr(const seed_unit_t *u, const rev_plan_t *plan,
                                  uint32_t node, uint32_t other_lidx, const char *other_name,
                                  uint8_t other_ty, seed_buf_t *out, uint32_t depth) {
    if (!u || !plan || !out || depth > REV_MAX_DEPTH || node == 0U || node >= u->skel_count) {
        return;
    }
    const seed_skel_node_t *n = &u->skel[node];
    switch (n->op) {
    case SEED_OP_NOP:
        rev_emit_feistel_expr(u, plan, n->a, other_lidx, other_name, other_ty, out, depth + 1U);
        return;
    case SEED_OP_CONST:
        rev_emit_const(out, (uint64_t)n->a | ((uint64_t)n->b << 32U), other_ty);
        return;
    case SEED_OP_BVAR:
        if (n->a == other_lidx) {
            seed_buf_puts(out, other_name);
        } else if (n->a < REV_MAX_LOCALS && plan->is_const[n->a]) {
            rev_emit_const(out, plan->const_val[n->a], other_ty);
        } else {
            seed_buf_puts(out, other_name);
        }
        return;
    case SEED_OP_NEG:
        seed_buf_puts(out, "(-");
        rev_emit_feistel_expr(u, plan, n->a, other_lidx, other_name, other_ty, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_BNOT:
        seed_buf_puts(out, "(~");
        rev_emit_feistel_expr(u, plan, n->a, other_lidx, other_name, other_ty, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_ROTL:
    case SEED_OP_ROTR:
        seed_buf_puts(out, (n->op == SEED_OP_ROTL) ? "rotl(" : "rotr(");
        rev_emit_feistel_expr(u, plan, n->a, other_lidx, other_name, other_ty, out, depth + 1U);
        seed_buf_puts(out, ", ");
        rev_emit_feistel_expr(u, plan, n->b, other_lidx, other_name, other_ty, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    default: {
        const char *bin = NULL;
        if (n->op == SEED_OP_ADD || n->op == SEED_OP_ADD_WRAP) bin = " wrap+ ";
        else if (n->op == SEED_OP_SUB || n->op == SEED_OP_SUB_WRAP) bin = " wrap- ";
        else if (n->op == SEED_OP_MUL || n->op == SEED_OP_MUL_WRAP) bin = " wrap* ";
        else if (n->op == SEED_OP_BAND) bin = " & ";
        else if (n->op == SEED_OP_BOR)  bin = " | ";
        else if (n->op == SEED_OP_BXOR) bin = " ^ ";
        else if (n->op == SEED_OP_SHL)  bin = " << ";
        else if (n->op == SEED_OP_SHR)  bin = " >> ";
        if (bin) {
            seed_buf_putc(out, '(');
            rev_emit_feistel_expr(u, plan, n->a, other_lidx, other_name, other_ty, out, depth + 1U);
            seed_buf_puts(out, bin);
            rev_emit_feistel_expr(u, plan, n->b, other_lidx, other_name, other_ty, out, depth + 1U);
            seed_buf_putc(out, ')');
        }
        return;
    }
    }
}

static void rev_emit_inv_step(const seed_unit_t *u, const rev_plan_t *plan,
                              const rev_step_t *st, seed_buf_t *out) {
    const char *vname = (plan->kind == (uint8_t)REV_KIND_SCALAR)
                            ? "_v"
                            : ((st->lane == 0U) ? "_a" : "_b");
    const char *oname = (st->lane == 0U) ? "_b" : "_a";
    uint8_t vty = (plan->kind == (uint8_t)REV_KIND_SCALAR)
                      ? plan->ty_kind
                      : ((st->lane == 0U) ? plan->ty0_kind : plan->ty1_kind);
    uint8_t oty = (st->lane == 0U) ? plan->ty1_kind : plan->ty0_kind;

    seed_buf_puts(out, "    ");
    switch (st->op) {
    case REV_OP_ADD_K:
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " = ");
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " wrap- ");
        rev_emit_const(out, st->imm, vty);
        break;
    case REV_OP_SUB_K:
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " = ");
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " wrap+ ");
        rev_emit_const(out, st->imm, vty);
        break;
    case REV_OP_RSUB_K:
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " = ");
        rev_emit_const(out, st->imm, vty);
        seed_buf_puts(out, " wrap- ");
        seed_buf_puts(out, vname);
        break;
    case REV_OP_XOR_K:
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " = ");
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " ^ ");
        rev_emit_const(out, st->imm, vty);
        break;
    case REV_OP_ROTL_K:
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " = rotr(");
        seed_buf_puts(out, vname);
        seed_buf_puts(out, ", ");
        seed_buf_put_u64(out, st->imm & UINT64_C(63));
        seed_buf_putc(out, ')');
        break;
    case REV_OP_ROTR_K:
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " = rotl(");
        seed_buf_puts(out, vname);
        seed_buf_puts(out, ", ");
        seed_buf_put_u64(out, st->imm & UINT64_C(63));
        seed_buf_putc(out, ')');
        break;
    case REV_OP_NEG:
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " = -");
        seed_buf_puts(out, vname);
        break;
    case REV_OP_BNOT:
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " = ~");
        seed_buf_puts(out, vname);
        break;
    case REV_OP_SWAP:
        seed_buf_puts(out, "let _t: ");
        seed_buf_puts(out, rev_type_str(plan->ty0_kind));
        seed_buf_puts(out, " = _a\n    _a = _b\n    _b = _t");
        break;
    case REV_OP_FEISTEL_XOR:
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " = ");
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " ^ ");
        rev_emit_feistel_expr(u, plan, st->expr_node, st->other_lidx, oname, oty, out, 0U);
        break;
    case REV_OP_FEISTEL_ADD:
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " = ");
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " wrap- ");
        rev_emit_feistel_expr(u, plan, st->expr_node, st->other_lidx, oname, oty, out, 0U);
        break;
    case REV_OP_FEISTEL_SUB:
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " = ");
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " wrap+ ");
        rev_emit_feistel_expr(u, plan, st->expr_node, st->other_lidx, oname, oty, out, 0U);
        break;
    case REV_OP_FEISTEL_RSUB:
        seed_buf_puts(out, vname);
        seed_buf_puts(out, " = ");
        rev_emit_feistel_expr(u, plan, st->expr_node, st->other_lidx, oname, oty, out, 0U);
        seed_buf_puts(out, " wrap- ");
        seed_buf_puts(out, vname);
        break;
    default:
        break;
    }
    seed_buf_putc(out, '\n');
}

static void rev_emit_inverse_and_prop(const seed_unit_t *u, const rev_plan_t *plan,
                                      seed_buf_t *out) {
    seed_buf_putc(out, '\n');
    if (plan->kind == (uint8_t)REV_KIND_SCALAR) {
        const char *ts = rev_type_str(plan->ty_kind);
        seed_buf_puts(out, "pub fn ");
        seed_buf_puts(out, plan->inv_name);
        seed_buf_puts(out, "(y: ");
        seed_buf_puts(out, ts);
        seed_buf_puts(out, ") -> ");
        seed_buf_puts(out, ts);
        seed_buf_puts(out, " {\n");
        seed_buf_puts(out, "    let mut _v: ");
        seed_buf_puts(out, ts);
        seed_buf_puts(out, " = y\n");
        for (uint32_t i = plan->step_count; i > 0U; --i) {
            rev_emit_inv_step(u, plan, &plan->steps[i - 1U], out);
        }
        seed_buf_puts(out, "    _v\n}\n\n");

        seed_buf_puts(out, "property \"");
        seed_buf_puts(out, plan->prop_name);
        seed_buf_puts(out, "\" (x: ");
        seed_buf_puts(out, ts);
        seed_buf_puts(out, ") {\n");
        seed_buf_puts(out, "    assert_eq(");
        seed_buf_puts(out, plan->inv_name);
        seed_buf_putc(out, '(');
        seed_buf_puts(out, plan->name);
        seed_buf_puts(out, "(x)), x)\n");
        seed_buf_puts(out, "    assert_eq(");
        seed_buf_puts(out, plan->name);
        seed_buf_putc(out, '(');
        seed_buf_puts(out, plan->inv_name);
        seed_buf_puts(out, "(x)), x)\n}\n");
    } else if (plan->kind == (uint8_t)REV_KIND_FEISTEL_STRUCT) {
        const char *t0 = rev_type_str(plan->ty0_kind);
        const char *t1 = rev_type_str(plan->ty1_kind);
        seed_buf_puts(out, "pub fn ");
        seed_buf_puts(out, plan->inv_name);
        seed_buf_puts(out, "(p: ");
        seed_buf_puts(out, plan->struct_name);
        seed_buf_puts(out, ") -> ");
        seed_buf_puts(out, plan->struct_name);
        seed_buf_puts(out, " {\n");
        seed_buf_puts(out, "    let mut _a: ");
        seed_buf_puts(out, t0);
        seed_buf_puts(out, " = p.");
        seed_buf_puts(out, plan->f0_name);
        seed_buf_putc(out, '\n');
        seed_buf_puts(out, "    let mut _b: ");
        seed_buf_puts(out, t1);
        seed_buf_puts(out, " = p.");
        seed_buf_puts(out, plan->f1_name);
        seed_buf_putc(out, '\n');
        for (uint32_t i = plan->step_count; i > 0U; --i) {
            rev_emit_inv_step(u, plan, &plan->steps[i - 1U], out);
        }
        seed_buf_puts(out, "    ");
        seed_buf_puts(out, plan->struct_name);
        seed_buf_puts(out, " { ");
        seed_buf_puts(out, plan->f0_name);
        seed_buf_puts(out, ": _a, ");
        seed_buf_puts(out, plan->f1_name);
        seed_buf_puts(out, ": _b }\n}\n\n");

        seed_buf_puts(out, "property \"");
        seed_buf_puts(out, plan->prop_name);
        seed_buf_puts(out, "\" (a: ");
        seed_buf_puts(out, t0);
        seed_buf_puts(out, ", b: ");
        seed_buf_puts(out, t1);
        seed_buf_puts(out, ") {\n");
        seed_buf_puts(out, "    let p = ");
        seed_buf_puts(out, plan->struct_name);
        seed_buf_puts(out, " { ");
        seed_buf_puts(out, plan->f0_name);
        seed_buf_puts(out, ": a, ");
        seed_buf_puts(out, plan->f1_name);
        seed_buf_puts(out, ": b }\n");
        seed_buf_puts(out, "    let q = ");
        seed_buf_puts(out, plan->inv_name);
        seed_buf_putc(out, '(');
        seed_buf_puts(out, plan->name);
        seed_buf_puts(out, "(p))\n");
        seed_buf_puts(out, "    let r = ");
        seed_buf_puts(out, plan->name);
        seed_buf_putc(out, '(');
        seed_buf_puts(out, plan->inv_name);
        seed_buf_puts(out, "(p))\n");
        seed_buf_puts(out, "    assert_eq(q.");
        seed_buf_puts(out, plan->f0_name);
        seed_buf_puts(out, ", a)\n    assert_eq(q.");
        seed_buf_puts(out, plan->f1_name);
        seed_buf_puts(out, ", b)\n    assert_eq(r.");
        seed_buf_puts(out, plan->f0_name);
        seed_buf_puts(out, ", a)\n    assert_eq(r.");
        seed_buf_puts(out, plan->f1_name);
        seed_buf_puts(out, ", b)\n}\n");
    } else if (plan->kind == (uint8_t)REV_KIND_FEISTEL_PARAMS) {
        const char *t0 = rev_type_str(plan->ty0_kind);
        const char *t1 = rev_type_str(plan->ty1_kind);
        seed_buf_puts(out, "pub fn ");
        seed_buf_puts(out, plan->inv_name);
        seed_buf_puts(out, "(a: ");
        seed_buf_puts(out, t0);
        seed_buf_puts(out, ", b: ");
        seed_buf_puts(out, t1);
        seed_buf_puts(out, ") -> ");
        seed_buf_puts(out, plan->struct_name);
        seed_buf_puts(out, " {\n");
        seed_buf_puts(out, "    let mut _a: ");
        seed_buf_puts(out, t0);
        seed_buf_puts(out, " = a\n");
        seed_buf_puts(out, "    let mut _b: ");
        seed_buf_puts(out, t1);
        seed_buf_puts(out, " = b\n");
        for (uint32_t i = plan->step_count; i > 0U; --i) {
            rev_emit_inv_step(u, plan, &plan->steps[i - 1U], out);
        }
        seed_buf_puts(out, "    ");
        seed_buf_puts(out, plan->struct_name);
        seed_buf_puts(out, " { ");
        seed_buf_puts(out, plan->f0_name);
        seed_buf_puts(out, ": _a, ");
        seed_buf_puts(out, plan->f1_name);
        seed_buf_puts(out, ": _b }\n}\n\n");

        seed_buf_puts(out, "property \"");
        seed_buf_puts(out, plan->prop_name);
        seed_buf_puts(out, "\" (a: ");
        seed_buf_puts(out, t0);
        seed_buf_puts(out, ", b: ");
        seed_buf_puts(out, t1);
        seed_buf_puts(out, ") {\n");
        seed_buf_puts(out, "    let y = ");
        seed_buf_puts(out, plan->name);
        seed_buf_puts(out, "(a, b)\n");
        seed_buf_puts(out, "    let x = ");
        seed_buf_puts(out, plan->inv_name);
        seed_buf_puts(out, "(y.");
        seed_buf_puts(out, plan->f0_name);
        seed_buf_puts(out, ", y.");
        seed_buf_puts(out, plan->f1_name);
        seed_buf_puts(out, ")\n");
        seed_buf_puts(out, "    let z = ");
        seed_buf_puts(out, plan->inv_name);
        seed_buf_puts(out, "(a, b)\n");
        seed_buf_puts(out, "    let w = ");
        seed_buf_puts(out, plan->name);
        seed_buf_puts(out, "(z.");
        seed_buf_puts(out, plan->f0_name);
        seed_buf_puts(out, ", z.");
        seed_buf_puts(out, plan->f1_name);
        seed_buf_puts(out, ")\n");
        seed_buf_puts(out, "    assert_eq(x.");
        seed_buf_puts(out, plan->f0_name);
        seed_buf_puts(out, ", a)\n    assert_eq(x.");
        seed_buf_puts(out, plan->f1_name);
        seed_buf_puts(out, ", b)\n    assert_eq(w.");
        seed_buf_puts(out, plan->f0_name);
        seed_buf_puts(out, ", a)\n    assert_eq(w.");
        seed_buf_puts(out, plan->f1_name);
        seed_buf_puts(out, ", b)\n}\n");
    }
}

static int32_t rev_find_prop_idx(const seed_unit_t *u, const char *prop_name) {
    char dn[SEED_MAX_IDENT];
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        if (!u->fns[fi].is_prop) continue;
        seed_sym_read(u, u->fns[fi].recv_sym, dn, sizeof(dn));
        if (seed_streq(dn, prop_name)) return (int32_t)fi;
    }
    return -1;
}

static const char *rev_kind_str(uint8_t kind) {
    if (kind == (uint8_t)REV_KIND_FEISTEL_STRUCT || kind == (uint8_t)REV_KIND_FEISTEL_PARAMS) {
        return "feistel";
    }
    return "scalar";
}

int seed_rev_cli_main(uint32_t argc, char **argv) {
    if (argc < 2U) {
        puts("Usage: seed rev <in.seed> [--fn <name>] [-o <out_inv.seed>] [--prove]");
        return 1;
    }
    const char *in_path = NULL;
    const char *fn_filter = NULL;
    const char *out_path = NULL;
    bool do_prove = false;

    for (uint32_t i = 1U; i < argc; ++i) {
        if (seed_streq(argv[i], "--fn")) {
            if (i + 1U >= argc) {
                puts("E0500 rev:0 missing value for --fn");
                return 1;
            }
            fn_filter = argv[++i];
        } else if (seed_streq(argv[i], "-o")) {
            if (i + 1U >= argc) {
                puts("E0500 rev:0 missing value for -o");
                return 1;
            }
            out_path = argv[++i];
        } else if (seed_streq(argv[i], "--prove")) {
            do_prove = true;
        } else if (!in_path) {
            in_path = argv[i];
        } else {
            printf("E0500 rev:0 unexpected argument: %s\n", argv[i]);
            return 1;
        }
    }
    if (!in_path) {
        puts("Usage: seed rev <in.seed> [--fn <name>] [-o <out_inv.seed>] [--prove]");
        return 1;
    }

    FILE *fp = fopen(in_path, "rb");
    if (!fp) {
        printf("E0500 rev:0 cannot open %s\n", in_path);
        return 2;
    }
    size_t src_len = fread(g_rev_src, 1U, sizeof(g_rev_src) - 1U, fp);
    fclose(fp);
    if (src_len == 0U) {
        printf("E0500 rev:0 empty source %s\n", in_path);
        return 2;
    }
    g_rev_src[src_len] = '\0';

    seed_memset_s(&g_rev_unit, 0U, sizeof(g_rev_unit));
    (void)seed_parse_source(&g_rev_unit, g_rev_src, src_len);
    (void)seed_air_check_and_erase(&g_rev_unit);
    if (g_rev_unit.diag_count > 0U) {
        printf("E0500 rev:0 input check failed for %s (%u diagnostics)\n",
               in_path, g_rev_unit.diag_count);
        return 2;
    }

    uint32_t plan_cnt = 0U;
    uint32_t fail_cnt = 0U;
    bool matched_filter = false;

    for (uint32_t fi = 0U; fi < g_rev_unit.fn_count; ++fi) {
        const seed_fn_decl_t *fn = &g_rev_unit.fns[fi];
        if (fn->is_test || fn->is_prop) continue;
        char fname[SEED_MAX_IDENT];
        seed_sym_read(&g_rev_unit, fn->name_sym, fname, sizeof(fname));
        if (fn_filter && !seed_streq(fname, fn_filter)) continue;
        matched_filter = true;
        if (plan_cnt >= REV_MAX_FNS) {
            puts("E0503 rev:0 too many functions for single unit");
            return 2;
        }
        g_rev_err[0] = '\0';
        if (rev_analyze_fn(&g_rev_unit, fi, &g_rev_plans[plan_cnt])) {
            plan_cnt++;
        } else {
            printf("%s\n", g_rev_err[0] ? g_rev_err : "E0502 rev:0 non-bijective function");
            fail_cnt++;
        }
    }

    if (fn_filter && !matched_filter) {
        printf("E0500 rev:0 function '%s' not found in %s\n", fn_filter, in_path);
        return 2;
    }
    if (fail_cnt > 0U) {
        return 2;
    }
    if (plan_cnt == 0U) {
        printf("E0500 rev:0 no invertible functions found in %s\n", in_path);
        return 2;
    }

    seed_buf_t ob;
    seed_buf_init(&ob, g_rev_out, sizeof(g_rev_out));
    seed_buf_puts(&ob, g_rev_src);
    if (src_len > 0U && g_rev_src[src_len - 1U] != '\n') {
        seed_buf_putc(&ob, '\n');
    }
    for (uint32_t pi = 0U; pi < plan_cnt; ++pi) {
        rev_emit_inverse_and_prop(&g_rev_unit, &g_rev_plans[pi], &ob);
    }
    if (ob.overflow) {
        puts("E0503 rev:0 output buffer overflow");
        return 2;
    }

    if (out_path) {
        FILE *ofp = fopen(out_path, "wb");
        if (!ofp) {
            printf("E0500 rev:0 cannot write %s\n", out_path);
            return 2;
        }
        size_t wn = fwrite(ob.buf, 1U, ob.len, ofp);
        fclose(ofp);
        if (wn != ob.len) {
            printf("E0500 rev:0 short write to %s\n", out_path);
            return 2;
        }
    }

    if (do_prove) {
        seed_memset_s(&g_rev_out_unit, 0U, sizeof(g_rev_out_unit));
        (void)seed_parse_source(&g_rev_out_unit, ob.buf, ob.len);
        (void)seed_air_check_and_erase(&g_rev_out_unit);
        if (g_rev_out_unit.diag_count > 0U) {
            printf("E0504 rev:0 synthesized inverse failed check (%u diagnostics)\n",
                   g_rev_out_unit.diag_count);
            for (uint32_t di = 0U; di < g_rev_out_unit.diag_count; ++di) {
                printf("  E%04u %s:%u %s\n",
                       (unsigned)g_rev_out_unit.diags[di].code,
                       g_rev_out_unit.diags[di].subject,
                       g_rev_out_unit.diags[di].line,
                       g_rev_out_unit.diags[di].msg);
            }
            return 2;
        }
        for (uint32_t pi = 0U; pi < plan_cnt; ++pi) {
            const rev_plan_t *pl = &g_rev_plans[pi];
            int32_t pfi = rev_find_prop_idx(&g_rev_out_unit, pl->prop_name);
            if (pfi < 0) {
                printf("E0504 %s:0 roundtrip property '%s' missing\n", pl->name, pl->prop_name);
                return 2;
            }
            seed_smt_prop_res_t res;
            int32_t st = seed_smt_prove_prop_guarded(&g_rev_out_unit, (uint32_t)pfi,
                                                     NULL, 0U, &res);
            if (st != 0) {
                printf("E0505 %s:0 bijectivity proof failed (status=%d)\n", pl->name, st);
                return 2;
            }
            printf("REV_OK fn=%s inv=%s steps=%u kind=%s proved=1\n",
                   pl->name, pl->inv_name, pl->step_count, rev_kind_str(pl->kind));
        }
    } else {
        for (uint32_t pi = 0U; pi < plan_cnt; ++pi) {
            const rev_plan_t *pl = &g_rev_plans[pi];
            printf("REV_OK fn=%s inv=%s steps=%u kind=%s proved=0\n",
                   pl->name, pl->inv_name, pl->step_count, rev_kind_str(pl->kind));
        }
    }
    return 0;
}
