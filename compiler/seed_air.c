/* SPDX-License-Identifier: MIT */
#include "seed_common.h"

/* ============================================================================
 * SEED_AIR — Static Checker & Representation-Erasure Pass (Zero Heap)
 * ============================================================================
 * Enforces all Auditor-internalized constraints before emission:
 *   - E0201: Secret<T> forbidden inside if/match condition
 *   - E0202: GPU barrier() forbidden inside Lane<bool> control flow
 *   - E0205: Scaled<T, E1> vs Scaled<T, E2> scale mismatch
 *   - E0207: cell64 must be exactly 64 bytes with strict natural alignment
 *   - E0208: non-exhaustive match (missing '_' wildcard or bool arm)
 *   - E0209: unknown struct type or field in struct literal
 *   - E0301: Shift amount out of Shift<W> range
 *   - E0302: Array index may exceed Vector<T, N> bound
 *   - E0303: Unsigned logical `>>` forbidden on signed i64 / Scaled<i64, E>
 *   - E0401: Observe/project called without `needs [Observe]`
 *   - E0402: Entropy called without `needs [Entropy]`
 *   - E0403: Layer 2 HostIO/Gpu/ext_f32/ext_f64 leaked into Layer 0/1
 *   - E0412: Nonlinear/comparison Magic ops exceed declared `Magic(k)` cap
 *   - E0501: Cyclic function call graph detected (must be DAG)
 *   - E0601: Unbounded recursion detected / stack > 8192B
 * ============================================================================ */

typedef struct {
    uint8_t ty;
    uint8_t bw;
    uint8_t basis_ring;
    uint8_t is_signed;
    uint8_t is_scaled;
    uint8_t is_fin;
    uint8_t is_secret;
    uint8_t is_lane;
    uint8_t is_mut;
    uint8_t elem_ty;
    uint8_t is_period;
    uint8_t is_gauge;
    int16_t scale_exp;
    uint32_t period_exp;
    uint32_t aux;
    uint32_t type_idx;
} seed_inferred_t;

static seed_inferred_t g_node_ty[SEED_MAX_SKEL];
static seed_inferred_t g_local_ty[64];

/* --- Seed v5.1 Landauer Erasure Accounting & Holographic Scale Gate --- */
#define ANC_UNINIT 0U
#define ANC_ZERO   1U
#define ANC_CHAIN  2U
#define ANC_DIRTY  3U
#define ANC_MAX_STACK 8U

typedef struct {
    uint8_t state;
    uint8_t is_param;
    uint8_t is_arena;
    uint8_t declared;
    uint8_t uncomputed_clean;
    uint8_t depth;
    uint8_t step_op[ANC_MAX_STACK]; /* 1=XOR, 2=ADD, 3=SUB */
    uint8_t pad[2];
    uint32_t width_bits;
    uint64_t step_hash[ANC_MAX_STACK];
    uint64_t step_deps[ANC_MAX_STACK];
} air_anc_t;

static air_anc_t g_anc[64];
static uint32_t g_air_erase_used = 0U;
static uint32_t g_air_base_erase = 0U;
static uint32_t g_air_step_erase = 0U;
static bool g_air_in_bennett = false;
static bool g_air_scale_gt_zero = false;
static int64_t g_air_scale_arm_val = -1;
static uint32_t g_air_scale_param = UINT32_C(0xFFFFFFFF);
static uint32_t g_air_self_calls = 0U;

static uint32_t air_sat_add_u32(uint32_t a, uint32_t b) {
    uint32_t s = a + b;
    return (s < a) ? UINT32_C(0xFFFFFFFF) : s;
}

static uint32_t air_popcnt_u64(uint64_t x) {
    uint32_t c = 0U;
    while (x != UINT64_C(0)) {
        x &= (x - UINT64_C(1));
        c++;
    }
    return c;
}

static uint32_t air_ctz_u64(uint64_t x) {
    if (x == UINT64_C(0)) return 64U;
    uint32_t c = 0U;
    while ((x & UINT64_C(1)) == UINT64_C(0)) {
        x >>= 1U;
        c++;
    }
    return c;
}

static uint32_t air_ty_width_bits(const seed_inferred_t *t) {
    if (!t) return 64U;
    if (t->ty == (uint8_t)SEED_TY_BOOL) return 1U;
    if (t->ty == (uint8_t)SEED_TY_R4) return 128U;
    if (t->ty == (uint8_t)SEED_TY_ARENA) return t->aux * 8U;
    if (t->bw > 0U) return (uint32_t)t->bw;
    return 64U;
}

static void air_charge_erase(const seed_fn_decl_t *fn, uint32_t bits) {
    if (bits == 0U || g_air_in_bennett) return;
    g_air_erase_used = air_sat_add_u32(g_air_erase_used, bits);
    if (fn && (fn->effect_mask & SEED_EFF_SCALE) != 0U) {
        if (g_air_scale_gt_zero) {
            g_air_step_erase = air_sat_add_u32(g_air_step_erase, bits);
        } else {
            g_air_base_erase = air_sat_add_u32(g_air_base_erase, bits);
        }
    }
}

static void air_anc_invalidate_deps(uint32_t mutated_lidx) {
    if (mutated_lidx >= 64U) return;
    uint64_t bit = UINT64_C(1) << mutated_lidx;
    for (uint32_t i = 0U; i < 64U; ++i) {
        if (i == mutated_lidx || g_anc[i].state != ANC_CHAIN) continue;
        for (uint32_t d = 0U; d < g_anc[i].depth; ++d) {
            if ((g_anc[i].step_deps[d] & bit) != UINT64_C(0)) {
                g_anc[i].state = ANC_DIRTY;
                g_anc[i].depth = 0U;
                break;
            }
        }
    }
}

static void air_anc_mark_dirty_node(const seed_unit_t *u, uint32_t node) {
    uint32_t bn = node;
    while (bn > 0U && bn < u->skel_count && u->skel[bn].op == SEED_OP_NOP) {
        bn = u->skel[bn].a;
    }
    if (bn > 0U && bn < u->skel_count && u->skel[bn].op == SEED_OP_BVAR &&
        u->skel[bn].a < 64U) {
        uint32_t li = u->skel[bn].a;
        g_anc[li].state = ANC_DIRTY;
        g_anc[li].depth = 0U;
        g_anc[li].uncomputed_clean = 0U;
        air_anc_invalidate_deps(li);
    }
}

static void air_anc_merge(air_anc_t dst[64], const air_anc_t other[64]) {
    for (uint32_t ai = 0U; ai < 64U; ++ai) {
        bool same = (dst[ai].state == other[ai].state && dst[ai].depth == other[ai].depth);
        if (same && dst[ai].state == ANC_CHAIN) {
            for (uint32_t d = 0U; d < dst[ai].depth && d < ANC_MAX_STACK; ++d) {
                if (dst[ai].step_op[d] != other[ai].step_op[d] ||
                    dst[ai].step_hash[d] != other[ai].step_hash[d] ||
                    dst[ai].step_deps[d] != other[ai].step_deps[d]) {
                    same = false;
                    break;
                }
            }
        }
        if (!same) {
            if (dst[ai].declared) dst[ai].state = ANC_DIRTY;
            dst[ai].depth = 0U;
        }
        if (dst[ai].uncomputed_clean != other[ai].uncomputed_clean) {
            dst[ai].uncomputed_clean = 0U;
        }
    }
}

static bool air_anc_expr_hash_deps(const seed_unit_t *u, uint32_t node, uint32_t depth,
                                   uint64_t *hash_io, uint64_t *deps_io) {
    if (!u || node == 0U || node >= u->skel_count || depth > 64U) return false;
    const seed_skel_node_t *n = &u->skel[node];
    const uint64_t prime = UINT64_C(0x00000100000001B3);
    if (n->op == SEED_OP_NOP) {
        return air_anc_expr_hash_deps(u, n->a, depth + 1U, hash_io, deps_io);
    }
    if (n->op == SEED_OP_OBSERVE || n->op == SEED_OP_OBSERVE_PERIOD ||
        n->op == SEED_OP_ENTROPY || n->op == SEED_OP_CALL ||
        n->op == SEED_OP_ASSIGN || n->op == SEED_OP_FIELD_SET ||
        n->op == SEED_OP_INDEX_SET || n->op == SEED_OP_SLICE_COPY ||
        n->op == SEED_OP_SLICE_STORE_U32 || n->op == SEED_OP_SLICE_STORE_U64 ||
        n->op == SEED_OP_R4_STORE ||
        n->op == SEED_OP_UNCOMPUTE || n->op == SEED_OP_IF ||
        n->op == SEED_OP_MATCH || n->op == SEED_OP_MATCH_ARM ||
        n->op == SEED_OP_STRUCT_LIT || n->op == SEED_OP_ARRAY_LIT ||
        n->op == SEED_OP_LET || n->op == SEED_OP_STEP ||
        n->op == SEED_OP_PROVIDE_SCOPE || n->op == SEED_OP_FN_REF ||
        n->op == SEED_OP_BARRIER || n->op == SEED_OP_RET ||
        n->op == SEED_OP_BLOCK) {
        return false;
    }
    *hash_io = (*hash_io ^ (uint64_t)n->op) * prime;
    *hash_io = (*hash_io ^ (uint64_t)n->flags) * prime;
    if (n->op == SEED_OP_CONST || n->op == SEED_OP_BOOL) {
        *hash_io = (*hash_io ^ (uint64_t)n->a) * prime;
        *hash_io = (*hash_io ^ (uint64_t)n->b) * prime;
        return true;
    }
    if (n->op == SEED_OP_BVAR) {
        *hash_io = (*hash_io ^ (uint64_t)n->a) * prime;
        if (n->a < 64U) *deps_io |= (UINT64_C(1) << n->a);
        return n->a < 64U;
    }
    if (n->op == SEED_OP_MUL_SHR || n->op == SEED_OP_SELECT || n->op == SEED_OP_SLICE_SUB) {
        return air_anc_expr_hash_deps(u, n->a, depth + 1U, hash_io, deps_io) &&
               air_anc_expr_hash_deps(u, n->b, depth + 1U, hash_io, deps_io) &&
               air_anc_expr_hash_deps(u, n->c, depth + 1U, hash_io, deps_io);
    }
    if (n->op == SEED_OP_RESCALE) {
        *hash_io = (*hash_io ^ (uint64_t)n->b) * prime;
        return air_anc_expr_hash_deps(u, n->a, depth + 1U, hash_io, deps_io);
    }
    if (n->op == SEED_OP_NEG || n->op == SEED_OP_BNOT || n->op == SEED_OP_LNOT ||
        n->op == SEED_OP_CLZ || n->op == SEED_OP_CTZ || n->op == SEED_OP_POPCNT ||
        n->op == SEED_OP_SLICE_LEN) {
        return air_anc_expr_hash_deps(u, n->a, depth + 1U, hash_io, deps_io);
    }
    if (n->op == SEED_OP_FIELD_GET) {
        *hash_io = (*hash_io ^ (uint64_t)n->b) * prime;
        return air_anc_expr_hash_deps(u, n->a, depth + 1U, hash_io, deps_io);
    }
    if (n->a != 0U && !air_anc_expr_hash_deps(u, n->a, depth + 1U, hash_io, deps_io)) {
        return false;
    }
    if (n->b != 0U && !air_anc_expr_hash_deps(u, n->b, depth + 1U, hash_io, deps_io)) {
        return false;
    }
    return true;
}

static bool air_match_rev_assign(const seed_unit_t *u, uint32_t lidx, uint32_t rhs,
                                 uint8_t *out_rev_op, uint32_t *out_other_expr) {
    if (!u || lidx >= 64U || rhs == 0U || rhs >= u->skel_count) return false;
    const seed_skel_node_t *rn = &u->skel[rhs];
    if (rn->op == SEED_OP_NOP) {
        return air_match_rev_assign(u, lidx, rn->a, out_rev_op, out_other_expr);
    }
    uint8_t rev_op = 0U;
    bool comm = false;
    if (rn->op == SEED_OP_BXOR || rn->op == SEED_OP_R4_XOR) { rev_op = 1U; comm = true; }
    else if (rn->op == SEED_OP_ADD || rn->op == SEED_OP_ADD_WRAP ||
             rn->op == SEED_OP_R4_ADD) { rev_op = 2U; comm = true; }
    else if (rn->op == SEED_OP_SUB || rn->op == SEED_OP_SUB_WRAP) { rev_op = 3U; comm = false; }
    if (rev_op != 0U) {
        if (rn->a > 0U && rn->a < u->skel_count && u->skel[rn->a].op == SEED_OP_BVAR &&
            u->skel[rn->a].a == lidx) {
            *out_rev_op = rev_op;
            *out_other_expr = rn->b;
            return true;
        }
        if (comm && rn->b > 0U && rn->b < u->skel_count && u->skel[rn->b].op == SEED_OP_BVAR &&
            u->skel[rn->b].a == lidx) {
            *out_rev_op = rev_op;
            *out_other_expr = rn->a;
            return true;
        }
    }
    bool is_rot_or_shuf = (rn->op == SEED_OP_ROTL || rn->op == SEED_OP_ROTR ||
                           rn->op == SEED_OP_R4_ROTL || rn->op == SEED_OP_R4_ROTR ||
                           rn->op == SEED_OP_R4_SHUF);
    if ((rn->op == SEED_OP_NEG || rn->op == SEED_OP_BNOT || is_rot_or_shuf) &&
        rn->a > 0U && rn->a < u->skel_count && u->skel[rn->a].op == SEED_OP_BVAR &&
        u->skel[rn->a].a == lidx) {
        *out_rev_op = 4U; /* self-bijection (not tracked back to zero unless paired) */
        *out_other_expr = is_rot_or_shuf ? rn->b : 0U;
        return true;
    }
    if (is_rot_or_shuf && rn->a > 0U && rn->a < u->skel_count) {
        uint8_t inner_op = 0U;
        uint32_t inner_other = 0U;
        if (air_match_rev_assign(u, lidx, rn->a, &inner_op, &inner_other) &&
            inner_op >= 1U && inner_op <= 3U) {
            uint64_t sh_h = UINT64_C(0xCBF29CE484222325);
            uint64_t sh_deps = UINT64_C(0);
            if (air_anc_expr_hash_deps(u, rn->b, 0U, &sh_h, &sh_deps) &&
                (sh_deps & (UINT64_C(1) << lidx)) == UINT64_C(0)) {
                *out_rev_op = 5U; /* composed bijection (e.g. r4_rotl(r4_xor(d, a), 16)) */
                *out_other_expr = inner_other;
                return true;
            }
        }
    }
    return false;
}

static bool const_val_u64(const seed_unit_t *u, uint32_t node, uint64_t *out);

static bool air_is_zero_r4(const seed_unit_t *u, uint32_t node) {
    while (node > 0U && node < u->skel_count && u->skel[node].op == SEED_OP_NOP) {
        node = u->skel[node].a;
    }
    if (!u || node == 0U || node >= u->skel_count || u->skel[node].op != SEED_OP_R4_PACK) {
        return false;
    }
    uint32_t cur = u->skel[node].a;
    for (uint32_t i = 0U; i < 4U; ++i) {
        if (cur == 0U || cur >= u->skel_count) return false;
        uint32_t en = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
        uint64_t v = UINT64_C(1);
        if (!const_val_u64(u, en, &v) || (v & UINT64_C(0xFFFFFFFF)) != UINT64_C(0)) {
            return false;
        }
        cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
    }
    return true;
}

static bool air_node_is_bvar(const seed_unit_t *u, uint32_t node, uint32_t target_lidx) {
    while (node > 0U && node < u->skel_count && u->skel[node].op == SEED_OP_NOP) {
        node = u->skel[node].a;
    }
    return (node > 0U && node < u->skel_count && u->skel[node].op == SEED_OP_BVAR &&
            u->skel[node].a == target_lidx);
}

static bool const_val_u64(const seed_unit_t *u, uint32_t node, uint64_t *out);

static int air_cond_tests_scale_zero(const seed_unit_t *u, uint32_t cond, uint32_t sp) {
    /* Returns: 1 if cond implies (d == 0), -1 if cond implies (d != 0), 0 otherwise */
    if (!u || sp >= 64U || cond == 0U || cond >= u->skel_count) return 0;
    const seed_skel_node_t *cn = &u->skel[cond];
    while (cn->op == SEED_OP_NOP && cn->a > 0U && cn->a < u->skel_count) {
        cond = cn->a;
        cn = &u->skel[cond];
    }
    uint64_t cv = 0U;
    if (cn->op == SEED_OP_CMP_EQ) {
        if (air_node_is_bvar(u, cn->a, sp) && const_val_u64(u, cn->b, &cv) && cv == 0U) return 1;
        if (air_node_is_bvar(u, cn->b, sp) && const_val_u64(u, cn->a, &cv) && cv == 0U) return 1;
    } else if (cn->op == SEED_OP_CMP_NE) {
        if (air_node_is_bvar(u, cn->a, sp) && const_val_u64(u, cn->b, &cv) && cv == 0U) return -1;
        if (air_node_is_bvar(u, cn->b, sp) && const_val_u64(u, cn->a, &cv) && cv == 0U) return -1;
    } else if (cn->op == SEED_OP_CMP_GT) {
        if (air_node_is_bvar(u, cn->a, sp) && const_val_u64(u, cn->b, &cv) && cv == 0U) return -1;
    } else if (cn->op == SEED_OP_CMP_LT) {
        if (air_node_is_bvar(u, cn->b, sp) && const_val_u64(u, cn->a, &cv) && cv == 0U) return -1;
    }
    return 0;
}

static uint32_t air_find_tail_ret_bvar(const seed_unit_t *u, uint32_t node) {
    uint32_t cur = node;
    for (uint32_t i = 0U; i < 64U && cur > 0U && cur < u->skel_count; ++i) {
        uint8_t op = u->skel[cur].op;
        if (op == SEED_OP_BLOCK) {
            cur = u->skel[cur].b;
        } else if (op == SEED_OP_NOP || op == SEED_OP_RET) {
            cur = u->skel[cur].a;
        } else if (op == SEED_OP_BVAR) {
            return u->skel[cur].a;
        } else {
            break;
        }
    }
    return UINT32_C(0xFFFFFFFF);
}

static uint32_t align_up_u32(uint32_t off, uint32_t al) {
    if (al <= 1U) {
        return off;
    }
    uint32_t rem = off & (al - 1U);
    return (rem == 0U) ? off : (off + (al - rem));
}

static bool ty_is_signed(uint8_t ty) {
    return ty == (uint8_t)SEED_TY_I8 || ty == (uint8_t)SEED_TY_I16 ||
           ty == (uint8_t)SEED_TY_I32 || ty == (uint8_t)SEED_TY_I64 ||
           ty == (uint8_t)SEED_TY_I128 || ty == (uint8_t)SEED_TY_SCALED ||
           ty == (uint8_t)SEED_TY_PERIOD || ty == (uint8_t)SEED_TY_GAUGE;
}

static uint32_t log2_pow2_u32(uint32_t n) {
    uint32_t k = 0U;
    uint32_t v = n;
    while (v > 1U && k < 31U) {
        v >>= 1U;
        k++;
    }
    return k;
}

static bool const_val_u64(const seed_unit_t *u, uint32_t node, uint64_t *out) {
    if (!u || node == 0U || node >= u->skel_count) {
        return false;
    }
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_CONST) {
        *out = (uint64_t)n->a | ((uint64_t)n->b << 32U);
        return true;
    }
    if (n->op == SEED_OP_NOP) {
        return const_val_u64(u, n->a, out);
    }
    return false;
}

static bool expr_is_secret(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 64U) {
        return false;
    }
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_BVAR) {
        if ((n->flags & 1U) != 0U) return true;
        if (n->a < 64U && g_local_ty[n->a].is_secret) return true;
        return false;
    }
    if (n->op == SEED_OP_ADD || n->op == SEED_OP_SUB || n->op == SEED_OP_MUL ||
        n->op == SEED_OP_ADD_WRAP || n->op == SEED_OP_SUB_WRAP || n->op == SEED_OP_MUL_WRAP ||
        n->op == SEED_OP_ADD_SAT || n->op == SEED_OP_SUB_SAT ||
        n->op == SEED_OP_BAND || n->op == SEED_OP_BOR || n->op == SEED_OP_BXOR ||
        n->op == SEED_OP_SHL || n->op == SEED_OP_SHR || n->op == SEED_OP_ASHR ||
        n->op == SEED_OP_SYM_SHR || n->op == SEED_OP_ROTL || n->op == SEED_OP_ROTR ||
        n->op == SEED_OP_R4_ADD || n->op == SEED_OP_R4_XOR || n->op == SEED_OP_R4_ROTL ||
        n->op == SEED_OP_R4_ROTR || n->op == SEED_OP_R4_SHUF || n->op == SEED_OP_R4_LANE ||
        n->op == SEED_OP_R4_LOAD ||
        n->op == SEED_OP_CMP_EQ || n->op == SEED_OP_CMP_NE || n->op == SEED_OP_CMP_LT ||
        n->op == SEED_OP_CMP_LE || n->op == SEED_OP_CMP_GT || n->op == SEED_OP_CMP_GE) {
        return expr_is_secret(u, n->a, depth + 1U) || expr_is_secret(u, n->b, depth + 1U);
    }
    if (n->op == SEED_OP_R4_PACK) {
        uint32_t cur = n->a;
        for (uint32_t g = 0U; g < 8U && cur > 0U && cur < u->skel_count; ++g) {
            uint32_t expr = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
            if (expr_is_secret(u, expr, depth + 1U)) return true;
            cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
        }
        return false;
    }
    if (n->op == SEED_OP_MUL_SHR || n->op == SEED_OP_SELECT) {
        return expr_is_secret(u, n->a, depth + 1U) || expr_is_secret(u, n->b, depth + 1U) ||
               expr_is_secret(u, n->c, depth + 1U);
    }
    if (n->op == SEED_OP_NEG || n->op == SEED_OP_BNOT || n->op == SEED_OP_LNOT ||
        n->op == SEED_OP_CLZ || n->op == SEED_OP_CTZ || n->op == SEED_OP_POPCNT ||
        n->op == SEED_OP_RESCALE || n->op == SEED_OP_NOP) {
        return expr_is_secret(u, n->a, depth + 1U);
    }
    if (n->op == SEED_OP_MATCH) {
        return expr_is_secret(u, n->a, depth + 1U);
    }
    return false;
}

static bool expr_is_lane(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 64U) {
        return false;
    }
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_BVAR) {
        if ((n->flags & 2U) != 0U) return true;
        if (n->a < 64U && g_local_ty[n->a].is_lane) return true;
        return false;
    }
    if (n->op == SEED_OP_CMP_LT || n->op == SEED_OP_CMP_GT || n->op == SEED_OP_CMP_EQ ||
        n->op == SEED_OP_CMP_NE || n->op == SEED_OP_CMP_LE || n->op == SEED_OP_CMP_GE ||
        n->op == SEED_OP_LAND || n->op == SEED_OP_LOR) {
        return expr_is_lane(u, n->a, depth + 1U) || expr_is_lane(u, n->b, depth + 1U);
    }
    if (n->op == SEED_OP_LNOT || n->op == SEED_OP_NOP) {
        return expr_is_lane(u, n->a, depth + 1U);
    }
    return false;
}

static void inferred_from_slot(const seed_unit_t *u, uint32_t slot_idx, seed_inferred_t *out) {
    seed_memset_s(out, 0U, sizeof(*out));
    out->type_idx = UINT32_C(0xFFFFFFFF);
    if (!u || slot_idx >= u->slot_count) {
        return;
    }
    const seed_slot_rec_t *s = &u->slots[slot_idx];
    out->ty = s->type_kind;
    out->bw = s->bit_width;
    out->basis_ring = s->basis_ring;
    out->scale_exp = s->scale_exp;
    out->aux = s->aux;
    out->is_signed = ty_is_signed(s->type_kind) ? 1U : 0U;
    out->is_scaled = (s->type_kind == (uint8_t)SEED_TY_SCALED ||
                      s->type_kind == (uint8_t)SEED_TY_PERIOD ||
                      s->type_kind == (uint8_t)SEED_TY_GAUGE) ? 1U : 0U;
    out->is_period = (s->type_kind == (uint8_t)SEED_TY_PERIOD && s->aux != 0U) ? 1U : 0U;
    out->period_exp = (s->type_kind == (uint8_t)SEED_TY_PERIOD) ? s->aux : 0U;
    out->is_gauge = (s->type_kind == (uint8_t)SEED_TY_GAUGE) ? 1U : 0U;
    out->is_fin = (s->type_kind == (uint8_t)SEED_TY_FIN) ? 1U : 0U;
    out->is_secret = (s->type_kind == (uint8_t)SEED_TY_SECRET) ? 1U : 0U;
    out->is_lane = (s->type_kind == (uint8_t)SEED_TY_LANE) ? 1U : 0U;
    if (s->type_kind == (uint8_t)SEED_TY_VECTOR || s->type_kind == (uint8_t)SEED_TY_SLICE) {
        out->elem_ty = s->pad0 > 0U ? s->pad0 : (uint8_t)SEED_TY_U8;
    } else if (s->type_kind == (uint8_t)SEED_TY_ARENA) {
        out->elem_ty = (uint8_t)SEED_TY_U8;
    }
    if (s->type_kind == (uint8_t)SEED_TY_STRUCT || s->type_kind == (uint8_t)SEED_TY_CELL64) {
        out->type_idx = s->aux;
    }
}

static bool check_layouts(seed_unit_t *u) {
    bool ok = true;
    for (uint32_t ti = 0U; ti < u->type_count; ++ti) {
        seed_type_decl_t *td = &u->types[ti];
        if (td->is_alias) {
            continue;
        }
        char tname[SEED_MAX_IDENT];
        seed_sym_read(u, td->name_sym, tname, sizeof(tname));
        uint32_t off = 0U;
        uint32_t max_al = 1U;
        for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
            seed_field_t *f = &td->fields[fi];
            uint32_t elem_sz = 0U;
            uint32_t elem_al = 1U;
            if (f->type_kind == (uint8_t)SEED_TY_VECTOR) {
                elem_sz = (uint32_t)seed_type_size_bytes(f->elem_kind, f->elem_width);
                elem_al = (elem_sz > 8U) ? 8U : elem_sz;
                f->byte_size = elem_sz * (f->array_len > 0U ? f->array_len : 1U);
            } else {
                elem_sz = (uint32_t)seed_type_size_bytes(f->type_kind, f->bit_width);
                elem_al = (elem_sz > 8U) ? 8U : elem_sz;
                f->byte_size = elem_sz;
            }
            f->align = (uint16_t)elem_al;
            if (elem_al > max_al) {
                max_al = elem_al;
            }
            uint32_t aligned = align_up_u32(off, elem_al);
            if (td->is_cell64 && aligned != off) {
                seed_add_diag(u, 207U, f->line, tname, "cell64 implicit pad gap",
                              "reorder fields or add pad");
                ok = false;
            }
            f->byte_offset = aligned;
            off = aligned + f->byte_size;
        }
        td->max_align = max_al;
        td->byte_size = off;
        if (td->is_cell64 && off != 64U) {
            seed_add_diag(u, 207U, td->line, tname, "cell64 size != 64B",
                          "run `seed fix --safe`");
            ok = false;
        }
    }
    return ok;
}

static int32_t find_fn_by_sym(const seed_unit_t *u, uint32_t sym) {
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, sym, target, sizeof(target));
    for (uint32_t i = 0U; i < u->fn_count; ++i) {
        char fn[SEED_MAX_IDENT];
        seed_sym_read(u, u->fns[i].name_sym, fn, sizeof(fn));
        if (seed_streq(fn, target)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static void record_edge(seed_unit_t *u, uint32_t from_fn, uint32_t to_fn) {
    for (uint32_t i = 0U; i < u->edge_count; ++i) {
        if (u->edges[i].from_fn == from_fn && u->edges[i].to_fn == to_fn) {
            return;
        }
    }
    if (u->edge_count < SEED_MAX_EDGES) {
        u->edges[u->edge_count].from_fn = from_fn;
        u->edges[u->edge_count].to_fn = to_fn;
        u->edge_count++;
    }
}

static bool index_in_bounds(const seed_unit_t *u, uint32_t idx_node, uint32_t arr_len) {
    if (arr_len == 0U || idx_node == 0U || idx_node >= u->skel_count) {
        return true;
    }
    uint64_t cv = 0U;
    if (const_val_u64(u, idx_node, &cv)) {
        return cv < (uint64_t)arr_len;
    }
    const seed_inferred_t *it = &g_node_ty[idx_node];
    if (it->is_fin && it->aux <= arr_len) {
        return true;
    }
    const seed_skel_node_t *idx = &u->skel[idx_node];
    if (idx->op == SEED_OP_BAND) {
        uint64_t mask = 0U;
        if (const_val_u64(u, idx->b, &mask) && mask < (uint64_t)arr_len) {
            return true;
        }
    }
    return false;
}

static void lookup_field_type(const seed_unit_t *u, uint32_t base_node, uint32_t fsym,
                              seed_inferred_t *out) {
    seed_memset_s(out, 0U, sizeof(*out));
    out->type_idx = UINT32_C(0xFFFFFFFF);
    if (!u || base_node == 0U || base_node >= u->skel_count) {
        return;
    }
    uint32_t tidx = g_node_ty[base_node].type_idx;
    if (tidx >= u->type_count) {
        return;
    }
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, fsym, target, sizeof(target));
    const seed_type_decl_t *td = &u->types[tidx];
    for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
        char fn[SEED_MAX_IDENT];
        seed_sym_read(u, td->fields[fi].name_sym, fn, sizeof(fn));
        if (seed_streq(fn, target)) {
            const seed_field_t *f = &td->fields[fi];
            out->ty = f->type_kind;
            out->bw = f->bit_width;
            out->scale_exp = f->scale_exp;
            out->aux = f->array_len;
            out->is_signed = ty_is_signed(f->type_kind) ? 1U : 0U;
            out->is_scaled = (f->type_kind == (uint8_t)SEED_TY_SCALED) ? 1U : 0U;
            out->is_secret = f->is_secret;
            if (f->type_kind == (uint8_t)SEED_TY_STRUCT ||
                f->type_kind == (uint8_t)SEED_TY_CELL64) {
                out->type_idx = f->type_ref;
            }
            return;
        }
    }
}

static void check_scale_match(seed_unit_t *u, uint32_t ln, const char *fname,
                              const seed_inferred_t *lt, const seed_inferred_t *rt,
                              seed_inferred_t *out) {
    if (lt->is_scaled && rt->is_scaled && lt->scale_exp != rt->scale_exp) {
        seed_add_diag(u, 205U, ln, fname, "Scaled exponent mismatch",
                      "use rescale(x, E)");
    }
    if (lt->is_scaled) {
        out->is_scaled = 1U;
        out->scale_exp = lt->scale_exp;
        out->ty = SEED_TY_SCALED;
        out->is_signed = 1U;
    } else if (rt->is_scaled) {
        out->is_scaled = 1U;
        out->scale_exp = rt->scale_exp;
        out->ty = SEED_TY_SCALED;
        out->is_signed = 1U;
    }
}

static void check_node(seed_unit_t *u, uint32_t fn_idx, uint32_t node, bool in_lane_branch,
                       uint32_t depth, uint32_t *magic_used, uint32_t *local_stack_bytes) {
    if (!u || node == 0U || node >= u->skel_count) {
        return;
    }
    if (depth > 200U) {
        seed_fn_decl_t *df = &u->fns[fn_idx];
        char dfn[SEED_MAX_IDENT];
        seed_sym_read(u, df->name_sym, dfn, sizeof(dfn));
        seed_add_diag(u, 602U, df->line, dfn, "AST nesting depth > 200",
                      "extract helper function");
        return;
    }
    uint32_t next_depth = (depth & UINT32_C(0xFF)) + 1U;
    seed_fn_decl_t *fn = &u->fns[fn_idx];
    char fname[SEED_MAX_IDENT];
    seed_sym_read(u, fn->name_sym, fname, sizeof(fname));
    seed_skel_node_t *n = &u->skel[node];
    seed_inferred_t *nt = &g_node_ty[node];
    seed_memset_s(nt, 0U, sizeof(*nt));
    nt->type_idx = UINT32_C(0xFFFFFFFF);

    switch ((seed_op_t)n->op) {
    case SEED_OP_NOP:
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        *nt = g_node_ty[n->a];
        return;
    case SEED_OP_CONST:
        nt->ty = SEED_TY_I64;
        nt->bw = 64U;
        nt->is_signed = 0U; /* neutral integer literal */
        nt->is_scaled = 0U;
        return;
    case SEED_OP_BOOL:
        nt->ty = SEED_TY_BOOL;
        nt->bw = 8U;
        return;
    case SEED_OP_BVAR:
        if (n->a < 64U && g_local_ty[n->a].ty != SEED_TY_NONE) {
            *nt = g_local_ty[n->a];
        } else {
            inferred_from_slot(u, n->slot_idx, nt);
        }
        return;
    case SEED_OP_ARG: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if (n->b != 0U) {
            check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        }
        *nt = g_node_ty[n->a];
        return;
    }
    case SEED_OP_ARRAY_LIT: {
        if (n->c == 1U) {
            check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        } else {
            uint32_t cur = n->a;
            uint32_t guard = 0U;
            while (cur > 0U && cur < u->skel_count && guard < 256U) {
                check_node(u, fn_idx, u->skel[cur].a, in_lane_branch, depth + 1U, magic_used,
                           local_stack_bytes);
                cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
                guard++;
            }
        }
        nt->ty = SEED_TY_VECTOR;
        nt->aux = n->b;
        return;
    }
    case SEED_OP_IF: {
        uint32_t ln = n->c >> 16U;
        uint32_t el = n->c & 0xFFFFU;
        if (expr_is_secret(u, n->a, 0U)) {
            seed_add_diag(u, 201U, ln > 0U ? ln : fn->line, fname, "Secret<T> in branch",
                          "use mux(cond, a, b)");
        }
        bool next_lane = in_lane_branch || expr_is_lane(u, n->a, 0U);
        (*magic_used)++;
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        int sc_test = ((fn->effect_mask & SEED_EFF_SCALE) != 0U && g_air_scale_param < 64U)
                          ? air_cond_tests_scale_zero(u, n->a, g_air_scale_param)
                          : 0;
        bool saved_gt = g_air_scale_gt_zero;
        int64_t saved_av = g_air_scale_arm_val;
        air_anc_t saved_anc[64];
        seed_memcpy_s(saved_anc, g_anc, sizeof(g_anc));
        if (sc_test == 1) {
            g_air_scale_gt_zero = false;
            g_air_scale_arm_val = 0;
        } else if (sc_test == -1) {
            g_air_scale_gt_zero = true;
            g_air_scale_arm_val = -1;
        }
        check_node(u, fn_idx, n->b, next_lane, depth + 1U, magic_used, local_stack_bytes);
        air_anc_t then_anc[64];
        seed_memcpy_s(then_anc, g_anc, sizeof(g_anc));
        seed_memcpy_s(g_anc, saved_anc, sizeof(g_anc));
        if (sc_test == 1) {
            g_air_scale_gt_zero = true;
            g_air_scale_arm_val = -1;
        } else if (sc_test == -1) {
            g_air_scale_gt_zero = false;
            g_air_scale_arm_val = 0;
        } else {
            g_air_scale_gt_zero = saved_gt;
            g_air_scale_arm_val = saved_av;
        }
        check_node(u, fn_idx, el, next_lane, depth + 1U, magic_used, local_stack_bytes);
        g_air_scale_gt_zero = saved_gt;
        g_air_scale_arm_val = saved_av;
        air_anc_merge(g_anc, then_anc);
        *nt = g_node_ty[n->b];
        if (nt->type_idx == UINT32_C(0xFFFFFFFF) && el != 0U &&
            g_node_ty[el].type_idx != UINT32_C(0xFFFFFFFF)) {
            *nt = g_node_ty[el];
        }
        return;
    }
    case SEED_OP_MATCH: {
        uint32_t ln = n->c > 0U ? n->c : fn->line;
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if (expr_is_secret(u, n->a, 0U) || g_node_ty[n->a].is_secret) {
            seed_add_diag(u, 201U, ln, fname, "Secret<T> in match",
                          "use mux(cond, a) or select");
        }
        bool has_wild = false;
        bool has_true = false;
        bool has_false = false;
        bool got_ty = false;
        uint64_t fin_mask = UINT64_C(0);
        uint64_t fin_seen_hi[64];
        uint32_t fin_seen_hi_cnt = 0U;
        bool is_fin = (g_node_ty[n->a].is_fin != 0U);
        uint32_t fin_k = is_fin ? g_node_ty[n->a].aux : 0U;
        air_anc_t saved_match_anc[64];
        air_anc_t merged_match_anc[64];
        bool has_arm_anc = false;
        seed_memcpy_s(saved_match_anc, g_anc, sizeof(g_anc));
        uint32_t cur = n->b;
        uint32_t guard = 0U;
        while (cur > 0U && cur < u->skel_count && guard < 256U) {
            const seed_skel_node_t *arm = &u->skel[cur];
            if (arm->op != SEED_OP_MATCH_ARM) break;
            if (arm->flags & 1U) {
                has_wild = true;
            } else if (arm->flags & 2U) {
                if (arm->a != 0U) has_true = true;
                else has_false = true;
            } else if (is_fin) {
                if ((arm->flags & 4U) != 0U) {
                    seed_add_diag(u, 208U, ln, fname, "negative fiber in Fin<K> match",
                                  "use fiber in 0..K-1");
                } else if ((arm->flags & 8U) != 0U) {
                    uint64_t cv = 0U;
                    if (const_val_u64(u, arm->a, &cv)) {
                        if (cv >= (uint64_t)fin_k) {
                            seed_add_diag(u, 208U, ln, fname, "unreachable fiber >= Fin<K>",
                                          "use fiber in 0..K-1");
                        } else if (fin_k <= 64U) {
                            uint64_t bit = UINT64_C(1) << (uint32_t)cv;
                            if ((fin_mask & bit) != 0U) {
                                seed_add_diag(u, 208U, ln, fname, "duplicate fiber in Fin<K> match",
                                              "remove duplicate arm");
                            } else {
                                fin_mask |= bit;
                            }
                        } else {
                            bool dup = false;
                            for (uint32_t si = 0U; si < fin_seen_hi_cnt; ++si) {
                                if (fin_seen_hi[si] == cv) { dup = true; break; }
                            }
                            if (dup) {
                                seed_add_diag(u, 208U, ln, fname, "duplicate fiber in Fin<K> match",
                                              "remove duplicate arm");
                            } else if (fin_seen_hi_cnt < 64U) {
                                fin_seen_hi[fin_seen_hi_cnt++] = cv;
                            }
                        }
                    }
                } else {
                    if (arm->a >= fin_k) {
                        seed_add_diag(u, 208U, ln, fname, "unreachable fiber >= Fin<K>",
                                      "use fiber in 0..K-1");
                    } else if (fin_k <= 64U) {
                        uint64_t bit = UINT64_C(1) << arm->a;
                        if ((fin_mask & bit) != 0U) {
                            seed_add_diag(u, 208U, ln, fname, "duplicate fiber in Fin<K> match",
                                          "remove duplicate arm");
                        } else {
                            fin_mask |= bit;
                        }
                    } else {
                        uint64_t cv = (uint64_t)arm->a;
                        bool dup = false;
                        for (uint32_t si = 0U; si < fin_seen_hi_cnt; ++si) {
                            if (fin_seen_hi[si] == cv) { dup = true; break; }
                        }
                        if (dup) {
                            seed_add_diag(u, 208U, ln, fname, "duplicate fiber in Fin<K> match",
                                          "remove duplicate arm");
                        } else if (fin_seen_hi_cnt < 64U) {
                            fin_seen_hi[fin_seen_hi_cnt++] = cv;
                        }
                    }
                }
            }
            if ((arm->flags & 8U) != 0U) {
                check_node(u, fn_idx, arm->a, in_lane_branch, depth + 1U, magic_used,
                           local_stack_bytes);
            }
            bool saved_gt = g_air_scale_gt_zero;
            int64_t saved_av = g_air_scale_arm_val;
            bool match_on_scale = ((fn->effect_mask & SEED_EFF_SCALE) != 0U &&
                                   g_air_scale_param < 64U &&
                                   air_node_is_bvar(u, n->a, g_air_scale_param));
            if (match_on_scale) {
                if (arm->flags & 1U) {
                    if ((fin_mask & UINT64_C(1)) != UINT64_C(0)) {
                        g_air_scale_gt_zero = true;
                        g_air_scale_arm_val = -1;
                    }
                } else if ((arm->flags & 8U) != 0U) {
                    uint64_t acv = 0U;
                    if (const_val_u64(u, arm->a, &acv)) {
                        g_air_scale_gt_zero = (acv > 0U);
                        g_air_scale_arm_val = (int64_t)acv;
                    }
                } else if ((arm->flags & 2U) == 0U && (arm->flags & 4U) == 0U) {
                    g_air_scale_gt_zero = (arm->a > 0U);
                    g_air_scale_arm_val = (int64_t)arm->a;
                }
            }
            seed_memcpy_s(g_anc, saved_match_anc, sizeof(g_anc));
            check_node(u, fn_idx, arm->b, in_lane_branch, depth + 1U, magic_used,
                       local_stack_bytes);
            if (!has_arm_anc) {
                seed_memcpy_s(merged_match_anc, g_anc, sizeof(g_anc));
                has_arm_anc = true;
            } else {
                air_anc_merge(merged_match_anc, g_anc);
            }
            g_air_scale_gt_zero = saved_gt;
            g_air_scale_arm_val = saved_av;
            if (!got_ty && arm->b > 0U && arm->b < u->skel_count) {
                *nt = g_node_ty[arm->b];
                got_ty = true;
            } else if (got_ty && nt->type_idx == UINT32_C(0xFFFFFFFF) &&
                       arm->b > 0U && arm->b < u->skel_count &&
                       g_node_ty[arm->b].type_idx != UINT32_C(0xFFFFFFFF)) {
                *nt = g_node_ty[arm->b];
            }
            cur = arm->c;
            guard++;
        }
        bool is_bool_exhaust = (g_node_ty[n->a].ty == (uint8_t)SEED_TY_BOOL &&
                                has_true && has_false);
        uint64_t fin_full = (fin_k == 64U) ? ~UINT64_C(0)
                            : ((fin_k > 0U && fin_k < 64U) ? ((UINT64_C(1) << fin_k) - UINT64_C(1))
                                                           : UINT64_C(0));
        bool is_fin_exhaust = (is_fin && fin_k > 0U && fin_k <= 64U &&
                               fin_mask == fin_full);
        if (has_arm_anc) {
            if (!has_wild && !is_bool_exhaust && !is_fin_exhaust) {
                air_anc_merge(merged_match_anc, saved_match_anc);
            }
            seed_memcpy_s(g_anc, merged_match_anc, sizeof(g_anc));
        } else {
            seed_memcpy_s(g_anc, saved_match_anc, sizeof(g_anc));
        }
        if (!has_wild && !is_bool_exhaust && !is_fin_exhaust) {
            seed_add_diag(u, 208U, ln, fname,
                          is_fin ? "non-exhaustive Fin<K> fiber match"
                                 : "non-exhaustive match",
                          "add '_' wildcard arm");
        }
        return;
    }
    case SEED_OP_MATCH_ARM:
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        *nt = g_node_ty[n->b];
        return;
    case SEED_OP_STRUCT_LIT: {
        char target[SEED_MAX_IDENT];
        seed_sym_read(u, n->a, target, sizeof(target));
        uint32_t tidx = UINT32_C(0xFFFFFFFF);
        for (uint32_t ti = 0U; ti < u->type_count; ++ti) {
            char tn[SEED_MAX_IDENT];
            seed_sym_read(u, u->types[ti].name_sym, tn, sizeof(tn));
            if (seed_streq(tn, target)) {
                tidx = ti;
                break;
            }
        }
        if (tidx >= u->type_count) {
            seed_add_diag(u, 209U, fn->line, target, "unknown struct type",
                          "declare struct or provide import");
            return;
        }
        const seed_type_decl_t *td = &u->types[tidx];
        n->slot_idx = (uint16_t)tidx;
        n->flags |= 1U;
        uint32_t cur = n->b;
        uint32_t guard = 0U;
        while (cur > 0U && cur < u->skel_count && guard < 64U) {
            const seed_skel_node_t *arg = &u->skel[cur];
            if (arg->op != SEED_OP_ARG) break;
            check_node(u, fn_idx, arg->a, in_lane_branch, depth + 1U, magic_used,
                       local_stack_bytes);
            char fn_str[SEED_MAX_IDENT];
            seed_sym_read(u, arg->c, fn_str, sizeof(fn_str));
            bool found = false;
            for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
                char dfn[SEED_MAX_IDENT];
                seed_sym_read(u, td->fields[fi].name_sym, dfn, sizeof(dfn));
                if (seed_streq(dfn, fn_str)) {
                    found = true;
                    const seed_field_t *f = &td->fields[fi];
                    if (f->type_kind == (uint8_t)SEED_TY_SCALED &&
                        g_node_ty[arg->a].is_scaled &&
                        f->scale_exp != g_node_ty[arg->a].scale_exp) {
                        seed_add_diag(u, 205U, fn->line, fname, "field scale mismatch",
                                      "use rescale(x, E)");
                    }
                    break;
                }
            }
            if (!found) {
                seed_add_diag(u, 209U, fn->line, fn_str, "unknown struct field",
                              "check struct field name");
            }
            cur = arg->b;
            guard++;
        }
        nt->ty = td->is_cell64 ? (uint8_t)SEED_TY_CELL64 : (uint8_t)SEED_TY_STRUCT;
        nt->type_idx = tidx;
        nt->aux = tidx;
        return;
    }
    case SEED_OP_ASSERT_EQ:
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        nt->ty = SEED_TY_BOOL;
        nt->bw = 8U;
        return;
    case SEED_OP_PROVIDE_SCOPE:
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->c, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        *nt = g_node_ty[n->c];
        return;
    case SEED_OP_BARRIER: {
        if (in_lane_branch || n->flags != 0U) {
            seed_add_diag(u, 202U, n->c > 0U ? n->c : fn->line, fname, "barrier() inside Lane branch",
                          "move barrier to Uniform path");
        }
        return;
    }
    case SEED_OP_SHL:
    case SEED_OP_SHR:
    case SEED_OP_ASHR:
    case SEED_OP_SYM_SHR:
    case SEED_OP_ROTL:
    case SEED_OP_ROTR: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if (g_node_ty[n->b].is_secret) {
            seed_add_diag(u, 203U, n->c > 0U ? n->c : fn->line, fname,
                          "Secret<T> as shift/rot amount", "use public shift count");
        }
        uint64_t sh = 0U;
        bool has_sh = const_val_u64(u, n->b, &sh);
        if (n->op != SEED_OP_ROTL && n->op != SEED_OP_ROTR) {
            uint32_t w = air_ty_width_bits(&g_node_ty[n->a]);
            if (has_sh) {
                air_charge_erase(fn, (sh < (uint64_t)w) ? (uint32_t)sh : w);
            } else {
                air_charge_erase(fn, w);
            }
        }
        if (has_sh && sh >= UINT64_C(64)) {
            seed_add_diag(u, 301U, n->c > 0U ? n->c : fn->line, fname, "shift >= 64 UB",
                          "clamp with Shift<64>");
        }
        if (n->op == SEED_OP_SHR && g_node_ty[n->a].is_signed) {
            seed_add_diag(u, 303U, n->c > 0U ? n->c : fn->line, fname, "signed >> forbidden",
                          "use ashr(x, k) or sym_shr(x, k)");
        }
        *nt = g_node_ty[n->a];
        if (nt->is_scaled && has_sh) {
            if (n->op == SEED_OP_SHL) {
                nt->scale_exp = (int16_t)(nt->scale_exp - (int16_t)sh);
            } else if (n->op != SEED_OP_ROTL && n->op != SEED_OP_ROTR) {
                nt->scale_exp = (int16_t)(nt->scale_exp + (int16_t)sh);
            }
        }
        return;
    }
    case SEED_OP_MUL_SHR: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->c, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        uint64_t sh = 0U;
        bool has_sh = const_val_u64(u, n->c, &sh);
        air_charge_erase(fn, has_sh ? ((sh < 64U) ? (uint32_t)sh : 64U) : 64U);
        if (has_sh && sh >= UINT64_C(128)) {
            seed_add_diag(u, 301U, fn->line, fname, "mul_shr shift >= 128 UB",
                          "use shift < 128");
        }
        nt->is_signed = 1U;
        nt->ty = (g_node_ty[n->a].is_scaled || g_node_ty[n->b].is_scaled)
                     ? SEED_TY_SCALED
                     : SEED_TY_I64;
        nt->bw = 64U;
        if (g_node_ty[n->a].is_scaled || g_node_ty[n->b].is_scaled) {
            nt->is_scaled = 1U;
            nt->scale_exp = (int16_t)(g_node_ty[n->a].scale_exp + g_node_ty[n->b].scale_exp +
                                      (has_sh ? (int16_t)sh : 0));
        }
        return;
    }
    case SEED_OP_PERIOD_MUL: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->c, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        uint64_t sh = 0U;
        bool has_sh = const_val_u64(u, n->c, &sh);
        air_charge_erase(fn, has_sh ? ((sh < 64U) ? (uint32_t)sh : 64U) : 64U);
        if (has_sh && sh >= UINT64_C(128)) {
            seed_add_diag(u, 301U, fn->line, fname, "period_mul shift >= 128 UB",
                          "use shift < 128");
        }
        uint32_t pa = g_node_ty[n->a].is_period ? g_node_ty[n->a].period_exp : 0U;
        uint32_t pb = g_node_ty[n->b].is_period ? g_node_ty[n->b].period_exp : 0U;
        uint32_t pr = seed_period_add_exp(pa, pb);
        nt->bw = 64U;
        nt->is_signed = 1U;
        nt->is_scaled = 1U;
        nt->scale_exp = (int16_t)(g_node_ty[n->a].scale_exp + g_node_ty[n->b].scale_exp +
                                  (has_sh ? (int16_t)sh : 0));
        if (pr == 0U) {
            nt->ty = SEED_TY_SCALED;
            nt->is_period = 0U;
            nt->period_exp = 0U;
            if (pa != 0U || pb != 0U) {
                u->basis_cancellations++;
            }
        } else {
            nt->ty = SEED_TY_PERIOD;
            nt->is_period = 1U;
            nt->period_exp = pr;
        }
        /* Canonical AIR lowering: backends only see SEED_OP_MUL_SHR */
        n->op = SEED_OP_MUL_SHR;
        return;
    }
    case SEED_OP_OBSERVE_PERIOD: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        uint32_t pa = g_node_ty[n->a].is_period ? g_node_ty[n->a].period_exp : 0U;
        if (pa == 0U) {
            /* Already cancelled at compile time: erase to exact zero-cost NOP! */
            n->op = SEED_OP_NOP;
            n->b = 0U;
            u->basis_cancellations++;
            *nt = g_node_ty[n->a];
            nt->is_period = 0U;
            nt->period_exp = 0U;
            return;
        }
        if ((fn->effect_mask & SEED_EFF_OBSERVE) == 0U) {
            seed_add_diag(u, 401U, n->c > 0U ? n->c : fn->line, fname,
                          "observe_period needs [Observe]", "add needs [Observe]");
        }
        uint32_t cid = seed_period_collapse_id(pa);
        if (cid == SEED_PCONST_NONE) {
            seed_add_diag(u, 210U, n->c > 0U ? n->c : fn->line, fname,
                          "unsupported period basis for collapse", "cancel to single basis");
        }
        /* Canonical AIR lowering: backends only see SEED_OP_MUL_SHR(a, q48, 48) */
        uint64_t q48 = seed_period_q48_const(cid);
        uint32_t cn_q48 = seed_add_skel(u, SEED_OP_CONST, 0U, 0U,
                                        (uint32_t)q48, (uint32_t)(q48 >> 32U), n->c);
        uint32_t cn_48 = seed_add_skel(u, SEED_OP_CONST, 0U, 0U, 48U, 0U, n->c);
        n->op = SEED_OP_MUL_SHR;
        n->b = cn_q48;
        n->c = cn_48;
        nt->ty = SEED_TY_SCALED;
        nt->bw = 64U;
        nt->is_signed = 1U;
        nt->is_scaled = 1U;
        nt->is_period = 0U;
        nt->period_exp = 0U;
        nt->scale_exp = g_node_ty[n->a].scale_exp;
        return;
    }
    case SEED_OP_GAUGE_READ: {
        if ((fn->effect_mask & SEED_EFF_OBSERVE) == 0U) {
            seed_add_diag(u, 414U, n->c > 0U ? n->c : fn->line, fname,
                          "GaugeConst requires needs [Observe]", "add needs [Observe]");
        }
        int16_t kexp = (int16_t)(int32_t)n->b;
        uint64_t gv = seed_gauge_q48_const(n->a, kexp);
        /* Canonical AIR lowering: backends only see SEED_OP_CONST */
        n->op = SEED_OP_CONST;
        n->a = (uint32_t)gv;
        n->b = (uint32_t)(gv >> 32U);
        nt->ty = SEED_TY_SCALED;
        nt->bw = 64U;
        nt->is_signed = 1U;
        nt->is_scaled = 1U;
        nt->is_gauge = 1U;
        nt->scale_exp = kexp;
        return;
    }
    case SEED_OP_RESCALE: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        int16_t target = (int16_t)(int32_t)n->b;
        int16_t cur = g_node_ty[n->a].scale_exp;
        int32_t diff = (int32_t)cur - (int32_t)target;
        if (diff == 0) {
            n->op = SEED_OP_NOP;
            n->b = 0U;
            u->scale_folds++;
        } else if (diff > 0) {
            if (diff >= 64) {
                seed_add_diag(u, 301U, n->c > 0U ? n->c : fn->line, fname, "rescale shift >= 64",
                              "keep delta < 64");
            } else {
                uint32_t cn = seed_add_skel(u, SEED_OP_CONST, 0U, 0U, (uint32_t)diff, 0U, n->c);
                n->op = SEED_OP_SHL;
                n->b = cn;
                u->scale_folds++;
            }
        } else {
            int32_t rsh = -diff;
            if (rsh >= 64) {
                seed_add_diag(u, 301U, n->c > 0U ? n->c : fn->line, fname, "rescale shift >= 64",
                              "keep delta < 64");
            } else {
                uint32_t cn = seed_add_skel(u, SEED_OP_CONST, 0U, 0U, (uint32_t)rsh, 0U, n->c);
                n->op = SEED_OP_SYM_SHR;
                n->b = cn;
                u->scale_folds++;
            }
        }
        nt->ty = SEED_TY_SCALED;
        nt->bw = 64U;
        nt->is_signed = 1U;
        nt->is_scaled = 1U;
        nt->scale_exp = target;
        return;
    }
    case SEED_OP_CLZ:
    case SEED_OP_CTZ:
    case SEED_OP_POPCNT: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        uint32_t w = air_ty_width_bits(&g_node_ty[n->a]);
        air_charge_erase(fn, (w > 7U) ? (w - 7U) : 0U);
        nt->ty = SEED_TY_U64;
        nt->bw = 64U;
        nt->is_secret = g_node_ty[n->a].is_secret;
        return;
    }
    case SEED_OP_UNCOMPUTE: {
        uint32_t ln = (n->c > 0U) ? n->c : fn->line;
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        uint32_t tn = n->a;
        while (tn > 0U && tn < u->skel_count && u->skel[tn].op == SEED_OP_NOP) {
            tn = u->skel[tn].a;
        }
        if (tn > 0U && tn < u->skel_count && u->skel[tn].op == SEED_OP_BVAR &&
            u->skel[tn].a < 64U && g_anc[u->skel[tn].a].state == ANC_ZERO) {
            uint32_t li = u->skel[tn].a;
            n->flags |= 1U;
            if (!g_anc[li].uncomputed_clean) {
                g_anc[li].uncomputed_clean = 1U;
                fn->clean_ancillas++;
            }
        } else {
            seed_add_diag(u, 416U, ln, fname, "dirty ancilla in uncompute()",
                          "invert ops back to 0 first");
        }
        nt->ty = SEED_TY_U64;
        nt->bw = 64U;
        return;
    }
    case SEED_OP_SELECT: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->c, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        *nt = g_node_ty[n->b];
        if (g_node_ty[n->a].is_secret || g_node_ty[n->c].is_secret) {
            nt->is_secret = 1U;
        }
        return;
    }
    case SEED_OP_OBSERVE:
    case SEED_OP_SUPERPOS_PROJ: {
        if ((fn->effect_mask & SEED_EFF_OBSERVE) == 0U) {
            seed_add_diag(u, 401U, n->c > 0U ? n->c : fn->line, fname, "missing needs [Observe]",
                          "add needs [Observe]");
        }
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if (n->op == SEED_OP_SUPERPOS_PROJ && n->a > 0U && n->a < u->skel_count &&
            u->skel[n->a].op == SEED_OP_SUPERPOS_UNIFORM) {
            /* Algebraic erasure: project(uniform(amp), idx) -> amp */
            uint32_t amp = u->skel[n->a].b;
            n->op = SEED_OP_NOP;
            n->a = amp;
            n->b = 0U;
            u->basis_cancellations++;
            *nt = g_node_ty[amp];
            return;
        }
        *nt = g_node_ty[n->a];
        return;
    }
    case SEED_OP_ENTROPY: {
        if ((fn->effect_mask & SEED_EFF_ENTROPY) == 0U) {
            seed_add_diag(u, 402U, n->c > 0U ? n->c : fn->line, fname, "missing needs [Entropy]",
                          "add needs [Entropy]");
        }
        nt->ty = SEED_TY_U64;
        nt->bw = 64U;
        return;
    }
    case SEED_OP_CALL: {
        char cname[SEED_MAX_IDENT];
        seed_sym_read(u, n->a, cname, sizeof(cname));
        bool is_std_hostio = seed_streq(cname, "host_stdin_read") ||
                             seed_streq(cname, "host_stdout_write") ||
                             seed_streq(cname, "host_workspace");
        if (n->flags == 1U) {
            if (is_std_hostio && (fn->effect_mask & SEED_EFF_HOST_IO) == 0U) {
                seed_add_diag(u, 403U, fn->line, fname, "HostIO leaked into Ring-0",
                              "move to L2 or add HostIO");
            } else if (!is_std_hostio &&
                       (fn->effect_mask & (SEED_EFF_HOST_IO | SEED_EFF_GPU)) == 0U) {
                seed_add_diag(u, 403U, fn->line, fname, "HostIO leaked into L0/L1",
                              "move to L2 or add HostIO");
            }
        }
        int32_t callee = find_fn_by_sym(u, n->a);
        if (callee >= 0) {
            bool same_scale_peer = ((fn->effect_mask & SEED_EFF_SCALE) != 0U &&
                                    (u->fns[callee].effect_mask & SEED_EFF_SCALE) != 0U &&
                                    u->fns[callee].scale_depth_max == fn->scale_depth_max &&
                                    u->fns[callee].scale_param_idx < u->fns[callee].param_count &&
                                    g_air_scale_param < 64U);
            if ((uint32_t)callee == fn_idx || same_scale_peer) {
                if ((fn->effect_mask & SEED_EFF_SCALE) == 0U) {
                    record_edge(u, fn_idx, (uint32_t)callee);
                    seed_add_diag(u, 601U, fn->line, fname, "unbounded recursion banned",
                                  "use step(N) or needs [Scale(L)]");
                } else {
                    g_air_self_calls++;
                    if (!g_air_scale_gt_zero) {
                        seed_add_diag(u, 604U, fn->line, fname,
                                      "unguarded Scale(L) recursion",
                                      "guard with match d { 0 => ... } or if d == 0");
                    }
                    /* Verify strict decrease on callee's scale parameter arg */
                    bool dec_ok = false;
                    uint32_t caller_sp = g_air_scale_param;
                    uint32_t callee_sp = ((uint32_t)callee == fn_idx)
                                             ? g_air_scale_param
                                             : (uint32_t)u->fns[callee].scale_param_idx;
                    uint32_t acur = n->b;
                    uint32_t aidx = 0U;
                    while (acur > 0U && acur < u->skel_count && aidx < 16U) {
                        uint32_t aexpr = (u->skel[acur].op == SEED_OP_ARG) ? u->skel[acur].a : acur;
                        if (aidx == callee_sp) {
                            while (aexpr > 0U && aexpr < u->skel_count &&
                                   u->skel[aexpr].op == SEED_OP_NOP) {
                                aexpr = u->skel[aexpr].a;
                            }
                            if (aexpr > 0U && aexpr < u->skel_count) {
                                const seed_skel_node_t *an = &u->skel[aexpr];
                                uint64_t kv = 0U;
                                if ((an->op == SEED_OP_SUB || an->op == SEED_OP_SUB_WRAP ||
                                     an->op == SEED_OP_SUB_SAT) &&
                                    air_node_is_bvar(u, an->a, caller_sp) &&
                                    const_val_u64(u, an->b, &kv) && kv >= 1U) {
                                    dec_ok = true;
                                } else if (g_air_scale_arm_val > 0 &&
                                           const_val_u64(u, aexpr, &kv) &&
                                           kv < (uint64_t)g_air_scale_arm_val) {
                                    dec_ok = true;
                                }
                            }
                            break;
                        }
                        acur = (u->skel[acur].op == SEED_OP_ARG) ? u->skel[acur].b : 0U;
                        aidx++;
                    }
                    if (!dec_ok) {
                        seed_add_diag(u, 605U, fn->line, fname,
                                      "non-decreasing Scale(L) arg",
                                      "pass d wrap- 1 or d - 1");
                    }
                }
            } else {
                record_edge(u, fn_idx, (uint32_t)callee);
            }
            inferred_from_slot(u, u->fns[callee].ret_slot, nt);
        } else if (n->flags == 1U && seed_streq(cname, "host_workspace")) {
            nt->ty = SEED_TY_SLICE;
            nt->elem_ty = (uint8_t)SEED_TY_U8;
            nt->bw = 8U;
            nt->is_mut = 1U;
            nt->is_signed = 0U;
        } else if (n->flags == 1U) {
            nt->ty = SEED_TY_U64;
            nt->bw = 64U;
            nt->is_signed = 0U;
        }
        if (n->b > 0U && n->b < u->skel_count) {
            check_node(u, fn_idx, n->b, in_lane_branch, next_depth, magic_used, local_stack_bytes);
            if (n->flags == 1U && seed_streq(cname, "host_stdin_read") &&
                (g_node_ty[n->b].ty == SEED_TY_SLICE || g_node_ty[n->b].ty == SEED_TY_ARENA) &&
                !g_node_ty[n->b].is_mut) {
                seed_add_diag(u, 304U, fn->line, fname,
                              "immutable Slice<u8> in host_stdin_read",
                              "mark parameter/local mut");
            }
        }
        return;
    }
    case SEED_OP_CONVOLVE: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        /* In Walsh basis, convolution lowers directly to elementwise wrap* */
        n->op = SEED_OP_MUL_WRAP;
        u->basis_cancellations++;
        *nt = g_node_ty[n->a];
        return;
    }
    case SEED_OP_LIFT3_INV: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if (n->a > 0U && n->a < u->skel_count && u->skel[n->a].op == SEED_OP_LIFT3_FWD) {
            uint64_t p_inv = 0U, p_fwd = 0U;
            bool match = (n->b == 0U && u->skel[n->a].b == 0U) ||
                         (const_val_u64(u, n->b, &p_inv) &&
                          const_val_u64(u, u->skel[n->a].b, &p_fwd) && p_inv == p_fwd);
            if (match) {
                u->basis_cancellations++;
                n->op = SEED_OP_NOP;
                n->a = u->skel[n->a].a;
                n->b = 0U;
            }
        }
        *nt = g_node_ty[n->a];
        return;
    }
    case SEED_OP_FWHT_STEP: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if (n->a > 0U && n->a < u->skel_count && u->skel[n->a].op == SEED_OP_FWHT_STEP) {
            uint32_t inner_x = u->skel[n->a].a;
            uint32_t n_len = (g_node_ty[inner_x].aux > 1U) ? g_node_ty[inner_x].aux : 4U;
            uint32_t l2 = log2_pow2_u32(n_len);
            uint32_t cn = seed_add_skel(u, SEED_OP_CONST, 0U, 0U, l2, 0U, n->c);
            u->basis_cancellations++;
            n->op = SEED_OP_SHL;
            n->a = inner_x;
            n->b = cn;
            *nt = g_node_ty[inner_x];
            return;
        }
        *nt = g_node_ty[n->a];
        return;
    }
    case SEED_OP_SUPERPOS_UNIFORM: {
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        uint32_t sp_n = 4U;
        if (n->a > 0U && n->a < u->skel_count && u->skel[n->a].op == SEED_OP_FN_REF &&
            u->skel[n->a].b > 0U) {
            sp_n = u->skel[n->a].b;
        } else if (n->a >= 2U && n->a <= 1024U) {
            sp_n = n->a;
        }
        nt->ty = SEED_TY_SUPERPOS;
        nt->bw = 64U;
        nt->basis_ring = (uint8_t)(SEED_BASIS_WALSH << 4U);
        nt->aux = sp_n;
        return;
    }
    case SEED_OP_CMP_LT:
    case SEED_OP_CMP_LE:
    case SEED_OP_CMP_GT:
    case SEED_OP_CMP_GE:
    case SEED_OP_CMP_EQ:
    case SEED_OP_CMP_NE: {
        (*magic_used)++;
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_scale_match(u, n->c > 0U ? n->c : fn->line, fname, &g_node_ty[n->a],
                          &g_node_ty[n->b], nt);
        if ((g_node_ty[n->a].is_period || g_node_ty[n->b].is_period) &&
            g_node_ty[n->a].period_exp != g_node_ty[n->b].period_exp) {
            seed_add_diag(u, 210U, n->c > 0U ? n->c : fn->line, fname,
                          "Period basis mismatch", "cancel period or observe_period");
        }
        bool any_uns = (g_node_ty[n->a].ty == SEED_TY_U8 || g_node_ty[n->a].ty == SEED_TY_U16 ||
                        g_node_ty[n->a].ty == SEED_TY_U32 || g_node_ty[n->a].ty == SEED_TY_U64 ||
                        g_node_ty[n->a].ty == SEED_TY_FIN ||
                        g_node_ty[n->a].ty == SEED_TY_SECRET ||
                        g_node_ty[n->a].ty == SEED_TY_GROUPBITS ||
                        g_node_ty[n->b].ty == SEED_TY_U8 || g_node_ty[n->b].ty == SEED_TY_U16 ||
                        g_node_ty[n->b].ty == SEED_TY_U32 || g_node_ty[n->b].ty == SEED_TY_U64 ||
                        g_node_ty[n->b].ty == SEED_TY_FIN ||
                        g_node_ty[n->b].ty == SEED_TY_SECRET ||
                        g_node_ty[n->b].ty == SEED_TY_GROUPBITS);
        bool any_sig = (g_node_ty[n->a].is_signed != 0U || g_node_ty[n->b].is_signed != 0U);
        if (any_uns && !any_sig &&
            (n->op == SEED_OP_CMP_LT || n->op == SEED_OP_CMP_LE ||
             n->op == SEED_OP_CMP_GT || n->op == SEED_OP_CMP_GE)) {
            n->flags |= SEED_CMP_UNSIGNED;
        }
        uint8_t sec = (g_node_ty[n->a].is_secret || g_node_ty[n->b].is_secret) ? 1U : 0U;
        uint8_t lane = (g_node_ty[n->a].is_lane || g_node_ty[n->b].is_lane) ? 1U : 0U;
        air_charge_erase(fn, air_ty_width_bits(&g_node_ty[n->a]));
        nt->ty = SEED_TY_BOOL;
        nt->bw = 8U;
        nt->is_scaled = 0U;
        nt->is_signed = 0U;
        nt->is_secret = sec;
        nt->is_lane = lane;
        return;
    }
    case SEED_OP_BAND:
    case SEED_OP_BOR: {
        (*magic_used)++;
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        uint32_t w = air_ty_width_bits(&g_node_ty[n->a]);
        uint64_t cv = 0U;
        if (const_val_u64(u, n->b, &cv) || const_val_u64(u, n->a, &cv)) {
            uint64_t mask = (w >= 64U) ? ~UINT64_C(0) : ((UINT64_C(1) << w) - UINT64_C(1));
            uint32_t pc = air_popcnt_u64(cv & mask);
            air_charge_erase(fn, (n->op == SEED_OP_BAND) ? (w - pc) : pc);
        } else {
            air_charge_erase(fn, w);
        }
        *nt = g_node_ty[n->a];
        if (g_node_ty[n->b].is_secret) nt->is_secret = 1U;
        if (g_node_ty[n->b].is_lane) nt->is_lane = 1U;
        return;
    }
    case SEED_OP_ADD:
    case SEED_OP_ADD_SAT:
    case SEED_OP_ADD_WRAP:
    case SEED_OP_SUB:
    case SEED_OP_SUB_SAT:
    case SEED_OP_SUB_WRAP: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if (n->op == SEED_OP_ADD_SAT || n->op == SEED_OP_SUB_SAT) {
            air_charge_erase(fn, air_ty_width_bits(&g_node_ty[n->a]));
        }
        *nt = g_node_ty[n->a];
        if (g_node_ty[n->b].is_secret) nt->is_secret = 1U;
        check_scale_match(u, n->c > 0U ? n->c : fn->line, fname, &g_node_ty[n->a],
                          &g_node_ty[n->b], nt);
        if ((g_node_ty[n->a].is_period || g_node_ty[n->b].is_period) &&
            g_node_ty[n->a].period_exp != g_node_ty[n->b].period_exp) {
            seed_add_diag(u, 210U, n->c > 0U ? n->c : fn->line, fname,
                          "Period basis mismatch", "cancel period or observe_period");
        }
        return;
    }
    case SEED_OP_MUL:
    case SEED_OP_MUL_WRAP: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        const seed_inferred_t *lt = &g_node_ty[n->a];
        const seed_inferred_t *rt = &g_node_ty[n->b];
        uint32_t w = air_ty_width_bits(lt);
        uint64_t cv = 0U;
        if ((const_val_u64(u, n->b, &cv) || const_val_u64(u, n->a, &cv)) && cv != UINT64_C(0)) {
            uint32_t tz = air_ctz_u64(cv);
            air_charge_erase(fn, (tz < w) ? tz : w);
        } else {
            air_charge_erase(fn, w);
        }
        *nt = *lt;
        if (lt->is_scaled && rt->is_scaled) {
            nt->ty = SEED_TY_SCALED;
            nt->is_scaled = 1U;
            nt->is_signed = 1U;
            nt->scale_exp = (int16_t)(lt->scale_exp + rt->scale_exp);
        } else if (rt->is_scaled) {
            *nt = *rt;
        }
        if (lt->is_secret || rt->is_secret) nt->is_secret = 1U;
        return;
    }
    case SEED_OP_PROJ_LT: {
        u->proj_lowerings++;
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        nt->ty = SEED_TY_BOOL;
        nt->bw = 8U;
        return;
    }
    case SEED_OP_LET: {
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if (n->a < 64U) {
            if (n->slot_idx > 0U && n->slot_idx < u->slot_count &&
                u->slots[n->slot_idx].type_kind != (uint8_t)SEED_TY_NONE) {
                inferred_from_slot(u, n->slot_idx, &g_local_ty[n->a]);
                g_local_ty[n->a].is_mut = (n->flags & 1U) ? 1U : 0U;
                if (g_node_ty[n->b].is_secret) g_local_ty[n->a].is_secret = 1U;
                if (g_node_ty[n->b].is_lane) g_local_ty[n->a].is_lane = 1U;
                if (g_local_ty[n->a].ty == SEED_TY_VECTOR) {
                    if ((n->flags & 1U) != 0U) {
                        uint32_t eb = seed_type_size_bytes(u->slots[n->slot_idx].pad0,
                                                           u->slots[n->slot_idx].bit_width);
                        *local_stack_bytes += eb * u->slots[n->slot_idx].aux;
                    }
                } else if (g_local_ty[n->a].ty == SEED_TY_ARENA) {
                    *local_stack_bytes += u->slots[n->slot_idx].aux;
                }
            } else {
                g_local_ty[n->a] = g_node_ty[n->b];
                if ((n->flags & 1U) != 0U) g_local_ty[n->a].is_mut = 1U;
            }
            seed_memset_s(&g_anc[n->a], 0U, sizeof(g_anc[n->a]));
            g_anc[n->a].declared = 1U;
            g_anc[n->a].width_bits = air_ty_width_bits(&g_local_ty[n->a]);
            g_anc[n->a].uncomputed_clean = 0U;
            uint64_t zval = 1U;
            if (g_local_ty[n->a].ty == SEED_TY_ARENA) {
                g_anc[n->a].is_arena = 1U;
                g_anc[n->a].state = ANC_ZERO;
            } else if ((n->b > 0U && n->b < u->skel_count && u->skel[n->b].op == SEED_OP_BOOL &&
                        u->skel[n->b].a == 0U) ||
                       (const_val_u64(u, n->b, &zval) && zval == UINT64_C(0)) ||
                       air_is_zero_r4(u, n->b)) {
                g_anc[n->a].state = ANC_ZERO;
            } else {
                g_anc[n->a].state = ANC_DIRTY;
            }
            air_anc_invalidate_deps(n->a);
        }
        return;
    }
    case SEED_OP_SLICE_LEN: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        nt->ty = SEED_TY_U64;
        nt->bw = 64U;
        return;
    }
    case SEED_OP_SLICE_SUB: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->c, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if (g_node_ty[n->b].is_secret || g_node_ty[n->c].is_secret) {
            seed_add_diag(u, 203U, fn->line, fname,
                          "Secret<T> as subslice bound", "use public offset/len");
        }
        *nt = g_node_ty[n->a];
        nt->ty = SEED_TY_SLICE;
        return;
    }
    case SEED_OP_SLICE_FROM: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if (g_node_ty[n->b].is_secret) {
            seed_add_diag(u, 203U, fn->line, fname,
                          "Secret<T> as slice length", "use public length");
        }
        nt->ty = SEED_TY_SLICE;
        nt->elem_ty = (g_node_ty[n->a].elem_ty > 0U) ? g_node_ty[n->a].elem_ty : (uint8_t)SEED_TY_U8;
        nt->bw = (g_node_ty[n->a].bw > 0U) ? g_node_ty[n->a].bw : 8U;
        nt->is_mut = g_node_ty[n->a].is_mut;
        return;
    }
    case SEED_OP_SLICE_COPY: {
        uint32_t ln = (n->c > 0U) ? n->c : fn->line;
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if ((g_node_ty[n->a].ty == SEED_TY_SLICE || g_node_ty[n->a].ty == SEED_TY_ARENA) &&
            !g_node_ty[n->a].is_mut) {
            seed_add_diag(u, 304U, ln, fname,
                          "immutable Slice<u8> in slice_copy", "mark parameter/local mut");
        }
        uint32_t cur = n->b;
        for (uint32_t ai = 0U; ai < 4U && cur > 0U && cur < u->skel_count; ++ai) {
            const seed_skel_node_t *an = &u->skel[cur];
            uint32_t expr = (an->op == SEED_OP_ARG) ? an->a : cur;
            check_node(u, fn_idx, expr, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
            if ((ai == 0U || ai == 2U || ai == 3U) && g_node_ty[expr].is_secret) {
                seed_add_diag(u, 203U, ln, fname,
                              "Secret<T> offset/len in slice_copy", "use public offsets/len");
            }
            cur = (an->op == SEED_OP_ARG) ? an->b : 0U;
        }
        if (g_node_ty[n->a].ty == SEED_TY_SLICE || g_node_ty[n->a].ty == SEED_TY_ARENA) {
            air_anc_mark_dirty_node(u, n->a);
        }
        nt->ty = SEED_TY_U64;
        nt->bw = 64U;
        nt->is_signed = 0U;
        return;
    }
    case SEED_OP_SLICE_LOAD_U32:
    case SEED_OP_SLICE_LOAD_U64: {
        uint32_t ln = (n->c > 0U) ? n->c : fn->line;
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if (g_node_ty[n->b].is_secret) {
            seed_add_diag(u, 203U, ln, fname,
                          "Secret<T> offset in slice_load", "use public offset");
        }
        nt->ty = SEED_TY_U64;
        nt->bw = 64U;
        nt->is_signed = 0U;
        nt->is_secret = g_node_ty[n->a].is_secret;
        return;
    }
    case SEED_OP_SLICE_STORE_U32:
    case SEED_OP_SLICE_STORE_U64: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->c, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        bool is_u64 = (n->op == SEED_OP_SLICE_STORE_U64);
        if ((g_node_ty[n->a].ty == SEED_TY_SLICE || g_node_ty[n->a].ty == SEED_TY_ARENA) &&
            !g_node_ty[n->a].is_mut) {
            seed_add_diag(u, 304U, fn->line, fname,
                          is_u64 ? "immutable Slice<u8> in slice_store_u64_le"
                                 : "immutable Slice<u8> in slice_store_u32_le",
                          "mark parameter/local mut");
        }
        if (g_node_ty[n->b].is_secret) {
            seed_add_diag(u, 203U, fn->line, fname,
                          is_u64 ? "Secret<T> offset in slice_store_u64_le"
                                 : "Secret<T> offset in slice_store_u32_le",
                          "use public offset");
        }
        air_anc_mark_dirty_node(u, n->a);
        nt->ty = SEED_TY_U64;
        nt->bw = 64U;
        nt->is_signed = 0U;
        return;
    }
    case SEED_OP_R4_PACK: {
        uint32_t cur = n->a;
        uint32_t guard = 0U;
        while (cur > 0U && cur < u->skel_count && guard < 8U) {
            uint32_t expr = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
            check_node(u, fn_idx, expr, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
            if (g_node_ty[expr].is_secret) nt->is_secret = 1U;
            cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
            guard++;
        }
        nt->ty = SEED_TY_R4;
        nt->bw = 128U;
        nt->is_signed = 0U;
        return;
    }
    case SEED_OP_R4_LANE: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if (g_node_ty[n->b].is_secret) {
            seed_add_diag(u, 203U, fn->line, fname,
                          "Secret<T> as r4_lane index", "use public lane index");
        }
        nt->ty = SEED_TY_U64;
        nt->bw = 64U;
        nt->is_signed = 0U;
        nt->is_secret = g_node_ty[n->a].is_secret;
        return;
    }
    case SEED_OP_R4_ADD:
    case SEED_OP_R4_XOR: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        nt->ty = SEED_TY_R4;
        nt->bw = 128U;
        nt->is_signed = 0U;
        nt->is_secret = (g_node_ty[n->a].is_secret || g_node_ty[n->b].is_secret) ? 1U : 0U;
        return;
    }
    case SEED_OP_R4_ROTL:
    case SEED_OP_R4_ROTR:
    case SEED_OP_R4_SHUF: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if (g_node_ty[n->b].is_secret) {
            seed_add_diag(u, 203U, fn->line, fname,
                          "Secret<T> as R4 shift/shuffle amount", "use public count");
        }
        nt->ty = SEED_TY_R4;
        nt->bw = 128U;
        nt->is_signed = 0U;
        nt->is_secret = g_node_ty[n->a].is_secret;
        return;
    }
    case SEED_OP_R4_LOAD: {
        uint32_t ln = (n->c > 0U) ? n->c : fn->line;
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if (g_node_ty[n->b].is_secret) {
            seed_add_diag(u, 203U, ln, fname,
                          "Secret<T> offset in r4_load", "use public offset");
        }
        nt->ty = SEED_TY_R4;
        nt->bw = 128U;
        nt->is_signed = 0U;
        nt->is_secret = g_node_ty[n->a].is_secret;
        return;
    }
    case SEED_OP_R4_STORE: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->c, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if ((g_node_ty[n->a].ty == SEED_TY_SLICE || g_node_ty[n->a].ty == SEED_TY_ARENA) &&
            !g_node_ty[n->a].is_mut) {
            seed_add_diag(u, 304U, fn->line, fname,
                          "immutable Slice<u8> in r4_store", "mark parameter/local mut");
        }
        if (g_node_ty[n->b].is_secret) {
            seed_add_diag(u, 203U, fn->line, fname,
                          "Secret<T> offset in r4_store", "use public offset");
        }
        air_anc_mark_dirty_node(u, n->a);
        nt->ty = SEED_TY_U64;
        nt->bw = 64U;
        nt->is_signed = 0U;
        return;
    }
    case SEED_OP_STEP: {
        if ((n->flags & 1U) != 0U && n->slot_idx > 0U) {
            check_node(u, fn_idx, n->slot_idx, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
            if (g_node_ty[n->slot_idx].is_secret) {
                seed_add_diag(u, 203U, fn->line, fname,
                              "Secret<T> as step limit", "use public loop bound");
            }
        }
        uint32_t loop_lidx = n->c & 0xFFFFU;
        seed_inferred_t saved_l = {0};
        if (loop_lidx < 64U) {
            saved_l = g_local_ty[loop_lidx];
            g_local_ty[loop_lidx].ty = SEED_TY_FIN;
            g_local_ty[loop_lidx].bw = 64U;
            g_local_ty[loop_lidx].is_fin = 1U;
            g_local_ty[loop_lidx].is_signed = 0U;
            g_local_ty[loop_lidx].is_scaled = 0U;
            g_local_ty[loop_lidx].aux = n->a;
            g_local_ty[loop_lidx].type_idx = UINT32_C(0xFFFFFFFF);
        }
        uint32_t where_expr = 0U;
        uint32_t body_node = n->b;
        if ((n->flags & 2U) != 0U && n->b > 0U && n->b < u->skel_count &&
            u->skel[n->b].op == SEED_OP_ARG) {
            where_expr = u->skel[n->b].a;
            body_node = u->skel[n->b].b;
            check_node(u, fn_idx, where_expr, in_lane_branch, next_depth, magic_used,
                       local_stack_bytes);
            if (g_node_ty[where_expr].is_secret) {
                seed_add_diag(u, 203U, fn->line, fname,
                              "Secret<T> as step where condition",
                              "keep loop exit condition public");
            }
        }
        check_node(u, fn_idx, body_node, in_lane_branch, next_depth, magic_used,
                   local_stack_bytes);
        if (loop_lidx < 64U) {
            g_local_ty[loop_lidx] = saved_l;
        }
        return;
    }
    case SEED_OP_FIELD_GET: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        lookup_field_type(u, n->a, n->b, nt);
        return;
    }
    case SEED_OP_FIELD_SET: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->c, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        seed_inferred_t ft;
        lookup_field_type(u, n->a, n->b, &ft);
        if (ft.is_scaled && g_node_ty[n->c].is_scaled && ft.scale_exp != g_node_ty[n->c].scale_exp) {
            seed_add_diag(u, 205U, fn->line, fname, "field scale mismatch",
                          "use rescale(x, E)");
        }
        air_anc_mark_dirty_node(u, n->a);
        return;
    }
    case SEED_OP_INDEX_GET: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if (g_node_ty[n->b].is_secret) {
            seed_add_diag(u, 203U, n->c > 0U ? n->c : fn->line, fname,
                          "Secret<T> as array index", "use static index or select");
        }
        if (g_node_ty[n->a].ty == SEED_TY_VECTOR &&
            !index_in_bounds(u, n->b, g_node_ty[n->a].aux)) {
            seed_add_diag(u, 302U, n->c > 0U ? n->c : fn->line, fname, "index may exceed Vector<N>",
                          "bind via step(N) or Fin<N>");
        }
        if (g_node_ty[n->a].ty == SEED_TY_SLICE || g_node_ty[n->a].ty == SEED_TY_ARENA) {
            uint8_t et = g_node_ty[n->a].elem_ty > 0U ? g_node_ty[n->a].elem_ty : (uint8_t)SEED_TY_U8;
            nt->ty = et;
            nt->bw = g_node_ty[n->a].bw > 0U ? g_node_ty[n->a].bw : 8U;
            nt->is_signed = ty_is_signed(et) ? 1U : 0U;
        } else {
            nt->ty = SEED_TY_I64;
            nt->bw = g_node_ty[n->a].bw > 0U ? g_node_ty[n->a].bw : 64U;
            nt->is_signed = 1U;
        }
        nt->is_secret = g_node_ty[n->a].is_secret;
        return;
    }
    case SEED_OP_INDEX_SET: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->c, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if (g_node_ty[n->b].is_secret) {
            seed_add_diag(u, 203U, fn->line, fname,
                          "Secret<T> as array index", "use static index or select");
        }
        if ((g_node_ty[n->a].ty == SEED_TY_SLICE || g_node_ty[n->a].ty == SEED_TY_ARENA) &&
            !g_node_ty[n->a].is_mut) {
            seed_add_diag(u, 304U, fn->line, fname,
                          "immutable Slice<T> write", "mark parameter/local mut");
        }
        if (g_node_ty[n->a].ty == SEED_TY_VECTOR &&
            !index_in_bounds(u, n->b, g_node_ty[n->a].aux)) {
            seed_add_diag(u, 302U, fn->line, fname, "index may exceed Vector<N>",
                          "bind via step(N) or Fin<N>");
        }
        air_anc_mark_dirty_node(u, n->a);
        return;
    }
    case SEED_OP_BLOCK: {
        uint32_t stmts[256];
        uint32_t cnt = 0U;
        uint32_t cur = node;
        while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK && cnt < 255U) {
            stmts[cnt++] = u->skel[cur].b;
            cur = u->skel[cur].a;
        }
        stmts[cnt++] = cur;
        for (uint32_t si = cnt; si > 0U; --si) {
            check_node(u, fn_idx, stmts[si - 1U], in_lane_branch, next_depth, magic_used,
                       local_stack_bytes);
        }
        *nt = g_node_ty[stmts[0]];
        return;
    }
    case SEED_OP_ASSIGN:
    case SEED_OP_BXOR:
    case SEED_OP_LAND:
    case SEED_OP_LOR:
    case SEED_OP_MUX: {
        if (n->op == SEED_OP_ASSIGN) {
            uint32_t dst_lidx = UINT32_C(0xFFFFFFFF);
            if (n->a > 0U && n->a < u->skel_count && u->skel[n->a].op == SEED_OP_BVAR &&
                u->skel[n->a].a < 64U) {
                dst_lidx = u->skel[n->a].a;
            }
            uint8_t rev_op = 0U;
            uint32_t other_expr = 0U;
            if (dst_lidx < 64U && air_match_rev_assign(u, dst_lidx, n->b, &rev_op, &other_expr)) {
                uint64_t eh = UINT64_C(0xCBF29CE484222325);
                uint64_t edeps = UINT64_C(0);
                bool pure_e = (other_expr == 0U) ||
                              air_anc_expr_hash_deps(u, other_expr, 0U, &eh, &edeps);
                bool self_ref = (other_expr != 0U) &&
                                ((edeps & (UINT64_C(1) << dst_lidx)) != UINT64_C(0));
                if (pure_e && !self_ref) {
                    /* Bennett clean reversible update: +0 Landauer erased bits */
                    bool saved_ben = g_air_in_bennett;
                    g_air_in_bennett = true;
                    check_node(u, fn_idx, n->a, in_lane_branch, next_depth, magic_used,
                               local_stack_bytes);
                    check_node(u, fn_idx, n->b, in_lane_branch, next_depth, magic_used,
                               local_stack_bytes);
                    g_air_in_bennett = saved_ben;
                    if (g_node_ty[n->b].is_secret) g_local_ty[dst_lidx].is_secret = 1U;
                    if (g_node_ty[n->b].is_lane) g_local_ty[dst_lidx].is_lane = 1U;
                    air_anc_t *a = &g_anc[dst_lidx];
                    if (rev_op >= 1U && rev_op <= 3U && (a->state == ANC_ZERO || a->state == ANC_CHAIN)) {
                        if (a->state == ANC_CHAIN && a->depth > 0U) {
                            uint32_t top = (uint32_t)(a->depth - 1U);
                            bool cancels =
                                (a->step_hash[top] == eh && a->step_deps[top] == edeps) &&
                                ((a->step_op[top] == 1U && rev_op == 1U) ||
                                 (a->step_op[top] == 2U && rev_op == 3U) ||
                                 (a->step_op[top] == 3U && rev_op == 2U));
                            if (cancels) {
                                a->depth--;
                                a->state = (a->depth == 0U) ? ANC_ZERO : ANC_CHAIN;
                            } else if (a->depth < ANC_MAX_STACK) {
                                a->step_op[a->depth] = rev_op;
                                a->step_hash[a->depth] = eh;
                                a->step_deps[a->depth] = edeps;
                                a->depth++;
                                a->state = ANC_CHAIN;
                            } else {
                                a->state = ANC_DIRTY;
                                a->depth = 0U;
                            }
                        } else if (a->depth < ANC_MAX_STACK) {
                            a->step_op[a->depth] = rev_op;
                            a->step_hash[a->depth] = eh;
                            a->step_deps[a->depth] = edeps;
                            a->depth++;
                            a->state = ANC_CHAIN;
                            a->uncomputed_clean = 0U;
                        }
                    } else if (rev_op == 4U && a->state == ANC_ZERO) {
                        /* rotl/rotr/neg on 0 stays 0; bnot(0) is ~0 (dirty) */
                        uint32_t bn = n->b;
                        while (bn > 0U && bn < u->skel_count && u->skel[bn].op == SEED_OP_NOP) {
                            bn = u->skel[bn].a;
                        }
                        if (bn > 0U && bn < u->skel_count && u->skel[bn].op == SEED_OP_BNOT) {
                            a->state = ANC_DIRTY;
                        }
                    } else {
                        a->state = ANC_DIRTY;
                        a->depth = 0U;
                        a->uncomputed_clean = 0U;
                    }
                    air_anc_invalidate_deps(dst_lidx);
                    *nt = g_node_ty[n->b];
                    return;
                }
            }
            check_node(u, fn_idx, n->a, in_lane_branch, next_depth, magic_used, local_stack_bytes);
            check_node(u, fn_idx, n->b, in_lane_branch, next_depth, magic_used, local_stack_bytes);
            if (dst_lidx < 64U) {
                if (g_anc[dst_lidx].state != ANC_ZERO && g_anc[dst_lidx].state != ANC_UNINIT) {
                    air_charge_erase(fn, g_anc[dst_lidx].width_bits);
                }
                uint64_t zval = 1U;
                if (const_val_u64(u, n->b, &zval) && zval == UINT64_C(0)) {
                    g_anc[dst_lidx].state = ANC_ZERO;
                    g_anc[dst_lidx].depth = 0U;
                } else {
                    g_anc[dst_lidx].state = ANC_DIRTY;
                    g_anc[dst_lidx].depth = 0U;
                    g_anc[dst_lidx].uncomputed_clean = 0U;
                }
                air_anc_invalidate_deps(dst_lidx);
                if (g_node_ty[n->b].is_secret) g_local_ty[dst_lidx].is_secret = 1U;
                if (g_node_ty[n->b].is_lane) g_local_ty[dst_lidx].is_lane = 1U;
            }
            *nt = g_node_ty[n->b];
            return;
        }
        check_node(u, fn_idx, n->a, in_lane_branch, next_depth, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, next_depth, magic_used, local_stack_bytes);
        if (n->op == SEED_OP_MUX) {
            *nt = g_node_ty[n->b];
            if (g_node_ty[n->a].is_secret) nt->is_secret = 1U;
        } else if (n->op == SEED_OP_LAND || n->op == SEED_OP_LOR) {
            nt->ty = SEED_TY_BOOL;
            nt->bw = 8U;
            nt->is_secret = (g_node_ty[n->a].is_secret || g_node_ty[n->b].is_secret) ? 1U : 0U;
            nt->is_lane = (g_node_ty[n->a].is_lane || g_node_ty[n->b].is_lane) ? 1U : 0U;
        } else {
            *nt = g_node_ty[n->a];
            if (g_node_ty[n->b].is_secret) nt->is_secret = 1U;
        }
        return;
    }
    case SEED_OP_NEG:
    case SEED_OP_BNOT:
    case SEED_OP_LNOT:
    case SEED_OP_LIFT3_FWD: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if (n->op == SEED_OP_LIFT3_FWD && n->b != 0U) {
            check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        }
        *nt = g_node_ty[n->a];
        if (n->op == SEED_OP_LNOT) {
            nt->ty = SEED_TY_BOOL;
            nt->bw = 8U;
            nt->is_signed = 0U;
            nt->is_scaled = 0U;
        }
        return;
    }
    default:
        return;
    }
}

static bool dfs_cycle(const seed_unit_t *u, uint32_t v, uint8_t color[SEED_MAX_FNS]) {
    color[v] = 1U;
    for (uint32_t i = 0U; i < u->edge_count; ++i) {
        if (u->edges[i].from_fn == v) {
            uint32_t nxt = u->edges[i].to_fn;
            if (nxt < u->fn_count) {
                if (color[nxt] == 1U) {
                    return true;
                }
                if (color[nxt] == 0U && dfs_cycle(u, nxt, color)) {
                    return true;
                }
            }
        }
    }
    color[v] = 2U;
    return false;
}

typedef struct {
    uint32_t lin_ops;
    uint32_t nl_ops;
    uint32_t betti1;
} seed_phase_acc_t;

static uint32_t phase_div_q16(uint32_t num, uint32_t den) {
    if (den == 0U) return 0U;
    uint64_t r = ((uint64_t)num) << 16U;
    uint64_t d0 = (uint64_t)den;
    uint64_t q = UINT64_C(0);
    for (uint32_t k = 0U; k < 32U; ++k) {
        uint32_t sh = 31U - k;
        uint64_t d = d0 << sh;
        if ((d >> sh) == d0 && r >= d) {
            r -= d;
            q |= (UINT64_C(1) << sh);
        }
    }
    return (q > UINT64_C(65536)) ? 65536U : (uint32_t)q;
}

static void walk_fn_phase(const seed_unit_t *u, uint32_t node, uint32_t depth,
                          seed_phase_acc_t *acc) {
    if (!u || node == 0U || node >= u->skel_count || depth > 256U) return;
    uint32_t nd = (depth & UINT32_C(0x1FF)) + 1U;
    uint32_t cur = node;
    while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK) {
        walk_fn_phase(u, u->skel[cur].b, nd, acc);
        cur = u->skel[cur].a;
    }
    if (cur == 0U || cur >= u->skel_count) return;
    const seed_skel_node_t *n = &u->skel[cur];
    switch ((seed_op_t)n->op) {
    case SEED_OP_ADD:
    case SEED_OP_ADD_WRAP:
    case SEED_OP_SUB:
    case SEED_OP_SUB_WRAP:
    case SEED_OP_BXOR:
    case SEED_OP_SHL:
    case SEED_OP_SHR:
    case SEED_OP_ASHR:
    case SEED_OP_NEG:
    case SEED_OP_BNOT:
    case SEED_OP_ROTL:
    case SEED_OP_ROTR:
    case SEED_OP_LIFT3_FWD:
    case SEED_OP_LIFT3_INV:
    case SEED_OP_FWHT_STEP:
    case SEED_OP_R4_ADD:
    case SEED_OP_R4_XOR:
    case SEED_OP_R4_ROTL:
    case SEED_OP_R4_ROTR:
    case SEED_OP_R4_SHUF:
    case SEED_OP_R4_LANE:
        acc->lin_ops++;
        break;
    case SEED_OP_R4_PACK:
        acc->lin_ops++;
        walk_fn_phase(u, n->a, nd, acc);
        return;
    case SEED_OP_MUL:
    case SEED_OP_MUL_WRAP:
    case SEED_OP_MUL_SHR:
    case SEED_OP_ADD_SAT:
    case SEED_OP_SUB_SAT:
    case SEED_OP_BAND:
    case SEED_OP_BOR:
    case SEED_OP_CLZ:
    case SEED_OP_CTZ:
    case SEED_OP_POPCNT:
    case SEED_OP_SYM_SHR:
    case SEED_OP_CMP_EQ:
    case SEED_OP_CMP_NE:
    case SEED_OP_CMP_LT:
    case SEED_OP_CMP_LE:
    case SEED_OP_CMP_GT:
    case SEED_OP_CMP_GE:
    case SEED_OP_LAND:
    case SEED_OP_LOR:
    case SEED_OP_SELECT:
    case SEED_OP_MUX:
        acc->nl_ops++;
        break;
    case SEED_OP_IF:
        acc->nl_ops++;
        acc->betti1++;
        walk_fn_phase(u, n->a, nd, acc);
        walk_fn_phase(u, n->b, nd, acc);
        walk_fn_phase(u, n->c & 0xFFFFU, nd, acc);
        return;
    case SEED_OP_STEP:
        acc->nl_ops++;
        acc->betti1++;
        if ((n->flags & 1U) != 0U && n->slot_idx > 0U) {
            walk_fn_phase(u, n->slot_idx, nd, acc);
        }
        if ((n->flags & 2U) != 0U && n->b > 0U && n->b < u->skel_count &&
            u->skel[n->b].op == SEED_OP_ARG) {
            acc->nl_ops++;
            walk_fn_phase(u, u->skel[n->b].a, nd, acc);
            walk_fn_phase(u, u->skel[n->b].b, nd, acc);
        } else {
            walk_fn_phase(u, n->b, nd, acc);
        }
        return;
    case SEED_OP_MATCH: {
        walk_fn_phase(u, n->a, nd, acc);
        uint32_t arm = n->b;
        uint32_t arm_cnt = 0U;
        while (arm > 0U && arm < u->skel_count && arm_cnt < 64U) {
            const seed_skel_node_t *an = &u->skel[arm];
            if (an->op != SEED_OP_MATCH_ARM) break;
            acc->nl_ops++;
            if (arm_cnt > 0U) acc->betti1++;
            if ((an->flags & 8U) != 0U) walk_fn_phase(u, an->a, nd, acc);
            walk_fn_phase(u, an->b, nd, acc);
            arm = an->c;
            arm_cnt++;
        }
        return;
    }
    case SEED_OP_CALL:
        walk_fn_phase(u, n->b, nd, acc);
        return;
    case SEED_OP_LET:
    case SEED_OP_SUPERPOS_UNIFORM:
        walk_fn_phase(u, n->b, nd, acc);
        return;
    case SEED_OP_CONST:
    case SEED_OP_BOOL:
    case SEED_OP_BVAR:
    case SEED_OP_FN_REF:
    case SEED_OP_BARRIER:
    case SEED_OP_ENTROPY:
        return;
    case SEED_OP_NOP:
    case SEED_OP_SLICE_LEN:
    case SEED_OP_RESCALE:
    case SEED_OP_FIELD_GET:
        walk_fn_phase(u, n->a, nd, acc);
        return;
    case SEED_OP_SLICE_SUB:
    case SEED_OP_INDEX_SET:
    case SEED_OP_FIELD_SET:
    case SEED_OP_PROVIDE_SCOPE:
        walk_fn_phase(u, n->a, nd, acc);
        walk_fn_phase(u, n->b, nd, acc);
        walk_fn_phase(u, n->c, nd, acc);
        return;
    case SEED_OP_SLICE_COPY:
        acc->nl_ops++;
        walk_fn_phase(u, n->a, nd, acc);
        walk_fn_phase(u, n->b, nd, acc);
        return;
    case SEED_OP_SLICE_LOAD_U32:
    case SEED_OP_SLICE_LOAD_U64:
    case SEED_OP_R4_LOAD:
        acc->nl_ops++;
        walk_fn_phase(u, n->a, nd, acc);
        walk_fn_phase(u, n->b, nd, acc);
        return;
    case SEED_OP_SLICE_STORE_U32:
    case SEED_OP_SLICE_STORE_U64:
    case SEED_OP_R4_STORE:
        acc->nl_ops++;
        walk_fn_phase(u, n->a, nd, acc);
        walk_fn_phase(u, n->b, nd, acc);
        walk_fn_phase(u, n->c, nd, acc);
        return;
    case SEED_OP_ARRAY_LIT:
        walk_fn_phase(u, n->a, nd, acc);
        return;
    case SEED_OP_STRUCT_LIT:
        walk_fn_phase(u, n->b, nd, acc);
        return;
    default:
        break;
    }
    walk_fn_phase(u, n->a, nd, acc);
    walk_fn_phase(u, n->b, nd, acc);
    if (n->op == SEED_OP_MUL_SHR || n->op == SEED_OP_SELECT) {
        walk_fn_phase(u, n->c, nd, acc);
    }
}

static void compute_fn_phase(const seed_unit_t *u, seed_fn_decl_t *fn) {
    seed_phase_acc_t acc;
    acc.lin_ops = 0U;
    acc.nl_ops = 0U;
    acc.betti1 = 1U;
    walk_fn_phase(u, fn->body_root, 0U, &acc);
    uint32_t total = acc.lin_ops + acc.nl_ops;
    uint32_t mu_q16 = (total > 0U) ? phase_div_q16(acc.nl_ops, total) : 0U;
    fn->lin_ops = (acc.lin_ops > 65535U) ? 65535U : (uint16_t)acc.lin_ops;
    fn->nl_ops = (acc.nl_ops > 65535U) ? 65535U : (uint16_t)acc.nl_ops;
    fn->betti1 = (acc.betti1 > 65535U) ? 65535U : (uint16_t)acc.betti1;
    fn->mu_q16 = (mu_q16 > 65535U) ? 65535U : (uint16_t)mu_q16;
    if (mu_q16 >= 19661U || (mu_q16 >= 11796U && acc.betti1 >= 10U)) {
        fn->phase_class = 2U; /* NONLINEAR_NP */
    } else if (mu_q16 < 6554U && acc.betti1 <= 2U) {
        fn->phase_class = 0U; /* LINEAR_POD */
    } else {
        fn->phase_class = 1U; /* TRANSITIONAL */
    }
}

bool seed_air_check_and_erase(seed_unit_t *u) {
    if (!u) {
        return false;
    }
    u->edge_count = 0U;
    u->basis_cancellations = 0U;
    u->scale_folds = 0U;
    (void)check_layouts(u);

    /* Pre-resolve Scale(L) parameter indices across all functions for mutual Scale groups */
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        seed_fn_decl_t *fn = &u->fns[fi];
        if ((fn->effect_mask & SEED_EFF_SCALE) == 0U) continue;
        fn->scale_param_idx = 0xFFU;
        if (fn->scale_depth_max >= 1U && fn->scale_depth_max <= SEED_MAX_HOLO_DEPTH) {
            for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
                uint32_t sl = fn->params[pi].slot_idx;
                if (sl < u->slot_count && u->slots[sl].type_kind == SEED_TY_FIN &&
                    u->slots[sl].aux == (uint32_t)fn->scale_depth_max) {
                    fn->scale_param_idx = (uint8_t)pi;
                    break;
                }
            }
        }
    }

    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        seed_fn_decl_t *fn = &u->fns[fi];
        char fname[SEED_MAX_IDENT];
        seed_sym_read(u, fn->name_sym, fname, sizeof(fname));
        seed_memset_s(g_local_ty, 0U, sizeof(g_local_ty));
        seed_memset_s(g_anc, 0U, sizeof(g_anc));
        g_air_erase_used = 0U;
        g_air_base_erase = 0U;
        g_air_step_erase = 0U;
        g_air_in_bennett = false;
        g_air_scale_gt_zero = false;
        g_air_scale_arm_val = -1;
        g_air_scale_param = UINT32_C(0xFFFFFFFF);
        g_air_self_calls = 0U;
        fn->clean_ancillas = 0U;
        fn->dirty_locals = 0U;
        fn->scale_branch_factor = 0U;
        fn->holo_leaves = 1U;
        fn->holo_internal_nodes = 0U;
        if ((fn->effect_mask & SEED_EFF_SCALE) != 0U) {
            if (fn->scale_depth_max == 0U || fn->scale_depth_max > SEED_MAX_HOLO_DEPTH) {
                seed_add_diag(u, 606U, fn->line, fname,
                              "Scale(L) depth out of 1..16",
                              "use Scale(L) with 1 <= L <= 16");
            } else if (fn->scale_param_idx == 0xFFU) {
                seed_add_diag(u, 606U, fn->line, fname,
                              "Scale(L) requires Fin<L> param",
                              "add parameter d: Fin<L>");
            } else {
                g_air_scale_param = (uint32_t)fn->scale_param_idx;
            }
        }
        for (uint32_t pi = 0U; pi < fn->param_count && pi < 64U; ++pi) {
            inferred_from_slot(u, fn->params[pi].slot_idx, &g_local_ty[pi]);
            g_local_ty[pi].is_mut = fn->params[pi].is_mut ? 1U : 0U;
            if (fn->params[pi].type_idx != UINT32_C(0xFFFFFFFF)) {
                g_local_ty[pi].type_idx = fn->params[pi].type_idx;
            }
            g_anc[pi].declared = 1U;
            g_anc[pi].is_param = 1U;
            g_anc[pi].state = ANC_DIRTY;
            g_anc[pi].width_bits = air_ty_width_bits(&g_local_ty[pi]);
        }
        /* Disallow Layer 2 ext_f32/ext_f64 inside Layer 0/1 functions */
        if ((fn->effect_mask & (SEED_EFF_HOST_IO | SEED_EFF_GPU)) == 0U) {
            for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
                uint32_t sl = fn->params[pi].slot_idx;
                if (sl < u->slot_count &&
                    (u->slots[sl].type_kind == SEED_TY_EXT_F32 ||
                     u->slots[sl].type_kind == SEED_TY_EXT_F64)) {
                    seed_add_diag(u, 103U, fn->line, fname, "ext float in L0/L1",
                                  "use Scaled<W,K> or HostIO");
                }
            }
        }
        /* E0206: Secret<T> forbidden inside needs [Gpu] kernels */
        if ((fn->effect_mask & SEED_EFF_GPU) != 0U) {
            for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
                uint32_t sl = fn->params[pi].slot_idx;
                if (sl < u->slot_count && u->slots[sl].type_kind == SEED_TY_SECRET) {
                    seed_add_diag(u, 206U, fn->line, fname, "Secret<T> forbidden on GPU",
                                  "keep Secret<T> in L0/L1");
                }
            }
        }
        uint32_t magic_used = 0U;
        uint32_t local_stack_bytes = 0U;
        check_node(u, fi, fn->body_root, false, 0U, &magic_used, &local_stack_bytes);
        /* E0203: Secret<T> must not leak to public return without needs [Observe] */
        if (!fn->is_test && !fn->is_prop &&
            fn->body_root > 0U && fn->body_root < u->skel_count &&
            g_node_ty[fn->body_root].is_secret &&
            fn->ret_slot < u->slot_count &&
            u->slots[fn->ret_slot].type_kind != SEED_TY_SECRET &&
            (fn->effect_mask & SEED_EFF_OBSERVE) == 0U) {
            seed_add_diag(u, 203U, fn->line, fname, "Secret<T> leaked to public return",
                          "return Secret<T> or add Observe");
        }
        fn->magic_used = (uint16_t)magic_used;
        compute_fn_phase(u, fn);
        /* E0413: Strict LINEAR_POD phase boundary when Magic(0) explicitly declared */
        if ((fn->effect_mask & SEED_EFF_MAGIC) != 0U && fn->magic_cap == 0U &&
            fn->phase_class != 0U) {
            seed_add_diag(u, 413U, fn->line, fname,
                          "phase boundary crossed (needs LINEAR_POD)",
                          "split into POD Kan-Cut helper");
        }
        /* Only enforce strict Magic cap when caller declared `Magic(k)` */
        if ((fn->effect_mask & SEED_EFF_MAGIC) != 0U && magic_used > (uint32_t)fn->magic_cap) {
            seed_add_diag(u, 412U, fn->line, fname, "Magic(k) budget exceeded",
                          "hoist cmp or raise Magic");
        }
        /* Account scope-exit Landauer erasure for dirty dropped locals & Arena<N> */
        uint32_t ret_lidx = air_find_tail_ret_bvar(u, fn->body_root);
        for (uint32_t li = 0U; li < 64U; ++li) {
            if (!g_anc[li].declared || g_anc[li].is_param) continue;
            if (li == ret_lidx) continue;
            if (g_anc[li].state == ANC_ZERO || g_anc[li].uncomputed_clean != 0U) continue;
            fn->dirty_locals++;
            air_charge_erase(fn, g_anc[li].width_bits);
        }
        fn->erase_used = g_air_erase_used;

        fn->stack_est = 64U + (fn->param_count * 16U) + local_stack_bytes;
        if ((fn->effect_mask & SEED_EFF_SCALE) != 0U && fn->scale_depth_max >= 1U &&
            fn->scale_depth_max <= SEED_MAX_HOLO_DEPTH) {
            uint32_t b = g_air_self_calls;
            uint32_t L = (uint32_t)fn->scale_depth_max;
            fn->scale_branch_factor = (b > 255U) ? 255U : (uint8_t)b;
            uint32_t leaves = 1U;
            uint32_t internal = 0U;
            bool overflow = false;
            if (b == 0U) {
                leaves = 1U;
                internal = 0U;
            } else {
                for (uint32_t step_i = 1U; step_i < L; ++step_i) {
                    internal = air_sat_add_u32(internal, leaves);
                    if (leaves > (SEED_MAX_HOLO_LEAVES / b)) {
                        overflow = true;
                        leaves = SEED_MAX_HOLO_LEAVES;
                        break;
                    }
                    leaves *= b;
                }
            }
            if (overflow) {
                seed_add_diag(u, 606U, fn->line, fname,
                              "holographic leaves > 65536",
                              "lower Scale(L) depth or fanout");
            }
            fn->holo_leaves = leaves;
            fn->holo_internal_nodes = internal;
            fn->stack_est = L * fn->stack_est;
            if (fn->stack_est > SEED_MAX_RING0_STACK) {
                seed_add_diag(u, 601U, fn->line, fname,
                              "holographic stack > 8192B",
                              "lower Scale(L) or shrink cells");
            }
            /* Pillar A x B coupling: total_erase = leaves*base + internal*step */
            uint64_t te = (uint64_t)leaves * (uint64_t)g_air_base_erase +
                          (uint64_t)internal * (uint64_t)g_air_step_erase;
            fn->erase_used = (te > UINT64_C(0xFFFFFFFF)) ? UINT32_C(0xFFFFFFFF) : (uint32_t)te;
        } else if (fn->stack_est > SEED_MAX_RING0_STACK) {
            seed_add_diag(u, 601U, fn->line, fname, "stack > 8192B", "shrink local cells");
        }
    }

    /* Propagate non-recursive callee erasure budgets across acyclic call DAG */
    uint32_t own_erase[SEED_MAX_FNS];
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        own_erase[fi] = u->fns[fi].erase_used;
    }
    for (uint32_t pass = 0U; pass < u->fn_count && pass < 32U; ++pass) {
        bool changed = false;
        for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
            uint32_t sum = own_erase[fi];
            for (uint32_t ei = 0U; ei < u->edge_count; ++ei) {
                if (u->edges[ei].from_fn == fi && u->edges[ei].to_fn < u->fn_count &&
                    u->edges[ei].to_fn != fi) {
                    sum = air_sat_add_u32(sum, u->fns[u->edges[ei].to_fn].erase_used);
                }
            }
            if (sum > u->fns[fi].erase_used) {
                u->fns[fi].erase_used = sum;
                changed = true;
            }
        }
        if (!changed) break;
    }

    /* Enforce opt-in Erase(k) Landauer budget gate (E0415) */
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        seed_fn_decl_t *fn = &u->fns[fi];
        if ((fn->effect_mask & SEED_EFF_ERASE) != 0U && fn->erase_used > fn->erase_cap) {
            char fname[SEED_MAX_IDENT];
            seed_sym_read(u, fn->name_sym, fname, sizeof(fname));
            seed_add_diag(u, 415U, fn->line, fname,
                          "Erase(k) Landauer budget exceeded",
                          "uncompute ancillas or raise Erase");
        }
    }

    bool has_cycle = false;
    uint8_t color[SEED_MAX_FNS];
    seed_memset_s(color, 0U, sizeof(color));
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        if (color[fi] == 0U && dfs_cycle(u, fi, color)) {
            char fname[SEED_MAX_IDENT];
            seed_sym_read(u, u->fns[fi].name_sym, fname, sizeof(fname));
            seed_add_diag(u, 501U, u->fns[fi].line, fname, "cyclic call graph",
                          "break cycle via POD cut");
            has_cycle = true;
            break;
        }
    }

    /* Compute minimal Kahn unfolding stratification rank across acyclic call DAG */
    u->unfold_rank = 0U;
    if (!has_cycle && u->fn_count > 0U) {
        uint8_t rank[SEED_MAX_FNS];
        seed_memset_s(rank, 0U, sizeof(rank));
        for (uint32_t pass = 0U; pass < u->fn_count; ++pass) {
            bool changed = false;
            for (uint32_t ei = 0U; ei < u->edge_count; ++ei) {
                uint32_t fr = u->edges[ei].from_fn;
                uint32_t to = u->edges[ei].to_fn;
                if (fr < u->fn_count && to < u->fn_count && rank[fr] <= rank[to]) {
                    rank[fr] = (uint8_t)(rank[to] + 1U);
                    if ((uint32_t)rank[fr] > u->unfold_rank) {
                        u->unfold_rank = (uint32_t)rank[fr];
                    }
                    changed = true;
                }
            }
            if (!changed) break;
        }
    }

    (void)seed_air_verify_bounds(u, false, NULL);
    seed_sdag_compute_hashes(u);
    return u->diag_count == 0U;
}

/* ============================================================================
 * Path-Sensitive Static Interval & Dominator Bounds Prover (E0302)
 * ============================================================================
 * Proves unsigned [lo, hi] intervals, known slice/arena/vector lengths, and
 * relational dominator bounds (off + w <= slice_len(s)) across if/where/step.
 * Sets SEED_NODE_BOUNDS_PROVED (0x80) on every proven access node.
 * Zero-heap, Pure-C17, NSW-clean.
 * ============================================================================ */

#define BENV_POOL_CAP 64U

typedef struct {
    uint64_t lo;
    uint64_t hi;
    uint64_t sl_min;
    uint64_t sl_exact;
    uint64_t sl_max;
    uint64_t len_sub;
    uint64_t rel_margin;
    uint32_t add_off;
    uint8_t has_intv;
    uint8_t has_sl_min;
    uint8_t has_sl_exact;
    uint8_t has_sl_max;
    uint8_t len_slice;
    uint8_t rel_slice;
    uint8_t add_base;
    uint8_t add_nowrap;
} air_bval_t;

typedef struct {
    uint64_t lo[64];
    uint64_t hi[64];
    uint64_t sl_min[64];
    uint64_t sl_exact[64];
    uint64_t sl_max[64];
    uint64_t len_sub[64];
    uint64_t rel_margin[64];
    uint32_t add_off[64];
    uint64_t has_intv;
    uint64_t has_sl_min;
    uint64_t has_sl_exact;
    uint64_t has_sl_max;
    uint64_t add_nowrap;
    uint8_t len_slice[64];
    uint8_t rel_slice[64];
    uint8_t add_base[64];
    bool unreachable;
} air_benv_t;

typedef struct {
    seed_unit_t *u;
    uint32_t fn_idx;
    bool strict_bounds;
    seed_bounds_stats_t *stats;
    bool ret_has_intv;
    uint64_t ret_lo;
    uint64_t ret_hi;
    bool ret_seen;
} air_bctx_t;

static air_benv_t g_benv_pool[BENV_POOL_CAP];
static uint32_t g_benv_top = 0U;
static uint8_t g_fn_ret_has_intv[SEED_MAX_FNS];
static uint64_t g_fn_ret_lo[SEED_MAX_FNS];
static uint64_t g_fn_ret_hi[SEED_MAX_FNS];

static void b_val_top(air_bval_t *v) {
    seed_memset_s(v, 0U, sizeof(*v));
    v->hi = ~UINT64_C(0);
    v->len_slice = 0xFFU;
    v->rel_slice = 0xFFU;
    v->add_base = 0xFFU;
}

static void b_env_init(air_benv_t *e) {
    seed_memset_s(e, 0U, sizeof(*e));
    for (uint32_t i = 0U; i < 64U; ++i) {
        e->hi[i] = ~UINT64_C(0);
        e->len_slice[i] = 0xFFU;
        e->rel_slice[i] = 0xFFU;
        e->add_base[i] = 0xFFU;
    }
}

static void b_env_invalidate_refs(air_benv_t *e, uint32_t target) {
    if (target >= 64U) return;
    for (uint32_t i = 0U; i < 64U; ++i) {
        if (e->len_slice[i] == (uint8_t)target) {
            e->len_slice[i] = 0xFFU;
            e->len_sub[i] = UINT64_C(0);
        }
        if (e->rel_slice[i] == (uint8_t)target) {
            e->rel_slice[i] = 0xFFU;
            e->rel_margin[i] = UINT64_C(0);
        }
        if (e->add_base[i] == (uint8_t)target) {
            e->add_base[i] = 0xFFU;
            e->add_off[i] = 0U;
            e->add_nowrap &= ~(UINT64_C(1) << i);
        }
    }
}

static void b_env_widen_local(air_benv_t *e, uint32_t li) {
    if (li >= 64U) return;
    uint64_t bit = UINT64_C(1) << li;
    e->has_intv &= ~bit;
    e->lo[li] = UINT64_C(0);
    e->hi[li] = ~UINT64_C(0);
    e->has_sl_min &= ~bit;
    e->sl_min[li] = UINT64_C(0);
    e->has_sl_exact &= ~bit;
    e->sl_exact[li] = UINT64_C(0);
    e->has_sl_max &= ~bit;
    e->sl_max[li] = UINT64_C(0);
    e->len_slice[li] = 0xFFU;
    e->len_sub[li] = UINT64_C(0);
    e->rel_slice[li] = 0xFFU;
    e->rel_margin[li] = UINT64_C(0);
    e->add_base[li] = 0xFFU;
    e->add_off[li] = 0U;
    e->add_nowrap &= ~bit;
    b_env_invalidate_refs(e, li);
}

static void b_env_store_local(air_benv_t *e, uint32_t li, const air_bval_t *v) {
    if (li >= 64U || !v) return;
    b_env_widen_local(e, li);
    uint64_t bit = UINT64_C(1) << li;
    if (v->has_intv && v->lo <= v->hi) {
        e->has_intv |= bit;
        e->lo[li] = v->lo;
        e->hi[li] = v->hi;
    }
    if (v->has_sl_min) {
        e->has_sl_min |= bit;
        e->sl_min[li] = v->sl_min;
    }
    if (v->has_sl_exact) {
        e->has_sl_exact |= bit;
        e->sl_exact[li] = v->sl_exact;
    }
    if (v->has_sl_max) {
        e->has_sl_max |= bit;
        e->sl_max[li] = v->sl_max;
    }
    if (v->len_slice < 64U && v->len_slice != (uint8_t)li) {
        e->len_slice[li] = v->len_slice;
        e->len_sub[li] = v->len_sub;
    }
    if (v->rel_slice < 64U && v->rel_slice != (uint8_t)li) {
        e->rel_slice[li] = v->rel_slice;
        e->rel_margin[li] = v->rel_margin;
    }
    if (v->add_base < 64U && v->add_base != (uint8_t)li) {
        e->add_base[li] = v->add_base;
        e->add_off[li] = v->add_off;
        if (v->add_nowrap) {
            e->add_nowrap |= bit;
        }
    }
}

static void b_env_load_local(const air_benv_t *e, uint32_t li, air_bval_t *out) {
    b_val_top(out);
    if (li >= 64U) return;
    uint64_t bit = UINT64_C(1) << li;
    if ((e->has_intv & bit) != UINT64_C(0)) {
        out->has_intv = 1U;
        out->lo = e->lo[li];
        out->hi = e->hi[li];
    }
    if ((e->has_sl_min & bit) != UINT64_C(0)) {
        out->has_sl_min = 1U;
        out->sl_min = e->sl_min[li];
    }
    if ((e->has_sl_exact & bit) != UINT64_C(0)) {
        out->has_sl_exact = 1U;
        out->sl_exact = e->sl_exact[li];
    }
    if ((e->has_sl_max & bit) != UINT64_C(0)) {
        out->has_sl_max = 1U;
        out->sl_max = e->sl_max[li];
    }
    out->len_slice = e->len_slice[li];
    out->len_sub = e->len_sub[li];
    out->rel_slice = e->rel_slice[li];
    out->rel_margin = e->rel_margin[li];
    out->add_base = e->add_base[li];
    out->add_off = e->add_off[li];
    out->add_nowrap = ((e->add_nowrap & bit) != UINT64_C(0)) ? 1U : 0U;
}

static void b_env_apply_slot(const seed_unit_t *u, air_benv_t *e, uint32_t li, uint32_t slot_idx) {
    if (!u || li >= 64U || slot_idx >= u->slot_count) return;
    const seed_slot_rec_t *s = &u->slots[slot_idx];
    uint64_t bit = UINT64_C(1) << li;
    if (s->type_kind == (uint8_t)SEED_TY_ARENA || s->type_kind == (uint8_t)SEED_TY_VECTOR) {
        uint64_t nlen = (uint64_t)s->aux;
        e->has_sl_min |= bit;
        e->sl_min[li] = nlen;
        e->has_sl_exact |= bit;
        e->sl_exact[li] = nlen;
        e->has_sl_max |= bit;
        e->sl_max[li] = nlen;
    } else if ((s->type_kind == (uint8_t)SEED_TY_FIN || s->type_kind == (uint8_t)SEED_TY_SHIFT) &&
               s->aux > 0U) {
        uint64_t ub = (uint64_t)s->aux - UINT64_C(1);
        if ((e->has_intv & bit) == UINT64_C(0)) {
            e->has_intv |= bit;
            e->lo[li] = UINT64_C(0);
            e->hi[li] = ub;
        } else if (ub < e->hi[li]) {
            e->hi[li] = ub;
            if (e->lo[li] > e->hi[li]) e->lo[li] = e->hi[li];
        }
    } else if (s->type_kind == (uint8_t)SEED_TY_BOOL) {
        if ((e->has_intv & bit) == UINT64_C(0)) {
            e->has_intv |= bit;
            e->lo[li] = UINT64_C(0);
            e->hi[li] = UINT64_C(1);
        } else if (e->hi[li] > UINT64_C(1)) {
            e->hi[li] = UINT64_C(1);
            if (e->lo[li] > UINT64_C(1)) e->lo[li] = UINT64_C(1);
        }
    }
}

static void b_val_join(const air_bval_t *a, const air_bval_t *b, air_bval_t *out) {
    b_val_top(out);
    if (a->has_intv && b->has_intv) {
        out->has_intv = 1U;
        out->lo = (a->lo < b->lo) ? a->lo : b->lo;
        out->hi = (a->hi > b->hi) ? a->hi : b->hi;
    }
    if (a->has_sl_min && b->has_sl_min) {
        out->has_sl_min = 1U;
        out->sl_min = (a->sl_min < b->sl_min) ? a->sl_min : b->sl_min;
    }
    if (a->has_sl_exact && b->has_sl_exact && a->sl_exact == b->sl_exact) {
        out->has_sl_exact = 1U;
        out->sl_exact = a->sl_exact;
    }
    if (a->has_sl_max && b->has_sl_max) {
        out->has_sl_max = 1U;
        out->sl_max = (a->sl_max > b->sl_max) ? a->sl_max : b->sl_max;
    }
    if (a->len_slice < 64U && a->len_slice == b->len_slice && a->len_sub == b->len_sub) {
        out->len_slice = a->len_slice;
        out->len_sub = a->len_sub;
    }
    if (a->rel_slice < 64U && a->rel_slice == b->rel_slice) {
        out->rel_slice = a->rel_slice;
        out->rel_margin = (a->rel_margin < b->rel_margin) ? a->rel_margin : b->rel_margin;
    }
}

static void b_env_join(air_benv_t *dst, const air_benv_t *other) {
    if (other->unreachable && !dst->unreachable) return;
    if (dst->unreachable && !other->unreachable) {
        *dst = *other;
        return;
    }
    dst->unreachable = dst->unreachable && other->unreachable;
    for (uint32_t i = 0U; i < 64U; ++i) {
        air_bval_t va, vb, vj;
        b_env_load_local(dst, i, &va);
        b_env_load_local(other, i, &vb);
        b_val_join(&va, &vb, &vj);
        uint64_t bit = UINT64_C(1) << i;
        dst->has_intv = vj.has_intv ? (dst->has_intv | bit) : (dst->has_intv & ~bit);
        dst->lo[i] = vj.lo;
        dst->hi[i] = vj.hi;
        dst->has_sl_min = vj.has_sl_min ? (dst->has_sl_min | bit) : (dst->has_sl_min & ~bit);
        dst->sl_min[i] = vj.sl_min;
        dst->has_sl_exact = vj.has_sl_exact ? (dst->has_sl_exact | bit) : (dst->has_sl_exact & ~bit);
        dst->sl_exact[i] = vj.sl_exact;
        dst->has_sl_max = vj.has_sl_max ? (dst->has_sl_max | bit) : (dst->has_sl_max & ~bit);
        dst->sl_max[i] = vj.sl_max;
        dst->len_slice[i] = vj.len_slice;
        dst->len_sub[i] = vj.len_sub;
        dst->rel_slice[i] = vj.rel_slice;
        dst->rel_margin[i] = vj.rel_margin;
        if (dst->add_base[i] != other->add_base[i] || dst->add_off[i] != other->add_off[i]) {
            dst->add_base[i] = 0xFFU;
            dst->add_off[i] = 0U;
            dst->add_nowrap &= ~bit;
        } else {
            dst->add_nowrap = ((dst->add_nowrap & other->add_nowrap) & bit)
                                  ? (dst->add_nowrap | bit)
                                  : (dst->add_nowrap & ~bit);
        }
    }
}

static uint32_t b_skip_nop(const seed_unit_t *u, uint32_t node) {
    for (uint32_t g = 0U; g < 32U && node > 0U && node < u->skel_count; ++g) {
        if (u->skel[node].op != SEED_OP_NOP) break;
        node = u->skel[node].a;
    }
    return node;
}

static uint32_t b_as_bvar(const seed_unit_t *u, uint32_t node) {
    uint32_t n = b_skip_nop(u, node);
    if (n > 0U && n < u->skel_count && u->skel[n].op == SEED_OP_BVAR && u->skel[n].a < 64U) {
        return u->skel[n].a;
    }
    return UINT32_C(0xFFFFFFFF);
}

static void b_tighten_lo(air_benv_t *e, uint32_t li, uint64_t new_lo) {
    if (li >= 64U) return;
    uint64_t bit = UINT64_C(1) << li;
    if ((e->has_intv & bit) == UINT64_C(0)) {
        e->has_intv |= bit;
        e->lo[li] = new_lo;
        e->hi[li] = ~UINT64_C(0);
    } else if (new_lo > e->lo[li]) {
        e->lo[li] = new_lo;
        if (e->lo[li] > e->hi[li]) {
            e->unreachable = true;
        }
    }
}

static void b_tighten_hi(air_benv_t *e, uint32_t li, uint64_t new_hi) {
    if (li >= 64U) return;
    uint64_t bit = UINT64_C(1) << li;
    if ((e->has_intv & bit) == UINT64_C(0)) {
        e->has_intv |= bit;
        e->lo[li] = UINT64_C(0);
        e->hi[li] = new_hi;
    } else if (new_hi < e->hi[li]) {
        e->hi[li] = new_hi;
        if (e->lo[li] > e->hi[li]) {
            e->unreachable = true;
        }
    }
}

static void b_tighten_sl_min(air_benv_t *e, uint32_t sl, uint64_t new_min) {
    if (sl >= 64U) return;
    uint64_t bit = UINT64_C(1) << sl;
    if ((e->has_sl_min & bit) == UINT64_C(0) || new_min > e->sl_min[sl]) {
        e->has_sl_min |= bit;
        e->sl_min[sl] = new_min;
    }
}

static void b_set_rel(air_benv_t *e, uint32_t li, uint32_t sl, uint64_t margin) {
    if (li >= 64U || sl >= 64U || li == sl) return;
    if (e->rel_slice[li] == (uint8_t)sl) {
        if (margin > e->rel_margin[li]) {
            e->rel_margin[li] = margin;
        }
    } else if (e->rel_slice[li] >= 64U || margin > e->rel_margin[li]) {
        e->rel_slice[li] = (uint8_t)sl;
        e->rel_margin[li] = margin;
    }
}

static void b_add_diag_uniq(seed_unit_t *u, uint16_t code, uint32_t line, const char *subj,
                            const char *msg, const char *fix) {
    if (!u || u->diag_count >= SEED_MAX_DIAGS) return;
    for (uint32_t i = 0U; i < u->diag_count; ++i) {
        if (u->diags[i].code == code && u->diags[i].line == line &&
            seed_streq(u->diags[i].msg, msg)) {
            return;
        }
    }
    seed_add_diag(u, code, line, subj, msg, fix);
}

static void b_collect_mutated(const seed_unit_t *u, uint32_t node, uint32_t depth,
                              uint64_t *mut_mask) {
    if (!u || node == 0U || node >= u->skel_count || depth > 180U) return;
    uint32_t cur = node;
    while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK) {
        b_collect_mutated(u, u->skel[cur].b, depth + 1U, mut_mask);
        cur = u->skel[cur].a;
    }
    if (cur == 0U || cur >= u->skel_count) return;
    const seed_skel_node_t *n = &u->skel[cur];
    if (n->op == SEED_OP_ASSIGN) {
        uint32_t li = b_as_bvar(u, n->a);
        if (li < 64U) *mut_mask |= (UINT64_C(1) << li);
        b_collect_mutated(u, n->b, depth + 1U, mut_mask);
        return;
    }
    if (n->op == SEED_OP_IF) {
        b_collect_mutated(u, n->a, depth + 1U, mut_mask);
        b_collect_mutated(u, n->b, depth + 1U, mut_mask);
        b_collect_mutated(u, n->c & 0xFFFFU, depth + 1U, mut_mask);
        return;
    }
    if (n->op == SEED_OP_STEP) {
        if ((n->flags & 2U) != 0U && n->b > 0U && n->b < u->skel_count &&
            u->skel[n->b].op == SEED_OP_ARG) {
            b_collect_mutated(u, u->skel[n->b].a, depth + 1U, mut_mask);
            b_collect_mutated(u, u->skel[n->b].b, depth + 1U, mut_mask);
        } else {
            b_collect_mutated(u, n->b, depth + 1U, mut_mask);
        }
        return;
    }
    if (n->op == SEED_OP_MATCH) {
        b_collect_mutated(u, n->a, depth + 1U, mut_mask);
        uint32_t arm = n->b;
        for (uint32_t g = 0U; g < 64U && arm > 0U && arm < u->skel_count; ++g) {
            if (u->skel[arm].op != SEED_OP_MATCH_ARM) break;
            b_collect_mutated(u, u->skel[arm].b, depth + 1U, mut_mask);
            arm = u->skel[arm].c;
        }
        return;
    }
    if (n->op == SEED_OP_LET || n->op == SEED_OP_CALL || n->op == SEED_OP_STRUCT_LIT) {
        b_collect_mutated(u, n->b, depth + 1U, mut_mask);
        return;
    }
    if (n->op == SEED_OP_PROVIDE_SCOPE) {
        b_collect_mutated(u, n->b, depth + 1U, mut_mask);
        b_collect_mutated(u, n->c, depth + 1U, mut_mask);
        return;
    }
    if (n->op == SEED_OP_ARG) {
        b_collect_mutated(u, n->a, depth + 1U, mut_mask);
        b_collect_mutated(u, n->b, depth + 1U, mut_mask);
        return;
    }
}

static void b_walk_node(air_bctx_t *ctx, air_benv_t *env, uint32_t node, uint32_t depth,
                        air_bval_t *out);

static void b_eval_pure(const seed_unit_t *u, air_benv_t *env, uint32_t node, uint32_t depth,
                        air_bval_t *out) {
    air_bctx_t pctx;
    seed_memset_s(&pctx, 0U, sizeof(pctx));
    pctx.u = (seed_unit_t *)(uintptr_t)u;
    pctx.stats = NULL;
    b_walk_node(&pctx, env, node, depth, out);
}

static void b_apply_cond(const seed_unit_t *u, air_benv_t *env, uint32_t cond, bool want_true,
                         uint32_t depth) {
    if (!u || !env || cond == 0U || cond >= u->skel_count || depth > 32U) return;
    uint32_t cid = b_skip_nop(u, cond);
    if (cid == 0U || cid >= u->skel_count) return;
    const seed_skel_node_t *cn = &u->skel[cid];

    if (cn->op == SEED_OP_BOOL) {
        bool bv = (cn->a != 0U);
        if (bv != want_true) env->unreachable = true;
        return;
    }
    if (cn->op == SEED_OP_LNOT) {
        b_apply_cond(u, env, cn->a, !want_true, depth + 1U);
        return;
    }
    if (cn->op == SEED_OP_LAND) {
        if (want_true) {
            b_apply_cond(u, env, cn->a, true, depth + 1U);
            b_apply_cond(u, env, cn->b, true, depth + 1U);
        }
        return;
    }
    if (cn->op == SEED_OP_LOR) {
        if (!want_true) {
            b_apply_cond(u, env, cn->a, false, depth + 1U);
            b_apply_cond(u, env, cn->b, false, depth + 1U);
        }
        return;
    }

    uint8_t op = cn->op;
    if (op != SEED_OP_CMP_LT && op != SEED_OP_CMP_LE && op != SEED_OP_CMP_GT &&
        op != SEED_OP_CMP_GE && op != SEED_OP_CMP_EQ && op != SEED_OP_CMP_NE) {
        return;
    }
    if (!want_true) {
        if (op == SEED_OP_CMP_LT) op = SEED_OP_CMP_GE;
        else if (op == SEED_OP_CMP_LE) op = SEED_OP_CMP_GT;
        else if (op == SEED_OP_CMP_GT) op = SEED_OP_CMP_LE;
        else if (op == SEED_OP_CMP_GE) op = SEED_OP_CMP_LT;
        else if (op == SEED_OP_CMP_EQ) op = SEED_OP_CMP_NE;
        else if (op == SEED_OP_CMP_NE) op = SEED_OP_CMP_EQ;
    }

    uint32_t lhs = cn->a;
    uint32_t rhs = cn->b;
    if (op == SEED_OP_CMP_GT) {
        op = SEED_OP_CMP_LT;
        lhs = cn->b;
        rhs = cn->a;
    } else if (op == SEED_OP_CMP_GE) {
        op = SEED_OP_CMP_LE;
        lhs = cn->b;
        rhs = cn->a;
    }

    air_bval_t vl, vr;
    b_eval_pure(u, env, lhs, 0U, &vl);
    b_eval_pure(u, env, rhs, 0U, &vr);
    uint32_t lx = b_as_bvar(u, lhs);
    uint32_t rx = b_as_bvar(u, rhs);

    if (op == SEED_OP_CMP_EQ) {
        if (lx < 64U && vr.has_intv) {
            b_tighten_lo(env, lx, vr.lo);
            b_tighten_hi(env, lx, vr.hi);
        }
        if (rx < 64U && vl.has_intv) {
            b_tighten_lo(env, rx, vl.lo);
            b_tighten_hi(env, rx, vl.hi);
        }
        if (vr.len_slice < 64U && vl.has_intv && vl.lo <= (~UINT64_C(0) - vr.len_sub)) {
            b_tighten_sl_min(env, vr.len_slice, vl.lo + vr.len_sub);
        }
        if (vl.len_slice < 64U && vr.has_intv && vr.lo <= (~UINT64_C(0) - vl.len_sub)) {
            b_tighten_sl_min(env, vl.len_slice, vr.lo + vl.len_sub);
        }
        return;
    }
    if (op == SEED_OP_CMP_NE) {
        if (lx < 64U && vr.has_intv && vr.lo == vr.hi) {
            if (vr.lo == UINT64_C(0)) b_tighten_lo(env, lx, UINT64_C(1));
            if (vl.has_intv && vl.lo == vl.hi && vl.lo == vr.lo) env->unreachable = true;
        }
        if (rx < 64U && vl.has_intv && vl.lo == vl.hi) {
            if (vl.lo == UINT64_C(0)) b_tighten_lo(env, rx, UINT64_C(1));
            if (vr.has_intv && vr.lo == vr.hi && vr.lo == vl.lo) env->unreachable = true;
        }
        return;
    }

    /* Only refine unsigned inequalities (< / <=) when SEED_CMP_UNSIGNED is set */
    if ((cn->flags & SEED_CMP_UNSIGNED) == 0U) {
        return;
    }
    bool strict = (op == SEED_OP_CMP_LT);

    /* R0: Detect overflow-free proof `off <= end` where `end == off wrap+ K` */
    if (!strict && lx < 64U && rx < 64U && env->add_base[rx] == (uint8_t)lx) {
        env->add_nowrap |= (UINT64_C(1) << rx);
    }

    /* R1: Tighten upper bound on lhs */
    if (lx < 64U && vr.has_intv) {
        if (strict) {
            if (vr.hi == UINT64_C(0)) {
                env->unreachable = true;
            } else {
                b_tighten_hi(env, lx, vr.hi - UINT64_C(1));
            }
        } else {
            b_tighten_hi(env, lx, vr.hi);
        }
    }

    /* R2: Tighten lower bound on rhs and underlying slice_len(s) */
    if (vl.has_intv) {
        if (strict && vl.lo == ~UINT64_C(0)) {
            env->unreachable = true;
        } else {
            uint64_t min_r = strict ? (vl.lo + UINT64_C(1)) : vl.lo;
            if (rx < 64U) {
                b_tighten_lo(env, rx, min_r);
            }
            if (vr.len_slice < 64U && min_r <= (~UINT64_C(0) - vr.len_sub)) {
                b_tighten_sl_min(env, vr.len_slice, min_r + vr.len_sub);
            }
        }
    }

    /* R3: Relational upper bound against slice_len(s) - vr.len_sub */
    if (vr.len_slice < 64U) {
        uint64_t extra = strict ? UINT64_C(1) : UINT64_C(0);
        if (lx < 64U) {
            if (vr.len_sub <= (~UINT64_C(0) - extra)) {
                uint64_t m = vr.len_sub + extra;
                b_set_rel(env, lx, vr.len_slice, m);
            }
            /* If lx is a local `end = base + K` proved non-wrapping */
            if (env->add_base[lx] < 64U &&
                (env->add_nowrap & (UINT64_C(1) << lx)) != UINT64_C(0)) {
                uint64_t k = (uint64_t)env->add_off[lx];
                if (vr.len_sub <= (~UINT64_C(0) - extra) &&
                    (vr.len_sub + extra) <= (~UINT64_C(0) - k)) {
                    b_set_rel(env, env->add_base[lx], vr.len_slice, vr.len_sub + extra + k);
                }
            }
        } else {
            uint32_t ln = b_skip_nop(u, lhs);
            if (ln > 0U && ln < u->skel_count &&
                (u->skel[ln].op == SEED_OP_ADD || u->skel[ln].op == SEED_OP_ADD_WRAP)) {
                uint32_t base_v = UINT32_C(0xFFFFFFFF);
                uint64_t k = UINT64_C(0);
                bool matched = false;
                uint32_t la = b_as_bvar(u, u->skel[ln].a);
                uint32_t lb = b_as_bvar(u, u->skel[ln].b);
                if (la < 64U && const_val_u64(u, u->skel[ln].b, &k)) {
                    base_v = la;
                    matched = true;
                } else if (lb < 64U && const_val_u64(u, u->skel[ln].a, &k)) {
                    base_v = lb;
                    matched = true;
                }
                if (matched && base_v < 64U && k <= UINT64_C(0x10000000)) {
                    bool no_wrap = (u->skel[ln].op == SEED_OP_ADD);
                    if (!no_wrap) {
                        uint64_t bbit = UINT64_C(1) << base_v;
                        if (((env->has_intv & bbit) != UINT64_C(0) &&
                             env->hi[base_v] <= (~UINT64_C(0) - k)) ||
                            env->rel_slice[base_v] == vr.len_slice) {
                            no_wrap = true;
                        }
                    }
                    if (no_wrap && vr.len_sub <= (~UINT64_C(0) - extra) &&
                        (vr.len_sub + extra) <= (~UINT64_C(0) - k)) {
                        b_set_rel(env, base_v, vr.len_slice, vr.len_sub + extra + k);
                    }
                }
            }
        }
    }
}

static void b_check_access(air_bctx_t *ctx, const air_benv_t *env, uint32_t node,
                           uint32_t base_node, const air_bval_t *vbase, const air_bval_t *voff,
                           uint64_t width, uint32_t line) {
    if (!ctx || !ctx->stats || node == 0U || node >= ctx->u->skel_count) return;
    seed_skel_node_t *n = &ctx->u->skel[node];
    n->flags &= (uint8_t)(~SEED_NODE_BOUNDS_PROVED);
    ctx->stats->total_accesses++;

    bool proved_intv = (vbase->has_sl_min != 0U && voff->has_intv != 0U &&
                        voff->hi <= vbase->sl_min && (vbase->sl_min - voff->hi) >= width);
    uint32_t base_lv = b_as_bvar(ctx->u, base_node);
    bool proved_rel = (base_lv < 64U && voff->rel_slice == (uint8_t)base_lv &&
                       voff->rel_margin >= width);

    if (proved_intv || proved_rel) {
        n->flags |= SEED_NODE_BOUNDS_PROVED;
        ctx->stats->proved_accesses++;
        return;
    }

    char fname[SEED_MAX_IDENT];
    seed_sym_read(ctx->u, ctx->u->fns[ctx->fn_idx].name_sym, fname, sizeof(fname));
    uint32_t err_ln = (line > 0U) ? line : ctx->u->fns[ctx->fn_idx].line;

    bool oob_exact = (!env->unreachable && vbase->has_sl_exact != 0U && voff->has_intv != 0U &&
                      (voff->lo > vbase->sl_exact || (vbase->sl_exact - voff->lo) < width));
    bool oob_strict = (ctx->strict_bounds && !env->unreachable && vbase->has_sl_max != 0U &&
                       voff->has_intv != 0U &&
                       (voff->lo > vbase->sl_max || (vbase->sl_max - voff->lo) < width));
    if (oob_exact || oob_strict) {
        ctx->stats->oob_errors++;
        b_add_diag_uniq(ctx->u, 302U, err_ln, fname, "index/offset statically out of bounds",
                        "keep index + width <= slice length");
        return;
    }

    ctx->stats->unproved_accesses++;
    if (ctx->strict_bounds) {
        b_add_diag_uniq(ctx->u, 302U, err_ln, fname,
                        "unproved slice/arena bounds; add Fin<N> or guard",
                        "use Fin<N>, step(N), or if off + w <= slice_len(s)");
    }
}

static void b_walk_node(air_bctx_t *ctx, air_benv_t *env, uint32_t node, uint32_t depth,
                        air_bval_t *out) {
    b_val_top(out);
    if (!ctx || !ctx->u || !env || node == 0U || node >= ctx->u->skel_count || depth > 180U) {
        return;
    }
    seed_unit_t *u = ctx->u;
    const seed_skel_node_t *n = &u->skel[node];
    uint32_t nd = depth + 1U;

    switch ((seed_op_t)n->op) {
    case SEED_OP_NOP:
        b_walk_node(ctx, env, n->a, nd, out);
        return;
    case SEED_OP_CONST: {
        uint64_t cv = (uint64_t)n->a | ((uint64_t)n->b << 32U);
        out->has_intv = 1U;
        out->lo = cv;
        out->hi = cv;
        return;
    }
    case SEED_OP_BOOL: {
        uint64_t bv = (n->a != 0U) ? UINT64_C(1) : UINT64_C(0);
        out->has_intv = 1U;
        out->lo = bv;
        out->hi = bv;
        return;
    }
    case SEED_OP_BVAR:
        if (n->a < 64U) {
            b_env_load_local(env, n->a, out);
        }
        return;
    case SEED_OP_BLOCK: {
        uint32_t stmts[256];
        uint32_t cnt = 0U;
        uint32_t cur = node;
        while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK && cnt < 255U) {
            stmts[cnt++] = u->skel[cur].b;
            cur = u->skel[cur].a;
        }
        stmts[cnt++] = cur;
        air_bval_t tmp;
        for (uint32_t si = cnt; si > 0U; --si) {
            b_walk_node(ctx, env, stmts[si - 1U], nd, &tmp);
        }
        *out = tmp;
        return;
    }
    case SEED_OP_RET: {
        b_walk_node(ctx, env, n->a, nd, out);
        if (ctx->stats) {
            if (!ctx->ret_seen) {
                ctx->ret_seen = true;
                ctx->ret_has_intv = (out->has_intv != 0U);
                ctx->ret_lo = out->lo;
                ctx->ret_hi = out->hi;
            } else if (ctx->ret_has_intv && out->has_intv) {
                if (out->lo < ctx->ret_lo) ctx->ret_lo = out->lo;
                if (out->hi > ctx->ret_hi) ctx->ret_hi = out->hi;
            } else {
                ctx->ret_has_intv = false;
            }
        }
        return;
    }
    case SEED_OP_LET: {
        air_bval_t vr;
        b_val_top(&vr);
        if (n->b != 0U) {
            b_walk_node(ctx, env, n->b, nd, &vr);
        }
        if (ctx->stats && n->a < 64U) {
            b_env_store_local(env, n->a, &vr);
            if (n->slot_idx > 0U && n->slot_idx < u->slot_count) {
                b_env_apply_slot(u, env, n->a, n->slot_idx);
            }
        }
        *out = vr;
        return;
    }
    case SEED_OP_ASSIGN: {
        air_bval_t vr;
        b_walk_node(ctx, env, n->b, nd, &vr);
        if (ctx->stats) {
            uint32_t li = b_as_bvar(u, n->a);
            if (li < 64U) {
                b_env_store_local(env, li, &vr);
            }
        }
        *out = vr;
        return;
    }
    case SEED_OP_ARRAY_LIT: {
        if (n->c == 1U) {
            air_bval_t tmp;
            b_walk_node(ctx, env, n->a, nd, &tmp);
        } else {
            uint32_t cur = n->a;
            for (uint32_t g = 0U; g < 256U && cur > 0U && cur < u->skel_count; ++g) {
                air_bval_t tmp;
                uint32_t expr = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
                b_walk_node(ctx, env, expr, nd, &tmp);
                cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
            }
        }
        out->has_sl_min = 1U;
        out->sl_min = (uint64_t)n->b;
        out->has_sl_exact = 1U;
        out->sl_exact = (uint64_t)n->b;
        out->has_sl_max = 1U;
        out->sl_max = (uint64_t)n->b;
        return;
    }
    case SEED_OP_STRUCT_LIT: {
        uint32_t cur = n->b;
        for (uint32_t g = 0U; g < 64U && cur > 0U && cur < u->skel_count; ++g) {
            if (u->skel[cur].op != SEED_OP_ARG) break;
            air_bval_t tmp;
            b_walk_node(ctx, env, u->skel[cur].a, nd, &tmp);
            cur = u->skel[cur].b;
        }
        return;
    }
    case SEED_OP_FIELD_GET: {
        air_bval_t vb;
        b_walk_node(ctx, env, n->a, nd, &vb);
        if (g_node_ty[node].ty == (uint8_t)SEED_TY_VECTOR && g_node_ty[node].aux > 0U) {
            uint64_t vlen = (uint64_t)g_node_ty[node].aux;
            out->has_sl_min = 1U;
            out->sl_min = vlen;
            out->has_sl_exact = 1U;
            out->sl_exact = vlen;
            out->has_sl_max = 1U;
            out->sl_max = vlen;
        }
        return;
    }
    case SEED_OP_FIELD_SET: {
        air_bval_t va, vc;
        b_walk_node(ctx, env, n->a, nd, &va);
        b_walk_node(ctx, env, n->c, nd, &vc);
        return;
    }
    case SEED_OP_SLICE_LEN: {
        air_bval_t vs;
        b_walk_node(ctx, env, n->a, nd, &vs);
        uint32_t sl = b_as_bvar(u, n->a);
        if (sl < 64U) {
            out->len_slice = (uint8_t)sl;
            out->len_sub = UINT64_C(0);
        }
        if (vs.has_sl_exact) {
            out->has_intv = 1U;
            out->lo = vs.sl_exact;
            out->hi = vs.sl_exact;
        } else if (vs.has_sl_min || vs.has_sl_max) {
            uint64_t lo = vs.has_sl_min ? vs.sl_min : UINT64_C(0);
            uint64_t hi = vs.has_sl_max ? vs.sl_max : ~UINT64_C(0);
            if (lo <= hi && (lo > UINT64_C(0) || hi < ~UINT64_C(0))) {
                out->has_intv = 1U;
                out->lo = lo;
                out->hi = hi;
            }
        }
        return;
    }
    case SEED_OP_SLICE_FROM: {
        air_bval_t va, vk;
        b_walk_node(ctx, env, n->a, nd, &va);
        b_walk_node(ctx, env, n->b, nd, &vk);
        if (va.has_sl_min && vk.has_intv) {
            out->has_sl_min = 1U;
            out->sl_min = (va.sl_min < vk.lo) ? va.sl_min : vk.lo;
        }
        if (va.has_sl_max && vk.has_intv) {
            out->has_sl_max = 1U;
            out->sl_max = (va.sl_max < vk.hi) ? va.sl_max : vk.hi;
        } else if (va.has_sl_max) {
            out->has_sl_max = 1U;
            out->sl_max = va.sl_max;
        } else if (vk.has_intv) {
            out->has_sl_max = 1U;
            out->sl_max = vk.hi;
        }
        return;
    }
    case SEED_OP_SLICE_SUB: {
        air_bval_t vs, voff, vl;
        b_walk_node(ctx, env, n->a, nd, &vs);
        b_walk_node(ctx, env, n->b, nd, &voff);
        b_walk_node(ctx, env, n->c, nd, &vl);
        if (vs.has_sl_min && voff.has_intv && vl.has_intv &&
            voff.hi <= vs.sl_min && (vs.sl_min - voff.hi) >= vl.hi) {
            out->has_sl_min = 1U;
            out->sl_min = vl.lo;
        }
        if (vl.has_intv) {
            out->has_sl_max = 1U;
            out->sl_max = vl.hi;
        }
        if (vs.has_sl_max && (!out->has_sl_max || vs.sl_max < out->sl_max)) {
            out->has_sl_max = 1U;
            out->sl_max = vs.sl_max;
        }
        return;
    }
    case SEED_OP_SLICE_COPY: {
        air_bval_t tmp;
        b_walk_node(ctx, env, n->a, nd, &tmp);
        uint32_t cur = n->b;
        for (uint32_t ai = 0U; ai < 4U && cur > 0U && cur < u->skel_count; ++ai) {
            uint32_t expr = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
            b_walk_node(ctx, env, expr, nd, &tmp);
            cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
        }
        return;
    }
    case SEED_OP_INDEX_GET: {
        air_bval_t vb, vo;
        b_walk_node(ctx, env, n->a, nd, &vb);
        b_walk_node(ctx, env, n->b, nd, &vo);
        b_check_access(ctx, env, node, n->a, &vb, &vo, UINT64_C(1), n->c);
        if (g_node_ty[n->a].ty == (uint8_t)SEED_TY_SLICE ||
            g_node_ty[n->a].ty == (uint8_t)SEED_TY_ARENA) {
            uint8_t et = g_node_ty[n->a].elem_ty;
            if (et == (uint8_t)SEED_TY_U8 || et == 0U) {
                out->has_intv = 1U;
                out->lo = UINT64_C(0);
                out->hi = UINT64_C(255);
            } else if (et == (uint8_t)SEED_TY_U32) {
                out->has_intv = 1U;
                out->lo = UINT64_C(0);
                out->hi = UINT64_C(0xFFFFFFFF);
            }
        }
        return;
    }
    case SEED_OP_INDEX_SET: {
        air_bval_t vb, vo, vv;
        b_walk_node(ctx, env, n->a, nd, &vb);
        b_walk_node(ctx, env, n->b, nd, &vo);
        b_walk_node(ctx, env, n->c, nd, &vv);
        b_check_access(ctx, env, node, n->a, &vb, &vo, UINT64_C(1), 0U);
        return;
    }
    case SEED_OP_SLICE_LOAD_U32:
    case SEED_OP_SLICE_LOAD_U64:
    case SEED_OP_R4_LOAD: {
        air_bval_t vb, vo;
        b_walk_node(ctx, env, n->a, nd, &vb);
        b_walk_node(ctx, env, n->b, nd, &vo);
        uint64_t w = (n->op == SEED_OP_SLICE_LOAD_U32)
                         ? UINT64_C(4)
                         : ((n->op == SEED_OP_SLICE_LOAD_U64) ? UINT64_C(8) : UINT64_C(16));
        b_check_access(ctx, env, node, n->a, &vb, &vo, w, n->c);
        if (n->op == SEED_OP_SLICE_LOAD_U32) {
            out->has_intv = 1U;
            out->lo = UINT64_C(0);
            out->hi = UINT64_C(0xFFFFFFFF);
        }
        return;
    }
    case SEED_OP_SLICE_STORE_U32:
    case SEED_OP_SLICE_STORE_U64:
    case SEED_OP_R4_STORE: {
        air_bval_t vb, vo, vv;
        b_walk_node(ctx, env, n->a, nd, &vb);
        b_walk_node(ctx, env, n->b, nd, &vo);
        b_walk_node(ctx, env, n->c, nd, &vv);
        uint64_t w = (n->op == SEED_OP_SLICE_STORE_U32)
                         ? UINT64_C(4)
                         : ((n->op == SEED_OP_SLICE_STORE_U64) ? UINT64_C(8) : UINT64_C(16));
        b_check_access(ctx, env, node, n->a, &vb, &vo, w, 0U);
        return;
    }
    case SEED_OP_ADD:
    case SEED_OP_ADD_WRAP: {
        air_bval_t va, vb;
        b_walk_node(ctx, env, n->a, nd, &va);
        b_walk_node(ctx, env, n->b, nd, &vb);
        if (va.has_intv && vb.has_intv && va.hi <= (~UINT64_C(0) - vb.hi)) {
            out->has_intv = 1U;
            out->lo = va.lo + vb.lo;
            out->hi = va.hi + vb.hi;
        }
        if (va.rel_slice < 64U && vb.has_intv && vb.hi < va.rel_margin) {
            out->rel_slice = va.rel_slice;
            out->rel_margin = va.rel_margin - vb.hi;
        } else if (vb.rel_slice < 64U && va.has_intv && va.hi < vb.rel_margin) {
            out->rel_slice = vb.rel_slice;
            out->rel_margin = vb.rel_margin - va.hi;
        }
        uint32_t la = b_as_bvar(u, n->a);
        uint32_t lb = b_as_bvar(u, n->b);
        if (la < 64U && vb.has_intv && vb.lo == vb.hi && vb.lo <= UINT64_C(0x10000000)) {
            out->add_base = (uint8_t)la;
            out->add_off = (uint32_t)vb.lo;
            if (va.has_intv && va.hi <= (~UINT64_C(0) - vb.lo)) out->add_nowrap = 1U;
        } else if (lb < 64U && va.has_intv && va.lo == va.hi && va.lo <= UINT64_C(0x10000000)) {
            out->add_base = (uint8_t)lb;
            out->add_off = (uint32_t)va.lo;
            if (vb.has_intv && vb.hi <= (~UINT64_C(0) - va.lo)) out->add_nowrap = 1U;
        }
        return;
    }
    case SEED_OP_SUB:
    case SEED_OP_SUB_WRAP: {
        air_bval_t va, vb;
        b_walk_node(ctx, env, n->a, nd, &va);
        b_walk_node(ctx, env, n->b, nd, &vb);
        if (va.has_intv && vb.has_intv && va.lo >= vb.hi) {
            out->has_intv = 1U;
            out->lo = va.lo - vb.hi;
            out->hi = va.hi - vb.lo;
        }
        if (va.len_slice < 64U && vb.has_intv && vb.lo == vb.hi) {
            uint64_t c = vb.lo;
            uint64_t sbit = UINT64_C(1) << va.len_slice;
            bool no_uf = (va.has_intv && va.lo >= c) ||
                         ((env->has_sl_min & sbit) != UINT64_C(0) &&
                          env->sl_min[va.len_slice] >= va.len_sub &&
                          (env->sl_min[va.len_slice] - va.len_sub) >= c);
            if (no_uf && va.len_sub <= (~UINT64_C(0) - c)) {
                out->len_slice = va.len_slice;
                out->len_sub = va.len_sub + c;
            }
        }
        if (va.rel_slice < 64U && vb.has_intv && va.has_intv && va.lo >= vb.hi) {
            out->rel_slice = va.rel_slice;
            out->rel_margin = (va.rel_margin <= (~UINT64_C(0) - vb.lo))
                                  ? (va.rel_margin + vb.lo)
                                  : ~UINT64_C(0);
        }
        return;
    }
    case SEED_OP_SUB_SAT: {
        air_bval_t va, vb;
        b_walk_node(ctx, env, n->a, nd, &va);
        b_walk_node(ctx, env, n->b, nd, &vb);
        if (va.has_intv && vb.has_intv) {
            out->has_intv = 1U;
            out->lo = (va.lo > vb.hi) ? (va.lo - vb.hi) : UINT64_C(0);
            out->hi = (va.hi > vb.lo) ? (va.hi - vb.lo) : UINT64_C(0);
        }
        return;
    }
    case SEED_OP_MUL:
    case SEED_OP_MUL_WRAP: {
        air_bval_t va, vb;
        b_walk_node(ctx, env, n->a, nd, &va);
        b_walk_node(ctx, env, n->b, nd, &vb);
        if (va.has_intv && vb.has_intv) {
            if (va.hi == UINT64_C(0) || vb.hi == UINT64_C(0)) {
                out->has_intv = 1U;
                out->lo = UINT64_C(0);
                out->hi = UINT64_C(0);
            } else if (va.hi <= UINT64_C(0xFFFFFFFF) && vb.hi <= UINT64_C(0xFFFFFFFF)) {
                out->has_intv = 1U;
                out->lo = va.lo * vb.lo;
                out->hi = va.hi * vb.hi;
            }
        }
        return;
    }
    case SEED_OP_SHL: {
        air_bval_t va, vb;
        b_walk_node(ctx, env, n->a, nd, &va);
        b_walk_node(ctx, env, n->b, nd, &vb);
        if (va.has_intv && vb.has_intv && vb.lo == vb.hi && vb.lo < UINT64_C(64)) {
            uint32_t k = (uint32_t)vb.lo;
            if (k == 0U) {
                out->has_intv = 1U;
                out->lo = va.lo;
                out->hi = va.hi;
            } else if ((va.hi >> (64U - k)) == UINT64_C(0)) {
                out->has_intv = 1U;
                out->lo = va.lo << k;
                out->hi = va.hi << k;
            }
        }
        return;
    }
    case SEED_OP_SHR: {
        air_bval_t va, vb;
        b_walk_node(ctx, env, n->a, nd, &va);
        b_walk_node(ctx, env, n->b, nd, &vb);
        if (vb.has_intv && vb.lo == vb.hi && vb.lo < UINT64_C(64)) {
            uint32_t k = (uint32_t)vb.lo;
            uint64_t alo = va.has_intv ? va.lo : UINT64_C(0);
            uint64_t ahi = va.has_intv ? va.hi : ~UINT64_C(0);
            out->has_intv = 1U;
            out->lo = alo >> k;
            out->hi = ahi >> k;
        }
        return;
    }
    case SEED_OP_BAND: {
        air_bval_t va, vb;
        b_walk_node(ctx, env, n->a, nd, &va);
        b_walk_node(ctx, env, n->b, nd, &vb);
        if (va.has_intv && vb.has_intv && va.lo == va.hi && vb.lo == vb.hi) {
            out->has_intv = 1U;
            out->lo = va.lo & vb.lo;
            out->hi = out->lo;
        } else {
            uint64_t hi = ~UINT64_C(0);
            if (va.has_intv && va.hi < hi) hi = va.hi;
            if (vb.has_intv && vb.hi < hi) hi = vb.hi;
            if (hi < ~UINT64_C(0)) {
                out->has_intv = 1U;
                out->lo = UINT64_C(0);
                out->hi = hi;
            }
        }
        return;
    }
    case SEED_OP_BOR:
    case SEED_OP_BXOR: {
        air_bval_t va, vb;
        b_walk_node(ctx, env, n->a, nd, &va);
        b_walk_node(ctx, env, n->b, nd, &vb);
        if (va.has_intv && vb.has_intv) {
            if (va.lo == va.hi && vb.lo == vb.hi) {
                out->has_intv = 1U;
                out->lo = (n->op == SEED_OP_BOR) ? (va.lo | vb.lo) : (va.lo ^ vb.lo);
                out->hi = out->lo;
            } else if (va.hi <= (~UINT64_C(0) - vb.hi)) {
                out->has_intv = 1U;
                out->lo = (n->op == SEED_OP_BOR)
                              ? ((va.lo > vb.lo) ? va.lo : vb.lo)
                              : UINT64_C(0);
                out->hi = va.hi + vb.hi;
            }
        }
        return;
    }
    case SEED_OP_CLZ:
    case SEED_OP_CTZ:
    case SEED_OP_POPCNT: {
        air_bval_t va;
        b_walk_node(ctx, env, n->a, nd, &va);
        out->has_intv = 1U;
        out->lo = UINT64_C(0);
        out->hi = UINT64_C(64);
        return;
    }
    case SEED_OP_SELECT: {
        air_bval_t vc, vb, vd;
        b_walk_node(ctx, env, n->a, nd, &vc);
        if (g_benv_top + 2U <= BENV_POOL_CAP) {
            uint32_t pi = g_benv_top;
            g_benv_top += 2U;
            g_benv_pool[pi] = *env;
            g_benv_pool[pi + 1U] = *env;
            b_apply_cond(u, &g_benv_pool[pi], n->a, true, 0U);
            b_apply_cond(u, &g_benv_pool[pi + 1U], n->a, false, 0U);
            b_walk_node(ctx, &g_benv_pool[pi], n->b, nd, &vb);
            b_walk_node(ctx, &g_benv_pool[pi + 1U], n->c, nd, &vd);
            g_benv_top = pi;
        } else {
            b_walk_node(ctx, env, n->b, nd, &vb);
            b_walk_node(ctx, env, n->c, nd, &vd);
        }
        b_val_join(&vb, &vd, out);
        return;
    }
    case SEED_OP_IF: {
        uint32_t el = n->c & 0xFFFFU;
        air_bval_t vc, vt, ve;
        b_val_top(&vt);
        b_val_top(&ve);
        b_walk_node(ctx, env, n->a, nd, &vc);
        if (g_benv_top + 2U <= BENV_POOL_CAP) {
            uint32_t pi = g_benv_top;
            g_benv_top += 2U;
            g_benv_pool[pi] = *env;
            g_benv_pool[pi + 1U] = *env;
            b_apply_cond(u, &g_benv_pool[pi], n->a, true, 0U);
            b_walk_node(ctx, &g_benv_pool[pi], n->b, nd, &vt);
            b_apply_cond(u, &g_benv_pool[pi + 1U], n->a, false, 0U);
            if (el != 0U) {
                b_walk_node(ctx, &g_benv_pool[pi + 1U], el, nd, &ve);
            }
            if (ctx->stats) {
                *env = g_benv_pool[pi];
                b_env_join(env, &g_benv_pool[pi + 1U]);
            }
            if (g_benv_pool[pi].unreachable && !g_benv_pool[pi + 1U].unreachable) {
                *out = ve;
            } else if (!g_benv_pool[pi].unreachable && g_benv_pool[pi + 1U].unreachable) {
                *out = vt;
            } else if (el != 0U) {
                b_val_join(&vt, &ve, out);
            } else {
                *out = vt;
            }
            g_benv_top = pi;
        } else {
            b_walk_node(ctx, env, n->b, nd, &vt);
            if (el != 0U) b_walk_node(ctx, env, el, nd, &ve);
            b_val_join(&vt, &ve, out);
        }
        return;
    }
    case SEED_OP_STEP: {
        bool has_lim = ((n->flags & 1U) != 0U && n->slot_idx > 0U);
        air_bval_t vlim;
        b_val_top(&vlim);
        if (has_lim) {
            b_walk_node(ctx, env, n->slot_idx, nd, &vlim);
        }
        uint32_t where_expr = 0U;
        uint32_t body_node = n->b;
        if ((n->flags & 2U) != 0U && n->b > 0U && n->b < u->skel_count &&
            u->skel[n->b].op == SEED_OP_ARG) {
            where_expr = u->skel[n->b].a;
            body_node = u->skel[n->b].b;
        }
        uint64_t mut_mask = UINT64_C(0);
        b_collect_mutated(u, body_node, 0U, &mut_mask);
        if (where_expr != 0U) b_collect_mutated(u, where_expr, 0U, &mut_mask);

        uint32_t loop_lidx = n->c & 0xFFFFU;
        if (g_benv_top + 1U <= BENV_POOL_CAP) {
            uint32_t pi = g_benv_top++;
            g_benv_pool[pi] = *env;
            for (uint32_t vi = 0U; vi < 64U; ++vi) {
                if ((mut_mask & (UINT64_C(1) << vi)) != UINT64_C(0)) {
                    b_env_widen_local(&g_benv_pool[pi], vi);
                }
            }
            if (n->a == 0U) {
                g_benv_pool[pi].unreachable = true;
            } else if (loop_lidx < 64U) {
                b_env_widen_local(&g_benv_pool[pi], loop_lidx);
                uint64_t ihi = (uint64_t)n->a - UINT64_C(1);
                if (has_lim && vlim.has_intv) {
                    if (vlim.hi == UINT64_C(0)) {
                        g_benv_pool[pi].unreachable = true;
                    } else if ((vlim.hi - UINT64_C(1)) < ihi) {
                        ihi = vlim.hi - UINT64_C(1);
                    }
                }
                g_benv_pool[pi].has_intv |= (UINT64_C(1) << loop_lidx);
                g_benv_pool[pi].lo[loop_lidx] = UINT64_C(0);
                g_benv_pool[pi].hi[loop_lidx] = ihi;
                if (has_lim && vlim.len_slice < 64U && vlim.len_slice != (uint8_t)loop_lidx) {
                    uint64_t m = (vlim.len_sub < ~UINT64_C(0)) ? (vlim.len_sub + UINT64_C(1))
                                                               : ~UINT64_C(0);
                    b_set_rel(&g_benv_pool[pi], loop_lidx, vlim.len_slice, m);
                }
            }
            air_bval_t tmp;
            if (where_expr != 0U) {
                b_walk_node(ctx, &g_benv_pool[pi], where_expr, nd, &tmp);
                b_apply_cond(u, &g_benv_pool[pi], where_expr, true, 0U);
            }
            b_walk_node(ctx, &g_benv_pool[pi], body_node, nd, &tmp);
            g_benv_top = pi;
        }
        if (ctx->stats) {
            for (uint32_t vi = 0U; vi < 64U; ++vi) {
                if ((mut_mask & (UINT64_C(1) << vi)) != UINT64_C(0)) {
                    b_env_widen_local(env, vi);
                }
            }
        }
        return;
    }
    case SEED_OP_MATCH: {
        air_bval_t vs;
        b_walk_node(ctx, env, n->a, nd, &vs);
        uint32_t sx = b_as_bvar(u, n->a);
        bool have_res = false;
        air_bval_t acc_v;
        b_val_top(&acc_v);
        if (g_benv_top + 2U <= BENV_POOL_CAP) {
            uint32_t pi = g_benv_top;
            g_benv_top += 2U;
            bool have_env = false;
            uint32_t cur = n->b;
            for (uint32_t g = 0U; g < 64U && cur > 0U && cur < u->skel_count; ++g) {
                const seed_skel_node_t *arm = &u->skel[cur];
                if (arm->op != SEED_OP_MATCH_ARM) break;
                g_benv_pool[pi] = *env;
                if (sx < 64U && (arm->flags & 1U) == 0U && (arm->flags & 4U) == 0U) {
                    uint64_t pv = UINT64_C(0);
                    bool got_pv = false;
                    if ((arm->flags & 2U) != 0U) {
                        pv = (arm->a != 0U) ? UINT64_C(1) : UINT64_C(0);
                        got_pv = true;
                    } else if ((arm->flags & 8U) != 0U) {
                        got_pv = const_val_u64(u, arm->a, &pv);
                    } else {
                        pv = (uint64_t)arm->a;
                        got_pv = true;
                    }
                    if (got_pv) {
                        b_tighten_lo(&g_benv_pool[pi], sx, pv);
                        b_tighten_hi(&g_benv_pool[pi], sx, pv);
                    }
                }
                air_bval_t av;
                b_walk_node(ctx, &g_benv_pool[pi], arm->b, nd, &av);
                if (!have_res) {
                    acc_v = av;
                    have_res = true;
                } else {
                    air_bval_t joined;
                    b_val_join(&acc_v, &av, &joined);
                    acc_v = joined;
                }
                if (ctx->stats) {
                    if (!have_env) {
                        g_benv_pool[pi + 1U] = g_benv_pool[pi];
                        have_env = true;
                    } else {
                        b_env_join(&g_benv_pool[pi + 1U], &g_benv_pool[pi]);
                    }
                }
                cur = arm->c;
            }
            if (ctx->stats && have_env) {
                *env = g_benv_pool[pi + 1U];
            }
            g_benv_top = pi;
        }
        if (have_res) *out = acc_v;
        return;
    }
    case SEED_OP_CALL: {
        uint32_t cur = n->b;
        for (uint32_t ai = 0U; ai < 16U && cur > 0U && cur < u->skel_count; ++ai) {
            air_bval_t tmp;
            uint32_t expr = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
            b_walk_node(ctx, env, expr, nd, &tmp);
            cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
        }
        char cname[SEED_MAX_IDENT];
        seed_sym_read(u, n->a, cname, sizeof(cname));
        if (n->flags == 1U && seed_streq(cname, "host_workspace")) {
            out->has_sl_min = 1U;
            out->sl_min = (uint64_t)SEED_HOST_WS_BYTES;
            out->has_sl_exact = 1U;
            out->sl_exact = (uint64_t)SEED_HOST_WS_BYTES;
            out->has_sl_max = 1U;
            out->sl_max = (uint64_t)SEED_HOST_WS_BYTES;
            return;
        }
        int32_t callee = find_fn_by_sym(u, n->a);
        if (callee >= 0 && (uint32_t)callee < u->fn_count) {
            uint32_t cfi = (uint32_t)callee;
            uint32_t rsl = u->fns[cfi].ret_slot;
            if (rsl < u->slot_count) {
                const seed_slot_rec_t *rs = &u->slots[rsl];
                if ((rs->type_kind == (uint8_t)SEED_TY_FIN ||
                     rs->type_kind == (uint8_t)SEED_TY_SHIFT) && rs->aux > 0U) {
                    out->has_intv = 1U;
                    out->lo = UINT64_C(0);
                    out->hi = (uint64_t)rs->aux - UINT64_C(1);
                } else if (rs->type_kind == (uint8_t)SEED_TY_BOOL) {
                    out->has_intv = 1U;
                    out->lo = UINT64_C(0);
                    out->hi = UINT64_C(1);
                }
            }
            if (g_fn_ret_has_intv[cfi] != 0U) {
                if (!out->has_intv) {
                    out->has_intv = 1U;
                    out->lo = g_fn_ret_lo[cfi];
                    out->hi = g_fn_ret_hi[cfi];
                } else {
                    if (g_fn_ret_lo[cfi] > out->lo) out->lo = g_fn_ret_lo[cfi];
                    if (g_fn_ret_hi[cfi] < out->hi) out->hi = g_fn_ret_hi[cfi];
                    if (out->lo > out->hi) out->lo = out->hi;
                }
            }
        }
        return;
    }
    case SEED_OP_R4_PACK: {
        uint32_t cur = n->a;
        for (uint32_t g = 0U; g < 8U && cur > 0U && cur < u->skel_count; ++g) {
            air_bval_t tmp;
            uint32_t expr = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
            b_walk_node(ctx, env, expr, nd, &tmp);
            cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
        }
        return;
    }
    case SEED_OP_R4_LANE: {
        air_bval_t va, vb;
        b_walk_node(ctx, env, n->a, nd, &va);
        b_walk_node(ctx, env, n->b, nd, &vb);
        out->has_intv = 1U;
        out->lo = UINT64_C(0);
        out->hi = UINT64_C(0xFFFFFFFF);
        return;
    }
    case SEED_OP_PROVIDE_SCOPE: {
        air_bval_t vb;
        b_walk_node(ctx, env, n->b, nd, &vb);
        b_walk_node(ctx, env, n->c, nd, out);
        return;
    }
    case SEED_OP_ASSERT_EQ: {
        air_bval_t va, vb;
        b_walk_node(ctx, env, n->a, nd, &va);
        b_walk_node(ctx, env, n->b, nd, &vb);
        out->has_intv = 1U;
        out->lo = UINT64_C(0);
        out->hi = UINT64_C(1);
        return;
    }
    case SEED_OP_CMP_EQ:
    case SEED_OP_CMP_NE:
    case SEED_OP_CMP_LT:
    case SEED_OP_CMP_LE:
    case SEED_OP_CMP_GT:
    case SEED_OP_CMP_GE:
    case SEED_OP_LAND:
    case SEED_OP_LOR:
    case SEED_OP_PROJ_LT: {
        air_bval_t va, vb;
        b_walk_node(ctx, env, n->a, nd, &va);
        b_walk_node(ctx, env, n->b, nd, &vb);
        out->has_intv = 1U;
        out->lo = UINT64_C(0);
        out->hi = UINT64_C(1);
        return;
    }
    case SEED_OP_LNOT: {
        air_bval_t va;
        b_walk_node(ctx, env, n->a, nd, &va);
        out->has_intv = 1U;
        out->lo = UINT64_C(0);
        out->hi = UINT64_C(1);
        return;
    }
    case SEED_OP_MUL_SHR:
    case SEED_OP_PERIOD_MUL: {
        air_bval_t va, vb, vc;
        b_walk_node(ctx, env, n->a, nd, &va);
        b_walk_node(ctx, env, n->b, nd, &vb);
        b_walk_node(ctx, env, n->c, nd, &vc);
        return;
    }
    case SEED_OP_NEG:
    case SEED_OP_BNOT:
    case SEED_OP_RESCALE:
    case SEED_OP_UNCOMPUTE:
    case SEED_OP_OBSERVE:
    case SEED_OP_OBSERVE_PERIOD: {
        air_bval_t va;
        b_walk_node(ctx, env, n->a, nd, &va);
        return;
    }
    case SEED_OP_ARG: {
        air_bval_t va, vb;
        b_walk_node(ctx, env, n->a, nd, &va);
        if (n->b != 0U) b_walk_node(ctx, env, n->b, nd, &vb);
        *out = va;
        return;
    }
    case SEED_OP_FN_REF:
    case SEED_OP_BARRIER:
    case SEED_OP_ENTROPY:
    case SEED_OP_GAUGE_READ:
    case SEED_OP_PARAM:
        return;
    default: {
        air_bval_t va, vb;
        if (n->a != 0U) b_walk_node(ctx, env, n->a, nd, &va);
        if (n->b != 0U) b_walk_node(ctx, env, n->b, nd, &vb);
        return;
    }
    }
}

bool seed_air_verify_bounds(seed_unit_t *u, bool strict_bounds, seed_bounds_stats_t *out_stats) {
    seed_bounds_stats_t st;
    seed_memset_s(&st, 0U, sizeof(st));
    if (!u) {
        if (out_stats) *out_stats = st;
        return false;
    }
    seed_memset_s(g_fn_ret_has_intv, 0U, sizeof(g_fn_ret_has_intv));
    seed_memset_s(g_fn_ret_lo, 0U, sizeof(g_fn_ret_lo));
    seed_memset_s(g_fn_ret_hi, 0U, sizeof(g_fn_ret_hi));

    for (uint32_t fi = 0U; fi < u->fn_count && fi < SEED_MAX_FNS; ++fi) {
        const seed_fn_decl_t *fn = &u->fns[fi];
        air_benv_t env;
        b_env_init(&env);
        for (uint32_t pi = 0U; pi < fn->param_count && pi < 64U; ++pi) {
            b_env_apply_slot(u, &env, pi, fn->params[pi].slot_idx);
        }
        g_benv_top = 0U;
        air_bctx_t ctx;
        seed_memset_s(&ctx, 0U, sizeof(ctx));
        ctx.u = u;
        ctx.fn_idx = fi;
        ctx.strict_bounds = strict_bounds;
        ctx.stats = &st;
        air_bval_t tail_v;
        b_walk_node(&ctx, &env, fn->body_root, 0U, &tail_v);
        if (!ctx.ret_seen) {
            if (tail_v.has_intv) {
                g_fn_ret_has_intv[fi] = 1U;
                g_fn_ret_lo[fi] = tail_v.lo;
                g_fn_ret_hi[fi] = tail_v.hi;
            }
        } else if (ctx.ret_has_intv && tail_v.has_intv) {
            g_fn_ret_has_intv[fi] = 1U;
            g_fn_ret_lo[fi] = (ctx.ret_lo < tail_v.lo) ? ctx.ret_lo : tail_v.lo;
            g_fn_ret_hi[fi] = (ctx.ret_hi > tail_v.hi) ? ctx.ret_hi : tail_v.hi;
        }
    }

    if (out_stats) *out_stats = st;
    if (st.oob_errors > 0U) return false;
    if (strict_bounds && st.unproved_accesses > 0U) return false;
    return true;
}

/* ============================================================================
 * Page-Wootters Holographic Scale Stratification (`seed_air_stratify_scale`)
 * ============================================================================
 * Rewrites each `needs [Scale(L)]` recursive function `f(d: Fin<L>, ...)` into
 * an acyclic stratified DAG `f__s0 -> f__s1 -> ... -> f__s{L-1}` plus a total
 * `Fin<L>` fiber dispatcher `f`. Preserves original parameter indices so zero
 * De Bruijn variable renumbering is required. All backends (Interp, C17, ARM64,
 * WASM 1.0, WGSL, Lean 4, Z3 QF_BV) consume the stratified DAG verbatim.
 * ============================================================================ */

static bool strat_eval_const_at_k(const seed_unit_t *u, uint32_t node, uint32_t sp,
                                  uint32_t k, uint64_t *out_val, uint32_t depth) {
    if (!u || !out_val || node == 0U || node >= u->skel_count || depth > 32U) return false;
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_NOP) {
        return strat_eval_const_at_k(u, n->a, sp, k, out_val, depth + 1U);
    }
    if (n->op == SEED_OP_CONST) {
        *out_val = (uint64_t)n->a | ((uint64_t)n->b << 32U);
        return true;
    }
    if (n->op == SEED_OP_BVAR && n->a == sp) {
        *out_val = (uint64_t)k;
        return true;
    }
    uint64_t va = 0U, vb = 0U;
    if (n->op == SEED_OP_SUB || n->op == SEED_OP_SUB_WRAP || n->op == SEED_OP_SUB_SAT) {
        if (strat_eval_const_at_k(u, n->a, sp, k, &va, depth + 1U) &&
            strat_eval_const_at_k(u, n->b, sp, k, &vb, depth + 1U)) {
            if (n->op == SEED_OP_SUB_SAT && va < vb) *out_val = UINT64_C(0);
            else *out_val = va - vb;
            return true;
        }
    }
    if (n->op == SEED_OP_ADD || n->op == SEED_OP_ADD_WRAP) {
        if (strat_eval_const_at_k(u, n->a, sp, k, &va, depth + 1U) &&
            strat_eval_const_at_k(u, n->b, sp, k, &vb, depth + 1U)) {
            *out_val = va + vb;
            return true;
        }
    }
    return false;
}

static int strat_eval_cond_at_k(const seed_unit_t *u, uint32_t cond, uint32_t sp, uint32_t k) {
    /* Returns: 1 = always true, 0 = always false, -1 = dynamic */
    if (!u || cond == 0U || cond >= u->skel_count) return -1;
    const seed_skel_node_t *cn = &u->skel[cond];
    while (cn->op == SEED_OP_NOP && cn->a > 0U && cn->a < u->skel_count) {
        cond = cn->a;
        cn = &u->skel[cond];
    }
    if (cn->op == SEED_OP_BOOL) return cn->a ? 1 : 0;
    uint64_t va = 0U, vb = 0U;
    if (!strat_eval_const_at_k(u, cn->a, sp, k, &va, 0U) ||
        !strat_eval_const_at_k(u, cn->b, sp, k, &vb, 0U)) {
        return -1;
    }
    bool is_uns = (cn->flags & SEED_CMP_UNSIGNED) != 0U;
    switch (cn->op) {
    case SEED_OP_CMP_EQ: return (va == vb) ? 1 : 0;
    case SEED_OP_CMP_NE: return (va != vb) ? 1 : 0;
    case SEED_OP_CMP_LT: return is_uns ? ((va < vb) ? 1 : 0) : (((int64_t)va < (int64_t)vb) ? 1 : 0);
    case SEED_OP_CMP_LE: return is_uns ? ((va <= vb) ? 1 : 0) : (((int64_t)va <= (int64_t)vb) ? 1 : 0);
    case SEED_OP_CMP_GT: return is_uns ? ((va > vb) ? 1 : 0) : (((int64_t)va > (int64_t)vb) ? 1 : 0);
    case SEED_OP_CMP_GE: return is_uns ? ((va >= vb) ? 1 : 0) : (((int64_t)va >= (int64_t)vb) ? 1 : 0);
    default: return -1;
    }
}

#define STRAT_MAX_PEERS 32U
typedef struct {
    uint32_t orig_sym;
    uint32_t sp;
    uint32_t max_L;
    uint32_t orig_fi;
    uint32_t stratum_syms[SEED_MAX_HOLO_DEPTH];
    uint32_t stratum_roots[SEED_MAX_HOLO_DEPTH];
    seed_fn_decl_t orig_fn;
} strat_peer_t;
static strat_peer_t g_strat_peers[STRAT_MAX_PEERS];
static uint32_t g_strat_peer_cnt = 0U;

static int32_t strat_find_peer_by_sym(const seed_unit_t *u, uint32_t sym, uint32_t same_L) {
    char cname[SEED_MAX_IDENT];
    seed_sym_read(u, sym, cname, sizeof(cname));
    for (uint32_t pi = 0U; pi < g_strat_peer_cnt; ++pi) {
        if (g_strat_peers[pi].max_L != same_L) continue;
        char pname[SEED_MAX_IDENT];
        seed_sym_read(u, g_strat_peers[pi].orig_sym, pname, sizeof(pname));
        if (seed_streq(cname, pname)) return (int32_t)pi;
    }
    return -1;
}

static uint32_t strat_clone_node(seed_unit_t *u, uint32_t node, uint32_t orig_sym,
                                 const uint32_t stratum_syms[SEED_MAX_HOLO_DEPTH],
                                 uint32_t sp, uint32_t k, uint32_t max_L, uint32_t depth,
                                 bool *ok_out) {
    if (!u || node == 0U || node >= u->skel_count || !(*ok_out)) return 0U;
    if (depth > 180U) {
        seed_add_diag_once(u, 602U, 0U, "scale", "stratify depth > 180", "lower Scale(L)");
        *ok_out = false;
        return 0U;
    }
    if (u->skel_count + 4U >= SEED_MAX_SKEL) {
        seed_add_diag_once(u, 603U, 0U, "cap", "skel cap exceeded during Scale stratify",
                           "lower Scale(L) or simplify body");
        *ok_out = false;
        return 0U;
    }
    seed_skel_node_t snap = u->skel[node];

    if (snap.op == SEED_OP_BVAR && snap.a == sp) {
        return seed_add_skel(u, SEED_OP_CONST, 0U, 0U, k, 0U, snap.c);
    }
    if (snap.op == SEED_OP_CONST || snap.op == SEED_OP_BOOL || snap.op == SEED_OP_BVAR ||
        snap.op == SEED_OP_FN_REF || snap.op == SEED_OP_BARRIER || snap.op == SEED_OP_ENTROPY ||
        snap.op == SEED_OP_GAUGE_READ) {
        return seed_add_skel(u, snap.op, snap.flags, snap.slot_idx, snap.a, snap.b, snap.c);
    }
    if (snap.op == SEED_OP_IF) {
        uint32_t ln_hi = snap.c & UINT32_C(0xFFFF0000);
        uint32_t el = snap.c & UINT32_C(0xFFFF);
        int cv = strat_eval_cond_at_k(u, snap.a, sp, k);
        if (cv == 1) {
            return strat_clone_node(u, snap.b, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                    ok_out);
        }
        if (cv == 0) {
            if (el == 0U) return seed_add_skel(u, SEED_OP_CONST, 0U, 0U, 0U, 0U, 0U);
            return strat_clone_node(u, el, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                    ok_out);
        }
        uint32_t na = strat_clone_node(u, snap.a, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                       ok_out);
        uint32_t nb = strat_clone_node(u, snap.b, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                       ok_out);
        uint32_t ne = (el != 0U) ? strat_clone_node(u, el, orig_sym, stratum_syms, sp, k, max_L,
                                                    depth + 1U, ok_out)
                                 : 0U;
        return seed_add_skel(u, SEED_OP_IF, snap.flags, snap.slot_idx, na, nb, ln_hi | (ne & 0xFFFFU));
    }
    if (snap.op == SEED_OP_MATCH) {
        if (air_node_is_bvar(u, snap.a, sp)) {
            uint32_t cur = snap.b;
            uint32_t guard = 0U;
            while (cur > 0U && cur < u->skel_count && guard < 256U) {
                seed_skel_node_t arm = u->skel[cur];
                if (arm.op != SEED_OP_MATCH_ARM) break;
                bool matched = false;
                if (arm.flags & 1U) {
                    matched = true;
                } else if ((arm.flags & 8U) != 0U) {
                    uint64_t av = 0U;
                    if (const_val_u64(u, arm.a, &av) && av == (uint64_t)k) matched = true;
                } else if ((arm.flags & 6U) == 0U && arm.a == k) {
                    matched = true;
                }
                if (matched) {
                    return strat_clone_node(u, arm.b, orig_sym, stratum_syms, sp, k, max_L,
                                            depth + 1U, ok_out);
                }
                cur = arm.c;
                guard++;
            }
            return seed_add_skel(u, SEED_OP_CONST, 0U, 0U, 0U, 0U, snap.c);
        }
        uint32_t ns = strat_clone_node(u, snap.a, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                       ok_out);
        uint32_t head = 0U, tail = 0U;
        uint32_t cur = snap.b;
        uint32_t guard = 0U;
        while (cur > 0U && cur < u->skel_count && guard < 256U) {
            seed_skel_node_t arm = u->skel[cur];
            if (arm.op != SEED_OP_MATCH_ARM) break;
            uint32_t na = ((arm.flags & 8U) != 0U)
                              ? strat_clone_node(u, arm.a, orig_sym, stratum_syms, sp, k, max_L,
                                                 depth + 1U, ok_out)
                              : arm.a;
            uint32_t nb = strat_clone_node(u, arm.b, orig_sym, stratum_syms, sp, k, max_L,
                                           depth + 1U, ok_out);
            uint32_t narm = seed_add_skel(u, SEED_OP_MATCH_ARM, arm.flags, arm.slot_idx, na, nb, 0U);
            if (head == 0U) head = narm;
            if (tail > 0U && tail < u->skel_count) u->skel[tail].c = narm;
            tail = narm;
            cur = arm.c;
            guard++;
        }
        return seed_add_skel(u, SEED_OP_MATCH, snap.flags, snap.slot_idx, ns, head, snap.c);
    }
    if (snap.op == SEED_OP_CALL) {
        char cname[SEED_MAX_IDENT], oname[SEED_MAX_IDENT];
        seed_sym_read(u, snap.a, cname, sizeof(cname));
        seed_sym_read(u, orig_sym, oname, sizeof(oname));
        bool is_self = seed_streq(cname, oname);
        int32_t peer_idx = is_self ? -1 : strat_find_peer_by_sym(u, snap.a, max_L);
        bool is_scale_call = is_self || (peer_idx >= 0);
        uint32_t callee_sp = is_self ? sp : ((peer_idx >= 0) ? g_strat_peers[peer_idx].sp : sp);
        uint32_t target_sym = snap.a;
        uint32_t target_k = (k > 0U) ? (k - 1U) : 0U;
        if (is_scale_call) {
            if (k == 0U) {
                return seed_add_skel(u, SEED_OP_CONST, 0U, 0U, 0U, 0U, 0U);
            }
            /* Check if callee's scale argument evaluates to an explicit constant < k */
            uint32_t acur = snap.b;
            uint32_t aidx = 0U;
            while (acur > 0U && acur < u->skel_count && aidx < 16U) {
                uint32_t aexpr = (u->skel[acur].op == SEED_OP_ARG) ? u->skel[acur].a : acur;
                if (aidx == callee_sp) {
                    uint64_t cv = 0U;
                    if (strat_eval_const_at_k(u, aexpr, sp, k, &cv, 0U) && cv < (uint64_t)k &&
                        cv < (uint64_t)max_L) {
                        target_k = (uint32_t)cv;
                    }
                    break;
                }
                acur = (u->skel[acur].op == SEED_OP_ARG) ? u->skel[acur].b : 0U;
                aidx++;
            }
            target_sym = is_self ? stratum_syms[target_k]
                                 : g_strat_peers[peer_idx].stratum_syms[target_k];
        }
        uint32_t head = 0U, tail = 0U;
        uint32_t cur = snap.b;
        uint32_t aidx = 0U;
        while (cur > 0U && cur < u->skel_count && aidx < 16U) {
            bool is_arg = (u->skel[cur].op == SEED_OP_ARG);
            uint32_t aexpr = is_arg ? u->skel[cur].a : cur;
            uint32_t ac_meta = is_arg ? u->skel[cur].c : aidx;
            uint32_t nxt = is_arg ? u->skel[cur].b : 0U;
            uint32_t nexpr = 0U;
            if (is_scale_call && aidx == callee_sp) {
                nexpr = seed_add_skel(u, SEED_OP_CONST, 0U, 0U, target_k, 0U, 0U);
            } else {
                nexpr = strat_clone_node(u, aexpr, orig_sym, stratum_syms, sp, k, max_L,
                                         depth + 1U, ok_out);
            }
            uint32_t nan = seed_add_skel(u, SEED_OP_ARG, 0U, 0U, nexpr, 0U, ac_meta);
            if (head == 0U) head = nan;
            if (tail > 0U && tail < u->skel_count) u->skel[tail].b = nan;
            tail = nan;
            cur = nxt;
            aidx++;
        }
        return seed_add_skel(u, SEED_OP_CALL, snap.flags, snap.slot_idx, target_sym, head, snap.c);
    }
    if (snap.op == SEED_OP_STRUCT_LIT) {
        uint32_t head = 0U, tail = 0U;
        uint32_t cur = snap.b;
        uint32_t g = 0U;
        while (cur > 0U && cur < u->skel_count && g < SEED_MAX_FIELDS) {
            if (u->skel[cur].op != SEED_OP_ARG) break;
            uint32_t aexpr = u->skel[cur].a;
            uint32_t fsym = u->skel[cur].c;
            uint32_t nxt = u->skel[cur].b;
            uint32_t nexpr = strat_clone_node(u, aexpr, orig_sym, stratum_syms, sp, k, max_L,
                                              depth + 1U, ok_out);
            uint32_t nan = seed_add_skel(u, SEED_OP_ARG, 0U, 0U, nexpr, 0U, fsym);
            if (head == 0U) head = nan;
            if (tail > 0U && tail < u->skel_count) u->skel[tail].b = nan;
            tail = nan;
            cur = nxt;
            g++;
        }
        return seed_add_skel(u, SEED_OP_STRUCT_LIT, snap.flags, snap.slot_idx, snap.a, head, snap.c);
    }
    if (snap.op == SEED_OP_ARRAY_LIT) {
        uint32_t na = (snap.a != 0U) ? strat_clone_node(u, snap.a, orig_sym, stratum_syms, sp, k,
                                                        max_L, depth + 1U, ok_out)
                                     : 0U;
        return seed_add_skel(u, SEED_OP_ARRAY_LIT, snap.flags, snap.slot_idx, na, snap.b, snap.c);
    }
    if (snap.op == SEED_OP_LET) {
        uint32_t nb = strat_clone_node(u, snap.b, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                       ok_out);
        return seed_add_skel(u, SEED_OP_LET, snap.flags, snap.slot_idx, snap.a, nb, snap.c);
    }
    if (snap.op == SEED_OP_STEP) {
        uint16_t nslot = snap.slot_idx;
        if ((snap.flags & 1U) != 0U && snap.slot_idx > 0U) {
            nslot = (uint16_t)strat_clone_node(u, (uint32_t)snap.slot_idx, orig_sym, stratum_syms,
                                               sp, k, max_L, depth + 1U, ok_out);
        }
        uint32_t nb = 0U;
        if ((snap.flags & 2U) != 0U && snap.b > 0U && snap.b < u->skel_count &&
            u->skel[snap.b].op == SEED_OP_ARG) {
            uint32_t wa = strat_clone_node(u, u->skel[snap.b].a, orig_sym, stratum_syms, sp, k,
                                           max_L, depth + 1U, ok_out);
            uint32_t wb = strat_clone_node(u, u->skel[snap.b].b, orig_sym, stratum_syms, sp, k,
                                           max_L, depth + 1U, ok_out);
            nb = seed_add_skel(u, SEED_OP_ARG, 0U, 0U, wa, wb, u->skel[snap.b].c);
        } else {
            nb = strat_clone_node(u, snap.b, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                  ok_out);
        }
        return seed_add_skel(u, SEED_OP_STEP, snap.flags, nslot, snap.a, nb, snap.c);
    }
    if (snap.op == SEED_OP_FIELD_GET) {
        uint32_t na = strat_clone_node(u, snap.a, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                       ok_out);
        return seed_add_skel(u, SEED_OP_FIELD_GET, snap.flags, snap.slot_idx, na, snap.b, snap.c);
    }
    if (snap.op == SEED_OP_FIELD_SET) {
        uint32_t na = strat_clone_node(u, snap.a, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                       ok_out);
        uint32_t nc = strat_clone_node(u, snap.c, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                       ok_out);
        return seed_add_skel(u, SEED_OP_FIELD_SET, snap.flags, snap.slot_idx, na, snap.b, nc);
    }
    if (snap.op == SEED_OP_PROVIDE_SCOPE) {
        uint32_t nb = strat_clone_node(u, snap.b, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                       ok_out);
        uint32_t nc = strat_clone_node(u, snap.c, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                       ok_out);
        return seed_add_skel(u, SEED_OP_PROVIDE_SCOPE, snap.flags, snap.slot_idx, snap.a, nb, nc);
    }
    if (snap.op == SEED_OP_MUL_SHR || snap.op == SEED_OP_SELECT || snap.op == SEED_OP_SLICE_SUB ||
        snap.op == SEED_OP_INDEX_SET || snap.op == SEED_OP_SLICE_STORE_U32 ||
        snap.op == SEED_OP_SLICE_STORE_U64 || snap.op == SEED_OP_R4_STORE ||
        snap.op == SEED_OP_PERIOD_MUL) {
        uint32_t na = strat_clone_node(u, snap.a, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                       ok_out);
        uint32_t nb = strat_clone_node(u, snap.b, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                       ok_out);
        uint32_t nc = strat_clone_node(u, snap.c, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                       ok_out);
        return seed_add_skel(u, snap.op, snap.flags, snap.slot_idx, na, nb, nc);
    }
    if (snap.op == SEED_OP_SLICE_COPY) {
        uint32_t na = strat_clone_node(u, snap.a, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                       ok_out);
        uint32_t nb = strat_clone_node(u, snap.b, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                       ok_out);
        return seed_add_skel(u, SEED_OP_SLICE_COPY, snap.flags, snap.slot_idx, na, nb, snap.c);
    }
    if (snap.op == SEED_OP_NEG || snap.op == SEED_OP_BNOT || snap.op == SEED_OP_LNOT ||
        snap.op == SEED_OP_CLZ || snap.op == SEED_OP_CTZ || snap.op == SEED_OP_POPCNT ||
        snap.op == SEED_OP_RESCALE || snap.op == SEED_OP_SLICE_LEN || snap.op == SEED_OP_NOP ||
        snap.op == SEED_OP_RET || snap.op == SEED_OP_UNCOMPUTE || snap.op == SEED_OP_OBSERVE ||
        snap.op == SEED_OP_OBSERVE_PERIOD) {
        uint32_t na = strat_clone_node(u, snap.a, orig_sym, stratum_syms, sp, k, max_L, depth + 1U,
                                       ok_out);
        return seed_add_skel(u, snap.op, snap.flags, snap.slot_idx, na, snap.b, snap.c);
    }
    uint32_t na = (snap.a != 0U) ? strat_clone_node(u, snap.a, orig_sym, stratum_syms, sp, k,
                                                    max_L, depth + 1U, ok_out)
                                 : 0U;
    uint32_t nb = (snap.b != 0U) ? strat_clone_node(u, snap.b, orig_sym, stratum_syms, sp, k,
                                                    max_L, depth + 1U, ok_out)
                                 : 0U;
    return seed_add_skel(u, snap.op, snap.flags, snap.slot_idx, na, nb, snap.c);
}

bool seed_air_stratify_scale(seed_unit_t *u) {
    if (!u) return false;
    if (u->is_stratified != 0U) return true;
    g_strat_peer_cnt = 0U;
    uint32_t total_new = 0U;
    uint32_t max_depth_all = 0U;
    uint32_t first_scale_fi = UINT32_C(0xFFFFFFFF);
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        const seed_fn_decl_t *fn = &u->fns[fi];
        if ((fn->effect_mask & SEED_EFF_SCALE) != 0U &&
            fn->scale_stratified == 0U &&
            fn->scale_depth_max >= 1U &&
            fn->scale_depth_max <= SEED_MAX_HOLO_DEPTH &&
            fn->scale_param_idx < fn->param_count) {
            if (g_strat_peer_cnt >= STRAT_MAX_PEERS) {
                seed_add_diag_once(u, 603U, fn->line, "cap",
                                   "Scale peer cap exceeded", "reduce Scale(L) functions");
                return false;
            }
            if (first_scale_fi == UINT32_C(0xFFFFFFFF)) first_scale_fi = fi;
            strat_peer_t *p = &g_strat_peers[g_strat_peer_cnt++];
            p->orig_sym = fn->name_sym;
            p->sp = (uint32_t)fn->scale_param_idx;
            p->max_L = (uint32_t)fn->scale_depth_max;
            p->orig_fi = fi;
            p->orig_fn = *fn;
            if (p->max_L > max_depth_all) max_depth_all = p->max_L;
            total_new += p->max_L;
            char fname[SEED_MAX_IDENT];
            seed_sym_read(u, fn->name_sym, fname, sizeof(fname));
            for (uint32_t k = 0U; k < p->max_L; ++k) {
                char sname[SEED_MAX_IDENT];
                seed_buf_t sb;
                seed_buf_init(&sb, sname, sizeof(sname));
                seed_buf_puts(&sb, fname);
                seed_buf_puts(&sb, "__s");
                seed_buf_put_u64(&sb, (uint64_t)k);
                p->stratum_syms[k] = seed_sym_intern(u, sname);
            }
        }
    }
    if (g_strat_peer_cnt == 0U) {
        u->is_stratified = 1U;
        return true;
    }
    if (u->fn_count + total_new > SEED_MAX_FNS) {
        seed_add_diag_once(u, 603U, 0U, "cap",
                           "fn cap exceeded during Scale stratify", "lower Scale(L)");
        return false;
    }

    /* Clone all strata with peer-aware mutual call rewriting (stratum k only calls < k) */
    bool ok = true;
    for (uint32_t pi = 0U; pi < g_strat_peer_cnt; ++pi) {
        strat_peer_t *p = &g_strat_peers[pi];
        for (uint32_t k = 0U; k < p->max_L; ++k) {
            p->stratum_roots[k] = strat_clone_node(u, p->orig_fn.body_root, p->orig_sym,
                                                   p->stratum_syms, p->sp, k, p->max_L, 0U, &ok);
            if (!ok) return false;
        }
    }

    /* Build total Fin<L> fiber dispatcher for each Scale function */
    uint32_t disp_roots[STRAT_MAX_PEERS];
    for (uint32_t pi = 0U; pi < g_strat_peer_cnt; ++pi) {
        const strat_peer_t *p = &g_strat_peers[pi];
        uint32_t L = p->max_L;
        uint32_t sp = p->sp;
        uint32_t d_scrut = seed_add_skel(u, SEED_OP_BVAR, 0U,
                                         (uint16_t)p->orig_fn.params[sp].slot_idx, sp, 0U,
                                         p->orig_fn.line);
        uint32_t arm_head = 0U, arm_tail = 0U;
        for (uint32_t k = 0U; k < L; ++k) {
            uint32_t ahead = 0U, atail = 0U;
            for (uint32_t qi = 0U; qi < p->orig_fn.param_count; ++qi) {
                uint32_t aexpr = (qi == sp)
                                     ? seed_add_skel(u, SEED_OP_CONST, 0U, 0U, k, 0U,
                                                     p->orig_fn.line)
                                     : seed_add_skel(u, SEED_OP_BVAR, 0U,
                                                     (uint16_t)p->orig_fn.params[qi].slot_idx,
                                                     qi, 0U, p->orig_fn.line);
                uint32_t nan = seed_add_skel(u, SEED_OP_ARG, 0U, 0U, aexpr, 0U, qi);
                if (ahead == 0U) ahead = nan;
                if (atail > 0U && atail < u->skel_count) u->skel[atail].b = nan;
                atail = nan;
            }
            uint32_t call_n = seed_add_skel(u, SEED_OP_CALL, 0U, (uint16_t)p->orig_fn.ret_slot,
                                            p->stratum_syms[k], ahead, p->orig_fn.param_count);
            uint8_t aflags = (k + 1U == L) ? 1U : 0U;
            uint32_t arm = seed_add_skel(u, SEED_OP_MATCH_ARM, aflags, 0U,
                                         (aflags != 0U) ? 0U : k, call_n, 0U);
            if (arm_head == 0U) arm_head = arm;
            if (arm_tail > 0U && arm_tail < u->skel_count) u->skel[arm_tail].c = arm;
            arm_tail = arm;
        }
        disp_roots[pi] = seed_add_skel(u, SEED_OP_MATCH, 0U, (uint16_t)p->orig_fn.ret_slot,
                                       d_scrut, arm_head, p->orig_fn.line);
    }

    /* Update original functions in-place to their dispatchers */
    for (uint32_t pi = 0U; pi < g_strat_peer_cnt; ++pi) {
        uint32_t fi = g_strat_peers[pi].orig_fi;
        u->fns[fi].body_root = disp_roots[pi];
        u->fns[fi].scale_stratified = 1U;
    }

    /* Shift functions from first_scale_fi onwards right by total_new and insert interleaved strata */
    for (uint32_t mv = u->fn_count; mv > first_scale_fi; --mv) {
        u->fns[mv - 1U + total_new] = u->fns[mv - 1U];
    }
    uint32_t wr = first_scale_fi;
    for (uint32_t k = 0U; k < max_depth_all; ++k) {
        for (uint32_t pi = 0U; pi < g_strat_peer_cnt; ++pi) {
            const strat_peer_t *p = &g_strat_peers[pi];
            if (k >= p->max_L) continue;
            seed_fn_decl_t sf = p->orig_fn;
            sf.name_sym = p->stratum_syms[k];
            sf.is_pub = 0U;
            sf.effect_mask = (uint16_t)(p->orig_fn.effect_mask & ~SEED_EFF_SCALE);
            sf.scale_depth_max = 0U;
            sf.scale_param_idx = (uint8_t)p->sp;
            sf.scale_branch_factor = 0U;
            sf.scale_stratified = 1U;
            sf.body_root = p->stratum_roots[k];
            sf.phase_class = p->orig_fn.phase_class;
            u->fns[wr++] = sf;
        }
    }
    u->fn_count += total_new;
    u->is_stratified = 1U;
    seed_sdag_compute_hashes(u);
    return true;
}
