/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include "seed_common.h"

/* ============================================================================
 * SEED_PROJECT — Equivalence-Class SSOT & Multi-Profile Cost Projection (v4.0)
 * ============================================================================
 * Implements:
 *   seed project <in.seed> --profile <gpr|wasm|gpu|all> [-o <out.seed>] [--verify-smt]
 *
 * Builds a zero-heap E-Graph saturating pure side-effect-free expressions with
 * algebraic, strength-reduction, and factoring equivalences:
 *   - x * 3  <-> (x << 1) + x
 *   - x * 5  <-> (x << 2) + x
 *   - x * 2^k <-> x << k
 *   - x ^ x  <-> 0
 *   - select(c, a, a) <-> a
 *   - rotl(rotr(x, k), k) <-> x  (and rotr(rotl(x, k), k) <-> x)
 *   - (a * c) + (b * c) <-> (a + b) * c  (bidirectional factoring/distribution)
 *   - plus identities: x*0, x*1, x+0, x-0, x-x, x^0, (y^x)^x, ~~x, x&x, x|x,
 *     x<<0, x>>0, lift3_inv(lift3_fwd), fwht(fwht), convolve<->mul, proj(unif).
 *
 * Extracts distinct optimal AST projections for three hardware cost models:
 *   - gpr:  shifts & adds cheap, multiply expensive
 *   - wasm: compact bytecode (single mul cheaper than shift+add chain)
 *   - gpu:  minimizes critical-path nonlinear/shift-chain depth, then work
 *
 * Strictly pure C17, zero heap, zero float, zero network, NSW-clean unsigned math.
 * ============================================================================ */

#define PR_MAX_NODES   4096U
#define PR_MAX_CLASSES 2048U
#define PR_MAX_LOCALS  64U
#define PR_MAX_FUEL    10U
#define PR_INF_COST    UINT64_C(0x00FFFFFFFFFFFFFF)
#define PR_INF_LIMIT   UINT64_C(0x000FFFFFFFFFFFFF)
#define PR_OP_OPAQUE   UINT8_C(0xFE)

typedef enum {
    PR_PROF_GPR  = 0,
    PR_PROF_WASM = 1,
    PR_PROF_GPU  = 2,
    PR_PROF_ALL  = 3
} pr_profile_t;

typedef struct {
    uint8_t op;
    uint8_t flags;
    uint16_t slot_idx;
    uint32_t a;       /* child e-class or raw payload for leaves/opaque */
    uint32_t b;       /* child e-class or raw payload for leaves/fwht */
    uint32_t c;       /* child e-class for SELECT or aux/line */
    uint32_t ver;     /* SSA version for SEED_OP_BVAR */
    uint32_t eclass;  /* canonical owning e-class */
    uint32_t next;    /* linked list inside e-class */
} pr_node_t;

static pr_node_t g_pr_nodes[PR_MAX_NODES];
static uint32_t g_pr_node_cnt;
static uint32_t g_pr_parent[PR_MAX_CLASSES];
static uint32_t g_pr_class_head[PR_MAX_CLASSES];
static uint32_t g_pr_class_cnt;
static uint32_t g_pr_best_node[PR_MAX_CLASSES];
static uint64_t g_pr_best_cost[PR_MAX_CLASSES];
static uint32_t g_pr_best_depth[PR_MAX_CLASSES];
static uint64_t g_pr_best_work[PR_MAX_CLASSES];

static uint32_t g_pr_local_ec[PR_MAX_LOCALS];
static uint8_t g_pr_local_has[PR_MAX_LOCALS];
static uint32_t g_pr_local_ver[PR_MAX_LOCALS];
static uint64_t g_pr_local_deps[PR_MAX_LOCALS];

static seed_unit_t g_pr_orig;
static seed_unit_t g_pr_gpr;
static seed_unit_t g_pr_wasm;
static seed_unit_t g_pr_gpu;
static seed_unit_t g_pr_tmp;
static char g_pr_src[SEED_MAX_SRC];
static char g_pr_out[SEED_MAX_SRC];
static char g_pr_diag[SEED_MAX_SRC];

static void pr_reset(void) {
    g_pr_node_cnt = 0U;
    g_pr_class_cnt = 0U;
    for (uint32_t i = 0U; i < PR_MAX_CLASSES; ++i) {
        g_pr_parent[i] = i;
        g_pr_class_head[i] = UINT32_C(0xFFFFFFFF);
        g_pr_best_node[i] = UINT32_C(0xFFFFFFFF);
        g_pr_best_cost[i] = PR_INF_COST;
        g_pr_best_depth[i] = 0U;
        g_pr_best_work[i] = PR_INF_COST;
    }
    for (uint32_t i = 0U; i < PR_MAX_LOCALS; ++i) {
        g_pr_local_ec[i] = 0U;
        g_pr_local_has[i] = 0U;
        g_pr_local_ver[i] = 0U;
        g_pr_local_deps[i] = UINT64_C(0);
    }
}

static uint32_t pr_find(uint32_t id) {
    if (id >= g_pr_class_cnt || id >= PR_MAX_CLASSES) {
        return id;
    }
    uint32_t cur = id;
    uint32_t guard = 0U;
    while (cur < PR_MAX_CLASSES && g_pr_parent[cur] != cur && guard < PR_MAX_CLASSES) {
        uint32_t p = g_pr_parent[cur];
        if (p >= PR_MAX_CLASSES) {
            break;
        }
        g_pr_parent[cur] = g_pr_parent[p];
        cur = p;
        guard++;
    }
    return cur;
}

static bool pr_is_leaf_raw(uint8_t op) {
    return op == (uint8_t)SEED_OP_CONST || op == (uint8_t)SEED_OP_BOOL ||
           op == (uint8_t)SEED_OP_BVAR || op == (uint8_t)SEED_OP_FN_REF ||
           op == PR_OP_OPAQUE;
}

static bool pr_is_pure_bin(uint8_t op) {
    return op == (uint8_t)SEED_OP_ADD || op == (uint8_t)SEED_OP_ADD_WRAP ||
           op == (uint8_t)SEED_OP_SUB || op == (uint8_t)SEED_OP_SUB_WRAP ||
           op == (uint8_t)SEED_OP_MUL || op == (uint8_t)SEED_OP_MUL_WRAP ||
           op == (uint8_t)SEED_OP_BAND || op == (uint8_t)SEED_OP_BOR ||
           op == (uint8_t)SEED_OP_BXOR || op == (uint8_t)SEED_OP_SHL ||
           op == (uint8_t)SEED_OP_SHR || op == (uint8_t)SEED_OP_ASHR ||
           op == (uint8_t)SEED_OP_ROTL || op == (uint8_t)SEED_OP_ROTR ||
           op == (uint8_t)SEED_OP_CONVOLVE || op == (uint8_t)SEED_OP_LIFT3_FWD ||
           op == (uint8_t)SEED_OP_LIFT3_INV || op == (uint8_t)SEED_OP_SUPERPOS_PROJ;
}

static bool pr_is_pure_un(uint8_t op) {
    return op == (uint8_t)SEED_OP_BNOT || op == (uint8_t)SEED_OP_NEG ||
           op == (uint8_t)SEED_OP_FWHT_STEP || op == (uint8_t)SEED_OP_RESCALE ||
           op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM;
}

static bool pr_is_mul_op(uint8_t op) {
    return op == (uint8_t)SEED_OP_MUL || op == (uint8_t)SEED_OP_MUL_WRAP;
}

static bool pr_is_add_op(uint8_t op) {
    return op == (uint8_t)SEED_OP_ADD || op == (uint8_t)SEED_OP_ADD_WRAP;
}

static uint8_t pr_matching_add(uint8_t mul_op) {
    return (mul_op == (uint8_t)SEED_OP_MUL) ? (uint8_t)SEED_OP_ADD : (uint8_t)SEED_OP_ADD_WRAP;
}

static uint8_t pr_matching_mul(uint8_t add_op) {
    return (add_op == (uint8_t)SEED_OP_ADD) ? (uint8_t)SEED_OP_MUL : (uint8_t)SEED_OP_MUL_WRAP;
}

static uint32_t pr_add_node(uint8_t op, uint8_t flags, uint16_t slot_idx,
                            uint32_t a, uint32_t b, uint32_t c) {
    if (!pr_is_leaf_raw(op)) {
        a = pr_find(a);
        if (pr_is_pure_bin(op) || op == (uint8_t)SEED_OP_SELECT) {
            b = pr_find(b);
        }
        if (op == (uint8_t)SEED_OP_SELECT) {
            c = pr_find(c);
        }
        if (op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM) {
            /* a is raw count, b is child e-class */
            b = pr_find(b);
        }
    }
    uint32_t ver = (op == (uint8_t)SEED_OP_BVAR && a < PR_MAX_LOCALS) ? g_pr_local_ver[a] : 0U;
    for (uint32_t i = 0U; i < g_pr_node_cnt && i < PR_MAX_NODES; ++i) {
        const pr_node_t *en = &g_pr_nodes[i];
        if (en->op == op && en->a == a && en->b == b && en->c == c && en->ver == ver &&
            (op != (uint8_t)SEED_OP_RESCALE || en->slot_idx == slot_idx)) {
            return pr_find(en->eclass);
        }
    }
    if (g_pr_node_cnt >= PR_MAX_NODES || g_pr_class_cnt >= PR_MAX_CLASSES) {
        return UINT32_C(0xFFFFFFFF);
    }
    uint32_t nid = g_pr_node_cnt++;
    uint32_t cid = g_pr_class_cnt++;
    pr_node_t *en = &g_pr_nodes[nid];
    en->op = op;
    en->flags = flags;
    en->slot_idx = slot_idx;
    en->a = a;
    en->b = b;
    en->c = c;
    en->ver = ver;
    en->eclass = cid;
    en->next = UINT32_C(0xFFFFFFFF);
    g_pr_parent[cid] = cid;
    g_pr_class_head[cid] = nid;
    return cid;
}

static uint32_t pr_add_const(uint64_t val) {
    return pr_add_node((uint8_t)SEED_OP_CONST, 0U, 0U,
                       (uint32_t)(val & UINT64_C(0xFFFFFFFF)),
                       (uint32_t)(val >> 32U), 0U);
}

static bool pr_union(uint32_t c1, uint32_t c2) {
    if (c1 == UINT32_C(0xFFFFFFFF) || c2 == UINT32_C(0xFFFFFFFF)) {
        return false;
    }
    uint32_t r1 = pr_find(c1);
    uint32_t r2 = pr_find(c2);
    if (r1 == r2 || r1 >= g_pr_class_cnt || r2 >= g_pr_class_cnt ||
        r1 >= PR_MAX_CLASSES || r2 >= PR_MAX_CLASSES) {
        return false;
    }
    if (r1 > r2) {
        uint32_t tmp = r1;
        r1 = r2;
        r2 = tmp;
    }
    g_pr_parent[r2] = r1;
    uint32_t head2 = g_pr_class_head[r2];
    if (head2 != UINT32_C(0xFFFFFFFF) && head2 < g_pr_node_cnt && head2 < PR_MAX_NODES) {
        uint32_t tail = head2;
        uint32_t guard = 0U;
        while (tail < PR_MAX_NODES && g_pr_nodes[tail].next != UINT32_C(0xFFFFFFFF) &&
               guard < PR_MAX_NODES) {
            tail = g_pr_nodes[tail].next;
            guard++;
        }
        if (tail < PR_MAX_NODES) {
            g_pr_nodes[tail].next = g_pr_class_head[r1];
            g_pr_class_head[r1] = head2;
            g_pr_class_head[r2] = UINT32_C(0xFFFFFFFF);
        }
    }
    return true;
}

static bool pr_class_const(uint32_t cid, uint64_t *out_val) {
    uint32_t root = pr_find(cid);
    if (root >= g_pr_class_cnt || root >= PR_MAX_CLASSES || !out_val) {
        return false;
    }
    uint32_t cur = g_pr_class_head[root];
    uint32_t guard = 0U;
    while (cur != UINT32_C(0xFFFFFFFF) && cur < g_pr_node_cnt && cur < PR_MAX_NODES &&
           guard < PR_MAX_NODES) {
        const pr_node_t *en = &g_pr_nodes[cur];
        if (en->op == (uint8_t)SEED_OP_CONST) {
            *out_val = (uint64_t)en->a | ((uint64_t)en->b << 32U);
            return true;
        }
        if (en->op == (uint8_t)SEED_OP_BOOL) {
            *out_val = en->a ? UINT64_C(1) : UINT64_C(0);
            return true;
        }
        cur = en->next;
        guard++;
    }
    return false;
}

static bool pr_pow2_log2(uint64_t v, uint32_t *out_k) {
    if (!out_k || v == UINT64_C(0) || (v & (v - UINT64_C(1))) != UINT64_C(0)) {
        return false;
    }
    uint32_t k = 0U;
    while (k < 63U && (v >> k) > UINT64_C(1)) {
        k++;
    }
    *out_k = k;
    return true;
}

/* --- Hardware Cost Models (Pure u32/u64, Zero Float) --- */

static uint64_t pr_op_work(pr_profile_t prof, uint8_t op) {
    if (prof == PR_PROF_GPR) {
        if (pr_is_leaf_raw(op) && op != PR_OP_OPAQUE) return UINT64_C(1);
        if (op == PR_OP_OPAQUE) return UINT64_C(8);
        if (op == (uint8_t)SEED_OP_ADD || op == (uint8_t)SEED_OP_ADD_WRAP ||
            op == (uint8_t)SEED_OP_SUB || op == (uint8_t)SEED_OP_SUB_WRAP ||
            op == (uint8_t)SEED_OP_BXOR || op == (uint8_t)SEED_OP_SHL ||
            op == (uint8_t)SEED_OP_SHR || op == (uint8_t)SEED_OP_ASHR ||
            op == (uint8_t)SEED_OP_BNOT || op == (uint8_t)SEED_OP_NEG ||
            op == (uint8_t)SEED_OP_ROTL || op == (uint8_t)SEED_OP_ROTR) {
            return UINT64_C(2);
        }
        if (op == (uint8_t)SEED_OP_BAND || op == (uint8_t)SEED_OP_BOR) {
            return UINT64_C(3);
        }
        if (op == (uint8_t)SEED_OP_SELECT) return UINT64_C(8);
        if (pr_is_mul_op(op) || op == (uint8_t)SEED_OP_CONVOLVE) return UINT64_C(20);
        if (op == (uint8_t)SEED_OP_FWHT_STEP || op == (uint8_t)SEED_OP_LIFT3_FWD ||
            op == (uint8_t)SEED_OP_LIFT3_INV || op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM ||
            op == (uint8_t)SEED_OP_SUPERPOS_PROJ) {
            return UINT64_C(36);
        }
        return UINT64_C(10);
    }
    if (prof == PR_PROF_WASM) {
        if (pr_is_leaf_raw(op) && op != PR_OP_OPAQUE) return UINT64_C(2);
        if (op == PR_OP_OPAQUE) return UINT64_C(8);
        if (pr_is_mul_op(op)) return UINT64_C(3); /* single compact i64.mul */
        if (op == (uint8_t)SEED_OP_ADD || op == (uint8_t)SEED_OP_ADD_WRAP ||
            op == (uint8_t)SEED_OP_SUB || op == (uint8_t)SEED_OP_SUB_WRAP ||
            op == (uint8_t)SEED_OP_BXOR || op == (uint8_t)SEED_OP_BNOT ||
            op == (uint8_t)SEED_OP_NEG) {
            return UINT64_C(5);
        }
        if (op == (uint8_t)SEED_OP_SHL || op == (uint8_t)SEED_OP_SHR ||
            op == (uint8_t)SEED_OP_ASHR || op == (uint8_t)SEED_OP_BAND ||
            op == (uint8_t)SEED_OP_BOR || op == (uint8_t)SEED_OP_ROTL ||
            op == (uint8_t)SEED_OP_ROTR) {
            return UINT64_C(6);
        }
        if (op == (uint8_t)SEED_OP_SELECT) return UINT64_C(8);
        if (op == (uint8_t)SEED_OP_CONVOLVE) return UINT64_C(24);
        if (op == (uint8_t)SEED_OP_FWHT_STEP || op == (uint8_t)SEED_OP_LIFT3_FWD ||
            op == (uint8_t)SEED_OP_LIFT3_INV || op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM ||
            op == (uint8_t)SEED_OP_SUPERPOS_PROJ) {
            return UINT64_C(36);
        }
        return UINT64_C(10);
    }
    /* PR_PROF_GPU work weight */
    if (pr_is_leaf_raw(op) && op != PR_OP_OPAQUE) return UINT64_C(1);
    if (op == PR_OP_OPAQUE) return UINT64_C(8);
    if (op == (uint8_t)SEED_OP_ADD || op == (uint8_t)SEED_OP_ADD_WRAP ||
        op == (uint8_t)SEED_OP_SUB || op == (uint8_t)SEED_OP_SUB_WRAP ||
        op == (uint8_t)SEED_OP_BXOR || op == (uint8_t)SEED_OP_BAND ||
        op == (uint8_t)SEED_OP_BOR || op == (uint8_t)SEED_OP_BNOT ||
        op == (uint8_t)SEED_OP_NEG || op == (uint8_t)SEED_OP_SHL ||
        op == (uint8_t)SEED_OP_SHR || op == (uint8_t)SEED_OP_ASHR ||
        op == (uint8_t)SEED_OP_ROTL || op == (uint8_t)SEED_OP_ROTR) {
        return UINT64_C(2);
    }
    if (pr_is_mul_op(op)) return UINT64_C(4);
    if (op == (uint8_t)SEED_OP_SELECT) return UINT64_C(6);
    if (op == (uint8_t)SEED_OP_CONVOLVE) return UINT64_C(16);
    if (op == (uint8_t)SEED_OP_FWHT_STEP || op == (uint8_t)SEED_OP_LIFT3_FWD ||
        op == (uint8_t)SEED_OP_LIFT3_INV || op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM ||
        op == (uint8_t)SEED_OP_SUPERPOS_PROJ) {
        return UINT64_C(24);
    }
    return UINT64_C(8);
}

static uint32_t pr_op_gpu_depth(uint8_t op) {
    if (pr_is_leaf_raw(op) && op != PR_OP_OPAQUE) return 0U;
    if (op == PR_OP_OPAQUE) return 2U;
    if (op == (uint8_t)SEED_OP_ADD || op == (uint8_t)SEED_OP_ADD_WRAP ||
        op == (uint8_t)SEED_OP_SUB || op == (uint8_t)SEED_OP_SUB_WRAP ||
        op == (uint8_t)SEED_OP_BXOR || op == (uint8_t)SEED_OP_BAND ||
        op == (uint8_t)SEED_OP_BOR || op == (uint8_t)SEED_OP_BNOT ||
        op == (uint8_t)SEED_OP_NEG) {
        return 1U;
    }
    if (op == (uint8_t)SEED_OP_SHL || op == (uint8_t)SEED_OP_SHR ||
        op == (uint8_t)SEED_OP_ASHR || op == (uint8_t)SEED_OP_ROTL ||
        op == (uint8_t)SEED_OP_ROTR || pr_is_mul_op(op) ||
        op == (uint8_t)SEED_OP_SELECT) {
        return 2U;
    }
    if (op == (uint8_t)SEED_OP_CONVOLVE) return 6U;
    if (op == (uint8_t)SEED_OP_FWHT_STEP || op == (uint8_t)SEED_OP_LIFT3_FWD ||
        op == (uint8_t)SEED_OP_LIFT3_INV || op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM ||
        op == (uint8_t)SEED_OP_SUPERPOS_PROJ) {
        return 8U;
    }
    return 2U;
}

static uint32_t pr_u32_max(uint32_t a, uint32_t b) {
    return (a >= b) ? a : b;
}

static uint64_t pr_pack_gpu_cost(uint32_t depth, uint64_t work) {
    uint64_t d = (uint64_t)depth;
    if (d > UINT64_C(100000000)) {
        d = UINT64_C(100000000);
    }
    uint64_t w = (work > UINT64_C(9999)) ? UINT64_C(9999) : work;
    return d * UINT64_C(10000) + w;
}

static uint32_t pr_intern_expr(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 64U) {
        return pr_add_node(PR_OP_OPAQUE, 0U, 0U, node, 0U, 0U);
    }
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == (uint8_t)SEED_OP_NOP && n->a > 0U) {
        return pr_intern_expr(u, n->a, depth + 1U);
    }
    if (n->op == (uint8_t)SEED_OP_BVAR && n->a < PR_MAX_LOCALS && g_pr_local_has[n->a]) {
        return pr_find(g_pr_local_ec[n->a]);
    }
    if (pr_is_leaf_raw(n->op)) {
        return pr_add_node(n->op, n->flags, n->slot_idx, n->a, n->b, n->c);
    }
    if (pr_is_pure_bin(n->op)) {
        uint32_t ca = pr_intern_expr(u, n->a, depth + 1U);
        uint32_t cb = pr_intern_expr(u, n->b, depth + 1U);
        if (ca == UINT32_C(0xFFFFFFFF) || cb == UINT32_C(0xFFFFFFFF)) {
            return pr_add_node(PR_OP_OPAQUE, 0U, 0U, node, 0U, 0U);
        }
        return pr_add_node(n->op, n->flags, n->slot_idx, ca, cb, n->c);
    }
    if (pr_is_pure_un(n->op)) {
        if (n->op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM) {
            uint32_t cb = pr_intern_expr(u, n->b, depth + 1U);
            if (cb == UINT32_C(0xFFFFFFFF)) {
                return pr_add_node(PR_OP_OPAQUE, 0U, 0U, node, 0U, 0U);
            }
            return pr_add_node(n->op, n->flags, n->slot_idx, n->a, cb, n->c);
        }
        uint32_t ca = pr_intern_expr(u, n->a, depth + 1U);
        if (ca == UINT32_C(0xFFFFFFFF)) {
            return pr_add_node(PR_OP_OPAQUE, 0U, 0U, node, 0U, 0U);
        }
        return pr_add_node(n->op, n->flags, n->slot_idx, ca, n->b, n->c);
    }
    if (n->op == (uint8_t)SEED_OP_SELECT) {
        uint32_t ca = pr_intern_expr(u, n->a, depth + 1U);
        uint32_t cb = pr_intern_expr(u, n->b, depth + 1U);
        uint32_t cc = pr_intern_expr(u, n->c, depth + 1U);
        if (ca == UINT32_C(0xFFFFFFFF) || cb == UINT32_C(0xFFFFFFFF) ||
            cc == UINT32_C(0xFFFFFFFF)) {
            return pr_add_node(PR_OP_OPAQUE, 0U, 0U, node, 0U, 0U);
        }
        return pr_add_node(n->op, n->flags, n->slot_idx, ca, cb, cc);
    }
    return pr_add_node(PR_OP_OPAQUE, 0U, 0U, node, 0U, 0U);
}

/* Helper: try matching (x << sh) in class `shift_ec` where `sh` is constant `want_sh` */
static bool pr_class_find_shl_const(uint32_t shift_ec, uint64_t want_sh, uint32_t *out_x) {
    uint32_t root = pr_find(shift_ec);
    if (root >= g_pr_class_cnt || root >= PR_MAX_CLASSES || !out_x) {
        return false;
    }
    uint32_t cur = g_pr_class_head[root];
    uint32_t guard = 0U;
    while (cur != UINT32_C(0xFFFFFFFF) && cur < g_pr_node_cnt && cur < PR_MAX_NODES &&
           guard < PR_MAX_NODES) {
        const pr_node_t *sub = &g_pr_nodes[cur];
        if (sub->op == (uint8_t)SEED_OP_SHL) {
            uint64_t kv = UINT64_C(0);
            if (pr_class_const(sub->b, &kv) && kv == want_sh) {
                *out_x = pr_find(sub->a);
                return true;
            }
        }
        cur = sub->next;
        guard++;
    }
    return false;
}

static uint32_t pr_saturate_once(void) {
    uint32_t changed = 0U;
    uint32_t nsnap = g_pr_node_cnt;
    if (nsnap > PR_MAX_NODES) {
        nsnap = PR_MAX_NODES;
    }
    for (uint32_t i = 0U; i < nsnap; ++i) {
        pr_node_t en = g_pr_nodes[i];
        uint32_t ec = pr_find(en.eclass);
        if (pr_is_leaf_raw(en.op)) {
            continue;
        }
        uint32_t ca = pr_find(en.a);
        uint32_t cb = pr_find(en.b);
        uint64_t va = UINT64_C(0);
        uint64_t vb = UINT64_C(0);
        bool has_a = pr_class_const(ca, &va);
        bool has_b = pr_is_pure_bin(en.op) && pr_class_const(cb, &vb);

        if (pr_is_mul_op(en.op)) {
            uint8_t add_op = pr_matching_add(en.op);
            if ((has_b && vb == UINT64_C(0)) || (has_a && va == UINT64_C(0))) {
                if (pr_union(ec, pr_add_const(UINT64_C(0)))) changed++;
            } else if (has_b && vb == UINT64_C(1)) {
                if (pr_union(ec, ca)) changed++;
            } else if (has_a && va == UINT64_C(1)) {
                if (pr_union(ec, cb)) changed++;
            } else {
                /* x * 3 <-> (x << 1) + x, x * 5 <-> (x << 2) + x, x * 2^k <-> x << k */
                uint64_t kv = UINT64_C(0);
                uint32_t base = UINT32_C(0);
                bool matched_const = false;
                if (has_b) {
                    kv = vb;
                    base = ca;
                    matched_const = true;
                } else if (has_a) {
                    kv = va;
                    base = cb;
                    matched_const = true;
                }
                if (matched_const) {
                    uint32_t sh = 0U;
                    if (kv == UINT64_C(3)) {
                        uint32_t c1 = pr_add_const(UINT64_C(1));
                        uint32_t sn = pr_add_node((uint8_t)SEED_OP_SHL, 0U, 0U, base, c1, en.c);
                        uint32_t an = pr_add_node(add_op, 0U, 0U, sn, base, en.c);
                        if (pr_union(ec, an)) changed++;
                    } else if (kv == UINT64_C(5)) {
                        uint32_t c2 = pr_add_const(UINT64_C(2));
                        uint32_t sn = pr_add_node((uint8_t)SEED_OP_SHL, 0U, 0U, base, c2, en.c);
                        uint32_t an = pr_add_node(add_op, 0U, 0U, sn, base, en.c);
                        if (pr_union(ec, an)) changed++;
                    } else if (pr_pow2_log2(kv, &sh) && sh > 0U) {
                        uint32_t kc = pr_add_const((uint64_t)sh);
                        uint32_t sn = pr_add_node((uint8_t)SEED_OP_SHL, 0U, 0U, base, kc, en.c);
                        if (pr_union(ec, sn)) changed++;
                    }
                }
                /* Distribution: (a + b) * c -> (a * c) + (b * c) */
                if (ca < g_pr_class_cnt && ca < PR_MAX_CLASSES) {
                    uint32_t cur = g_pr_class_head[ca];
                    uint32_t guard = 0U;
                    while (cur != UINT32_C(0xFFFFFFFF) && cur < g_pr_node_cnt &&
                           cur < PR_MAX_NODES && guard < PR_MAX_NODES) {
                        pr_node_t sub = g_pr_nodes[cur];
                        if (sub.op == add_op && g_pr_node_cnt + 4U < PR_MAX_NODES) {
                            uint32_t m1 = pr_add_node(en.op, 0U, 0U, sub.a, cb, en.c);
                            uint32_t m2 = pr_add_node(en.op, 0U, 0U, sub.b, cb, en.c);
                            uint32_t sum = pr_add_node(add_op, 0U, 0U, m1, m2, en.c);
                            if (pr_union(ec, sum)) changed++;
                            break;
                        }
                        cur = sub.next;
                        guard++;
                    }
                }
            }
        } else if (pr_is_add_op(en.op)) {
            uint8_t mul_op = pr_matching_mul(en.op);
            if (has_b && vb == UINT64_C(0)) {
                if (pr_union(ec, ca)) changed++;
            } else if (has_a && va == UINT64_C(0)) {
                if (pr_union(ec, cb)) changed++;
            } else {
                /* Reverse strength reduction: (x << 1) + x -> x * 3, (x << 2) + x -> x * 5 */
                uint32_t sx = UINT32_C(0);
                if (pr_class_find_shl_const(ca, UINT64_C(1), &sx) && sx == cb) {
                    uint32_t c3 = pr_add_const(UINT64_C(3));
                    uint32_t mn = pr_add_node(mul_op, 0U, 0U, sx, c3, en.c);
                    if (pr_union(ec, mn)) changed++;
                } else if (pr_class_find_shl_const(cb, UINT64_C(1), &sx) && sx == ca) {
                    uint32_t c3 = pr_add_const(UINT64_C(3));
                    uint32_t mn = pr_add_node(mul_op, 0U, 0U, sx, c3, en.c);
                    if (pr_union(ec, mn)) changed++;
                } else if (pr_class_find_shl_const(ca, UINT64_C(2), &sx) && sx == cb) {
                    uint32_t c5 = pr_add_const(UINT64_C(5));
                    uint32_t mn = pr_add_node(mul_op, 0U, 0U, sx, c5, en.c);
                    if (pr_union(ec, mn)) changed++;
                } else if (pr_class_find_shl_const(cb, UINT64_C(2), &sx) && sx == ca) {
                    uint32_t c5 = pr_add_const(UINT64_C(5));
                    uint32_t mn = pr_add_node(mul_op, 0U, 0U, sx, c5, en.c);
                    if (pr_union(ec, mn)) changed++;
                }
                /* Factoring: (a * c) + (b * c) <-> (a + b) * c (all 4 operand orders) */
                if (ca < g_pr_class_cnt && ca < PR_MAX_CLASSES &&
                    cb < g_pr_class_cnt && cb < PR_MAX_CLASSES &&
                    g_pr_node_cnt + 4U < PR_MAX_NODES) {
                    uint32_t la = g_pr_class_head[ca];
                    uint32_t guard_l = 0U;
                    bool factored = false;
                    while (!factored && la != UINT32_C(0xFFFFFFFF) && la < g_pr_node_cnt &&
                           la < PR_MAX_NODES && guard_l < 32U) {
                        pr_node_t nl = g_pr_nodes[la];
                        if (nl.op == mul_op) {
                            uint32_t l1 = pr_find(nl.a);
                            uint32_t l2 = pr_find(nl.b);
                            uint32_t rb = g_pr_class_head[cb];
                            uint32_t guard_r = 0U;
                            while (!factored && rb != UINT32_C(0xFFFFFFFF) && rb < g_pr_node_cnt &&
                                   rb < PR_MAX_NODES && guard_r < 32U) {
                                pr_node_t nr = g_pr_nodes[rb];
                                if (nr.op == mul_op) {
                                    uint32_t r1 = pr_find(nr.a);
                                    uint32_t r2 = pr_find(nr.b);
                                    uint32_t fa = 0U, fb = 0U, fc = 0U;
                                    bool hit = false;
                                    if (l2 == r2)      { fa = l1; fb = r1; fc = l2; hit = true; }
                                    else if (l2 == r1) { fa = l1; fb = r2; fc = l2; hit = true; }
                                    else if (l1 == r2) { fa = l2; fb = r1; fc = l1; hit = true; }
                                    else if (l1 == r1) { fa = l2; fb = r2; fc = l1; hit = true; }
                                    if (hit) {
                                        uint32_t sum = pr_add_node(en.op, 0U, 0U, fa, fb, en.c);
                                        uint32_t prod = pr_add_node(mul_op, 0U, 0U, sum, fc, en.c);
                                        if (pr_union(ec, prod)) changed++;
                                        factored = true;
                                    }
                                }
                                rb = nr.next;
                                guard_r++;
                            }
                        }
                        la = nl.next;
                        guard_l++;
                    }
                }
            }
        } else if (en.op == (uint8_t)SEED_OP_SUB_WRAP || en.op == (uint8_t)SEED_OP_SUB) {
            if (has_b && vb == UINT64_C(0)) {
                if (pr_union(ec, ca)) changed++;
            } else if (ca == cb) {
                if (pr_union(ec, pr_add_const(UINT64_C(0)))) changed++;
            }
        } else if (en.op == (uint8_t)SEED_OP_BXOR) {
            if (ca == cb) {
                if (pr_union(ec, pr_add_const(UINT64_C(0)))) changed++;
            } else if (has_b && vb == UINT64_C(0)) {
                if (pr_union(ec, ca)) changed++;
            } else if (has_a && va == UINT64_C(0)) {
                if (pr_union(ec, cb)) changed++;
            } else if (ca < g_pr_class_cnt && ca < PR_MAX_CLASSES) {
                uint32_t cur = g_pr_class_head[ca];
                uint32_t guard = 0U;
                while (cur != UINT32_C(0xFFFFFFFF) && cur < g_pr_node_cnt &&
                       cur < PR_MAX_NODES && guard < PR_MAX_NODES) {
                    const pr_node_t *sub = &g_pr_nodes[cur];
                    if (sub->op == (uint8_t)SEED_OP_BXOR) {
                        uint32_t sa = pr_find(sub->a);
                        uint32_t sb = pr_find(sub->b);
                        if (sb == cb && pr_union(ec, sa)) changed++;
                        else if (sa == cb && pr_union(ec, sb)) changed++;
                    }
                    cur = sub->next;
                    guard++;
                }
            }
        } else if (en.op == (uint8_t)SEED_OP_BNOT) {
            if (ca < g_pr_class_cnt && ca < PR_MAX_CLASSES) {
                uint32_t cur = g_pr_class_head[ca];
                uint32_t guard = 0U;
                while (cur != UINT32_C(0xFFFFFFFF) && cur < g_pr_node_cnt &&
                       cur < PR_MAX_NODES && guard < PR_MAX_NODES) {
                    if (g_pr_nodes[cur].op == (uint8_t)SEED_OP_BNOT) {
                        if (pr_union(ec, pr_find(g_pr_nodes[cur].a))) changed++;
                    }
                    cur = g_pr_nodes[cur].next;
                    guard++;
                }
            }
        } else if (en.op == (uint8_t)SEED_OP_BAND) {
            if (ca == cb) {
                if (pr_union(ec, ca)) changed++;
            } else if ((has_b && vb == UINT64_C(0)) || (has_a && va == UINT64_C(0))) {
                if (pr_union(ec, pr_add_const(UINT64_C(0)))) changed++;
            }
        } else if (en.op == (uint8_t)SEED_OP_BOR) {
            if (ca == cb) {
                if (pr_union(ec, ca)) changed++;
            } else if (has_b && vb == UINT64_C(0)) {
                if (pr_union(ec, ca)) changed++;
            } else if (has_a && va == UINT64_C(0)) {
                if (pr_union(ec, cb)) changed++;
            }
        } else if (en.op == (uint8_t)SEED_OP_SHL) {
            if (has_b && vb == UINT64_C(0)) {
                if (pr_union(ec, ca)) changed++;
            } else if (has_b && vb > UINT64_C(0) && vb < UINT64_C(64)) {
                /* Bidirectional: x << k -> x * 2^k */
                uint64_t pow2 = UINT64_C(1) << (uint32_t)vb;
                uint32_t kc = pr_add_const(pow2);
                uint32_t mn = pr_add_node((uint8_t)SEED_OP_MUL_WRAP, 0U, 0U, ca, kc, en.c);
                if (pr_union(ec, mn)) changed++;
            }
        } else if (en.op == (uint8_t)SEED_OP_SHR || en.op == (uint8_t)SEED_OP_ASHR) {
            if (has_b && vb == UINT64_C(0)) {
                if (pr_union(ec, ca)) changed++;
            }
        } else if (en.op == (uint8_t)SEED_OP_SELECT) {
            uint32_t cc = pr_find(en.c);
            if (cb == cc) {
                if (pr_union(ec, cb)) changed++;
            } else if (has_a) {
                if (pr_union(ec, va != UINT64_C(0) ? cb : cc)) changed++;
            }
        } else if (en.op == (uint8_t)SEED_OP_ROTL || en.op == (uint8_t)SEED_OP_ROTR) {
            uint8_t inv_op = (en.op == (uint8_t)SEED_OP_ROTL) ? (uint8_t)SEED_OP_ROTR
                                                              : (uint8_t)SEED_OP_ROTL;
            if (ca < g_pr_class_cnt && ca < PR_MAX_CLASSES) {
                uint32_t cur = g_pr_class_head[ca];
                uint32_t guard = 0U;
                while (cur != UINT32_C(0xFFFFFFFF) && cur < g_pr_node_cnt &&
                       cur < PR_MAX_NODES && guard < PR_MAX_NODES) {
                    const pr_node_t *sub = &g_pr_nodes[cur];
                    if (sub->op == inv_op && pr_find(sub->b) == cb) {
                        if (pr_union(ec, pr_find(sub->a))) changed++;
                    }
                    cur = sub->next;
                    guard++;
                }
            }
        } else if (en.op == (uint8_t)SEED_OP_FWHT_STEP) {
            uint64_t n1 = UINT64_C(0);
            uint32_t l2 = 0U;
            if (pr_class_const(pr_find(en.b), &n1) && n1 >= UINT64_C(4) &&
                pr_pow2_log2(n1, &l2) && (l2 & 1U) == 0U &&
                ca < g_pr_class_cnt && ca < PR_MAX_CLASSES) {
                uint32_t cur = g_pr_class_head[ca];
                uint32_t guard = 0U;
                while (cur != UINT32_C(0xFFFFFFFF) && cur < g_pr_node_cnt &&
                       cur < PR_MAX_NODES && guard < PR_MAX_NODES) {
                    const pr_node_t *sub = &g_pr_nodes[cur];
                    uint64_t n2 = UINT64_C(0);
                    if (sub->op == (uint8_t)SEED_OP_FWHT_STEP &&
                        pr_class_const(pr_find(sub->b), &n2) && n2 == n1) {
                        uint32_t kc = pr_add_const((uint64_t)l2);
                        uint32_t sn = pr_add_node((uint8_t)SEED_OP_SHL, 0U, 0U,
                                                  pr_find(sub->a), kc, en.c);
                        if (pr_union(ec, sn)) changed++;
                    }
                    cur = sub->next;
                    guard++;
                }
            }
        } else if (en.op == (uint8_t)SEED_OP_LIFT3_INV) {
            if (ca < g_pr_class_cnt && ca < PR_MAX_CLASSES) {
                uint32_t cur = g_pr_class_head[ca];
                uint32_t guard = 0U;
                while (cur != UINT32_C(0xFFFFFFFF) && cur < g_pr_node_cnt &&
                       cur < PR_MAX_NODES && guard < PR_MAX_NODES) {
                    const pr_node_t *sub = &g_pr_nodes[cur];
                    if (sub->op == (uint8_t)SEED_OP_LIFT3_FWD && pr_find(sub->b) == cb) {
                        if (pr_union(ec, pr_find(sub->a))) changed++;
                    }
                    cur = sub->next;
                    guard++;
                }
            }
        } else if (en.op == (uint8_t)SEED_OP_CONVOLVE) {
            uint32_t mn = pr_add_node((uint8_t)SEED_OP_MUL_WRAP, 0U, 0U, ca, cb, en.c);
            if (pr_union(ec, mn)) changed++;
        } else if (en.op == (uint8_t)SEED_OP_SUPERPOS_PROJ) {
            if (ca < g_pr_class_cnt && ca < PR_MAX_CLASSES) {
                uint32_t cur = g_pr_class_head[ca];
                uint32_t guard = 0U;
                while (cur != UINT32_C(0xFFFFFFFF) && cur < g_pr_node_cnt &&
                       cur < PR_MAX_NODES && guard < PR_MAX_NODES) {
                    const pr_node_t *sub = &g_pr_nodes[cur];
                    if (sub->op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM) {
                        if (pr_union(ec, pr_find(sub->b))) changed++;
                    }
                    cur = sub->next;
                    guard++;
                }
            }
        } else if (en.op == (uint8_t)SEED_OP_RESCALE) {
            if (en.b == 0U) {
                if (pr_union(ec, ca)) changed++;
            }
        }
    }
    return changed;
}

static void pr_extract_costs(pr_profile_t prof) {
    for (uint32_t i = 0U; i < g_pr_class_cnt && i < PR_MAX_CLASSES; ++i) {
        g_pr_best_cost[i] = PR_INF_COST;
        g_pr_best_node[i] = UINT32_C(0xFFFFFFFF);
        g_pr_best_depth[i] = 0U;
        g_pr_best_work[i] = PR_INF_COST;
    }
    for (uint32_t iter = 0U; iter < 16U; ++iter) {
        bool improved = false;
        for (uint32_t ni = 0U; ni < g_pr_node_cnt && ni < PR_MAX_NODES; ++ni) {
            const pr_node_t *en = &g_pr_nodes[ni];
            uint32_t ec = pr_find(en->eclass);
            if (ec >= g_pr_class_cnt || ec >= PR_MAX_CLASSES) {
                continue;
            }
            uint64_t work = pr_op_work(prof, en->op);
            uint32_t depth = pr_op_gpu_depth(en->op);
            if (!pr_is_leaf_raw(en->op)) {
                uint32_t ca = (en->op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM) ? pr_find(en->b)
                                                                            : pr_find(en->a);
                if (ca >= g_pr_class_cnt || ca >= PR_MAX_CLASSES ||
                    g_pr_best_cost[ca] >= PR_INF_LIMIT) {
                    continue;
                }
                work += g_pr_best_work[ca];
                depth = pr_op_gpu_depth(en->op) + g_pr_best_depth[ca];
                if (pr_is_pure_bin(en->op) || en->op == (uint8_t)SEED_OP_SELECT) {
                    uint32_t cb = pr_find(en->b);
                    if (cb >= g_pr_class_cnt || cb >= PR_MAX_CLASSES ||
                        g_pr_best_cost[cb] >= PR_INF_LIMIT) {
                        continue;
                    }
                    work += g_pr_best_work[cb];
                    depth = pr_op_gpu_depth(en->op) +
                            pr_u32_max(g_pr_best_depth[ca], g_pr_best_depth[cb]);
                }
                if (en->op == (uint8_t)SEED_OP_SELECT) {
                    uint32_t cb = pr_find(en->b);
                    uint32_t cc = pr_find(en->c);
                    if (cc >= g_pr_class_cnt || cc >= PR_MAX_CLASSES ||
                        g_pr_best_cost[cc] >= PR_INF_LIMIT) {
                        continue;
                    }
                    work += g_pr_best_work[cc];
                    depth = pr_op_gpu_depth(en->op) +
                            pr_u32_max(g_pr_best_depth[ca],
                                       pr_u32_max(g_pr_best_depth[cb], g_pr_best_depth[cc]));
                }
            }
            uint64_t cost = (prof == PR_PROF_GPU) ? pr_pack_gpu_cost(depth, work) : work;
            if (cost < g_pr_best_cost[ec]) {
                g_pr_best_cost[ec] = cost;
                g_pr_best_depth[ec] = depth;
                g_pr_best_work[ec] = work;
                g_pr_best_node[ec] = ni;
                improved = true;
            }
        }
        if (!improved) {
            break;
        }
    }
}

static uint32_t pr_materialize(seed_unit_t *u, uint32_t cid, uint32_t depth) {
    uint32_t root = pr_find(cid);
    if (!u || root >= g_pr_class_cnt || root >= PR_MAX_CLASSES || depth > 64U) {
        return 0U;
    }
    uint32_t nid = g_pr_best_node[root];
    if (nid == UINT32_C(0xFFFFFFFF) || nid >= g_pr_node_cnt || nid >= PR_MAX_NODES) {
        return 0U;
    }
    const pr_node_t *en = &g_pr_nodes[nid];
    if (en->op == PR_OP_OPAQUE) {
        return en->a;
    }
    if (pr_is_leaf_raw(en->op)) {
        return seed_add_skel(u, en->op, en->flags, en->slot_idx, en->a, en->b, en->c);
    }
    if (pr_is_pure_bin(en->op)) {
        uint32_t na = pr_materialize(u, en->a, depth + 1U);
        uint32_t nb = pr_materialize(u, en->b, depth + 1U);
        return seed_add_skel(u, en->op, en->flags, en->slot_idx, na, nb, en->c);
    }
    if (pr_is_pure_un(en->op)) {
        if (en->op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM) {
            uint32_t nb = pr_materialize(u, en->b, depth + 1U);
            return seed_add_skel(u, en->op, en->flags, en->slot_idx, en->a, nb, en->c);
        }
        uint32_t na = pr_materialize(u, en->a, depth + 1U);
        return seed_add_skel(u, en->op, en->flags, en->slot_idx, na, en->b, en->c);
    }
    if (en->op == (uint8_t)SEED_OP_SELECT) {
        uint32_t na = pr_materialize(u, en->a, depth + 1U);
        uint32_t nb = pr_materialize(u, en->b, depth + 1U);
        uint32_t nc = pr_materialize(u, en->c, depth + 1U);
        return seed_add_skel(u, en->op, en->flags, en->slot_idx, na, nb, nc);
    }
    return 0U;
}

static bool pr_is_pure_expr_root(const seed_unit_t *u, uint32_t node) {
    if (!u || node == 0U || node >= u->skel_count) {
        return false;
    }
    uint8_t op = u->skel[node].op;
    return pr_is_pure_bin(op) || pr_is_pure_un(op) || op == (uint8_t)SEED_OP_SELECT;
}

static uint32_t pr_project_expr(seed_unit_t *u, uint32_t node, pr_profile_t prof,
                                uint32_t fuel, uint32_t *out_ec) {
    if (!u || node == 0U || node >= u->skel_count) {
        return node;
    }
    uint32_t root = pr_intern_expr(u, node, 0U);
    if (root == UINT32_C(0xFFFFFFFF)) {
        return node;
    }
    for (uint32_t f = 0U; f < fuel; ++f) {
        if (pr_saturate_once() == 0U) {
            break;
        }
    }
    pr_extract_costs(prof);
    uint32_t mat = pr_materialize(u, root, 0U);
    if (out_ec) {
        *out_ec = pr_find(root);
    }
    return (mat > 0U) ? mat : node;
}

static uint64_t pr_collect_deps(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 128U) {
        return UINT64_C(0);
    }
    const seed_skel_node_t *n = &u->skel[node];
    uint8_t op = n->op;
    if (op == (uint8_t)SEED_OP_BVAR) {
        if (n->a >= PR_MAX_LOCALS) {
            return UINT64_C(0);
        }
        uint64_t bit = UINT64_C(1) << (n->a & 63U);
        return g_pr_local_has[n->a] ? (bit | g_pr_local_deps[n->a]) : bit;
    }
    if (op == (uint8_t)SEED_OP_CONST || op == (uint8_t)SEED_OP_BOOL ||
        op == (uint8_t)SEED_OP_FN_REF || op == (uint8_t)SEED_OP_BARRIER ||
        op == (uint8_t)SEED_OP_ENTROPY) {
        return UINT64_C(0);
    }
    if (op == (uint8_t)SEED_OP_BLOCK || op == (uint8_t)SEED_OP_ARG) {
        return pr_collect_deps(u, n->a, depth + 1U) | pr_collect_deps(u, n->b, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_CALL) {
        return pr_collect_deps(u, n->b, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_IF) {
        return pr_collect_deps(u, n->a, depth + 1U) | pr_collect_deps(u, n->b, depth + 1U) |
               pr_collect_deps(u, n->c & 0xFFFFU, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_SELECT || op == (uint8_t)SEED_OP_MUL_SHR) {
        return pr_collect_deps(u, n->a, depth + 1U) | pr_collect_deps(u, n->b, depth + 1U) |
               pr_collect_deps(u, n->c, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_SYM_SHR || pr_is_pure_bin(op)) {
        return pr_collect_deps(u, n->a, depth + 1U) | pr_collect_deps(u, n->b, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM) {
        return pr_collect_deps(u, n->b, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_NOP || pr_is_pure_un(op)) {
        return pr_collect_deps(u, n->a, depth + 1U);
    }
    return UINT64_C(0);
}

static uint64_t pr_collect_mut_mask(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 128U) {
        return UINT64_C(0);
    }
    const seed_skel_node_t *n = &u->skel[node];
    uint8_t op = n->op;
    if (op == (uint8_t)SEED_OP_BLOCK) {
        return pr_collect_mut_mask(u, n->a, depth + 1U) |
               pr_collect_mut_mask(u, n->b, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_ASSIGN) {
        uint64_t m = pr_collect_mut_mask(u, n->b, depth + 1U);
        if (n->a > 0U && n->a < u->skel_count && u->skel[n->a].op == (uint8_t)SEED_OP_BVAR &&
            u->skel[n->a].a < PR_MAX_LOCALS) {
            m |= UINT64_C(1) << (u->skel[n->a].a & 63U);
        }
        return m;
    }
    if (op == (uint8_t)SEED_OP_LET) {
        uint64_t m = pr_collect_mut_mask(u, n->b, depth + 1U);
        if (n->a < PR_MAX_LOCALS) {
            m |= UINT64_C(1) << (n->a & 63U);
        }
        return m;
    }
    if (op == (uint8_t)SEED_OP_IF) {
        return pr_collect_mut_mask(u, n->b, depth + 1U) |
               pr_collect_mut_mask(u, n->c & 0xFFFFU, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_STEP) {
        uint32_t lv = n->c & 0xFFFFU;
        uint64_t m = (lv < PR_MAX_LOCALS) ? (UINT64_C(1) << (lv & 63U)) : UINT64_C(0);
        uint32_t bn = n->b;
        if ((n->flags & 2U) != 0U && bn > 0U && bn < u->skel_count &&
            u->skel[bn].op == (uint8_t)SEED_OP_ARG) {
            bn = u->skel[bn].b;
        }
        return m | pr_collect_mut_mask(u, bn, depth + 1U);
    }
    return UINT64_C(0);
}

static void pr_invalidate_local(uint32_t lv) {
    if (lv >= PR_MAX_LOCALS) {
        return;
    }
    uint64_t bit = UINT64_C(1) << (lv & 63U);
    g_pr_local_has[lv] = 0U;
    g_pr_local_deps[lv] = UINT64_C(0);
    g_pr_local_ver[lv]++;
    for (uint32_t k = 0U; k < PR_MAX_LOCALS; ++k) {
        if (g_pr_local_has[k] && (g_pr_local_deps[k] & bit) != UINT64_C(0)) {
            g_pr_local_has[k] = 0U;
            g_pr_local_deps[k] = UINT64_C(0);
            g_pr_local_ver[k]++;
        }
    }
}

static void pr_invalidate_mask(uint64_t mask) {
    for (uint32_t lv = 0U; lv < PR_MAX_LOCALS; ++lv) {
        if ((mask & (UINT64_C(1) << (lv & 63U))) != UINT64_C(0)) {
            pr_invalidate_local(lv);
        }
    }
}

static uint32_t pr_walk_stmt(seed_unit_t *u, uint32_t node, pr_profile_t prof,
                             uint32_t fuel, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 128U) {
        return node;
    }
    uint8_t op = u->skel[node].op;
    if (op == (uint8_t)SEED_OP_BLOCK) {
        uint32_t stmts[256];
        uint32_t ids[256];
        uint32_t sc = 0U;
        uint32_t cur = node;
        while (cur > 0U && cur < u->skel_count && u->skel[cur].op == (uint8_t)SEED_OP_BLOCK &&
               sc < 255U) {
            ids[sc] = cur;
            stmts[sc] = u->skel[cur].b;
            sc++;
            cur = u->skel[cur].a;
        }
        uint32_t prev = pr_walk_stmt(u, cur, prof, fuel, depth + 1U);
        for (uint32_t si = sc; si > 0U; --si) {
            uint32_t idx = si - 1U;
            uint32_t ns = pr_walk_stmt(u, stmts[idx], prof, fuel, depth + 1U);
            uint32_t bid = ids[idx];
            if (bid < u->skel_count) {
                u->skel[bid].a = prev;
                u->skel[bid].b = ns;
                prev = bid;
            }
        }
        return prev;
    }
    if (op == (uint8_t)SEED_OP_LET) {
        uint32_t lidx = u->skel[node].a;
        uint16_t slot_idx = u->skel[node].slot_idx;
        bool is_mut = (u->skel[node].flags & 1U) != 0U;
        uint32_t rhs = u->skel[node].b;
        uint64_t rhs_deps = pr_collect_deps(u, rhs, 0U);
        uint32_t ec = UINT32_C(0xFFFFFFFF);
        if (!is_mut && lidx < PR_MAX_LOCALS && pr_is_pure_expr_root(u, rhs)) {
            u->skel[node].b = pr_project_expr(u, rhs, prof, fuel, &ec);
            rhs_deps |= pr_collect_deps(u, u->skel[node].b, 0U);
        } else if (pr_is_pure_expr_root(u, rhs)) {
            u->skel[node].b = pr_project_expr(u, rhs, prof, fuel, NULL);
        } else {
            u->skel[node].b = pr_walk_stmt(u, rhs, prof, fuel, depth + 1U);
        }
        pr_invalidate_local(lidx);
        bool is_secret = (slot_idx < u->slot_count) &&
                         (u->slots[slot_idx].type_kind == (uint8_t)SEED_TY_SECRET ||
                          (u->slots[slot_idx].effect_mask & SEED_EFF_SECRET) != 0U);
        if (!is_mut && !is_secret && lidx < PR_MAX_LOCALS && ec != UINT32_C(0xFFFFFFFF)) {
            uint32_t bv_ec = pr_add_node((uint8_t)SEED_OP_BVAR, 0U, slot_idx, lidx, 0U, 0U);
            if (bv_ec != UINT32_C(0xFFFFFFFF)) {
                (void)pr_union(ec, bv_ec);
            }
            g_pr_local_ec[lidx] = pr_find(ec);
            g_pr_local_has[lidx] = 1U;
            g_pr_local_deps[lidx] = rhs_deps;
        }
        return node;
    }
    if (op == (uint8_t)SEED_OP_ASSIGN) {
        if (pr_is_pure_expr_root(u, u->skel[node].b)) {
            u->skel[node].b = pr_project_expr(u, u->skel[node].b, prof, fuel, NULL);
        } else {
            u->skel[node].b = pr_walk_stmt(u, u->skel[node].b, prof, fuel, depth + 1U);
        }
        uint32_t lhs = u->skel[node].a;
        if (lhs > 0U && lhs < u->skel_count && u->skel[lhs].op == (uint8_t)SEED_OP_BVAR &&
            u->skel[lhs].a < PR_MAX_LOCALS) {
            pr_invalidate_local(u->skel[lhs].a);
        }
        return node;
    }
    if (op == (uint8_t)SEED_OP_IF) {
        if (pr_is_pure_expr_root(u, u->skel[node].a)) {
            u->skel[node].a = pr_project_expr(u, u->skel[node].a, prof, fuel, NULL);
        }
        uint8_t saved_has[PR_MAX_LOCALS];
        uint64_t saved_deps[PR_MAX_LOCALS];
        uint32_t saved_ec[PR_MAX_LOCALS];
        seed_memcpy_s(saved_has, g_pr_local_has, sizeof(saved_has));
        seed_memcpy_s(saved_deps, g_pr_local_deps, sizeof(saved_deps));
        seed_memcpy_s(saved_ec, g_pr_local_ec, sizeof(saved_ec));
        u->skel[node].b = pr_walk_stmt(u, u->skel[node].b, prof, fuel, depth + 1U);
        seed_memcpy_s(g_pr_local_has, saved_has, sizeof(saved_has));
        seed_memcpy_s(g_pr_local_deps, saved_deps, sizeof(saved_deps));
        seed_memcpy_s(g_pr_local_ec, saved_ec, sizeof(saved_ec));
        uint32_t el = u->skel[node].c & 0xFFFFU;
        if (el > 0U) {
            uint32_t nel = pr_walk_stmt(u, el, prof, fuel, depth + 1U);
            u->skel[node].c = (u->skel[node].c & UINT32_C(0xFFFF0000)) | (nel & 0xFFFFU);
        }
        seed_memcpy_s(g_pr_local_has, saved_has, sizeof(saved_has));
        seed_memcpy_s(g_pr_local_deps, saved_deps, sizeof(saved_deps));
        seed_memcpy_s(g_pr_local_ec, saved_ec, sizeof(saved_ec));
        uint64_t mm = pr_collect_mut_mask(u, u->skel[node].b, 0U) |
                      pr_collect_mut_mask(u, u->skel[node].c & 0xFFFFU, 0U);
        pr_invalidate_mask(mm);
        return node;
    }
    if (op == (uint8_t)SEED_OP_STEP) {
        uint8_t saved_has[PR_MAX_LOCALS];
        uint64_t saved_deps[PR_MAX_LOCALS];
        uint32_t saved_ec[PR_MAX_LOCALS];
        seed_memcpy_s(saved_has, g_pr_local_has, sizeof(saved_has));
        seed_memcpy_s(saved_deps, g_pr_local_deps, sizeof(saved_deps));
        seed_memcpy_s(saved_ec, g_pr_local_ec, sizeof(saved_ec));
        uint32_t bnode = u->skel[node].b;
        bool has_where = ((u->skel[node].flags & 2U) != 0U && bnode > 0U && bnode < u->skel_count &&
                          u->skel[bnode].op == (uint8_t)SEED_OP_ARG);
        uint32_t body_root = has_where ? u->skel[bnode].b : bnode;
        uint32_t lv = u->skel[node].c & 0xFFFFU;
        uint64_t mm = pr_collect_mut_mask(u, body_root, 0U);
        if (lv < PR_MAX_LOCALS) {
            mm |= UINT64_C(1) << (lv & 63U);
        }
        pr_invalidate_mask(mm);
        seed_memset_s(g_pr_local_has, 0U, sizeof(g_pr_local_has));
        seed_memset_s(g_pr_local_deps, 0U, sizeof(g_pr_local_deps));
        if (has_where && bnode < u->skel_count) {
            u->skel[bnode].b = pr_walk_stmt(u, u->skel[bnode].b, prof, fuel, depth + 1U);
        } else {
            u->skel[node].b = pr_walk_stmt(u, bnode, prof, fuel, depth + 1U);
        }
        seed_memcpy_s(g_pr_local_has, saved_has, sizeof(saved_has));
        seed_memcpy_s(g_pr_local_deps, saved_deps, sizeof(saved_deps));
        seed_memcpy_s(g_pr_local_ec, saved_ec, sizeof(saved_ec));
        pr_invalidate_mask(mm);
        return node;
    }
    if (pr_is_pure_expr_root(u, node)) {
        return pr_project_expr(u, node, prof, fuel, NULL);
    }
    return node;
}

static void pr_measure_node(const seed_unit_t *u, uint32_t node, pr_profile_t prof,
                            uint32_t depth, uint32_t *out_gpu_depth, uint64_t *out_work) {
    if (!u || node == 0U || node >= u->skel_count || depth > 128U) {
        if (out_gpu_depth) *out_gpu_depth = 0U;
        if (out_work) *out_work = UINT64_C(0);
        return;
    }
    const seed_skel_node_t *n = &u->skel[node];
    uint8_t op = n->op;
    if (op == (uint8_t)SEED_OP_BLOCK) {
        uint32_t d1 = 0U, d2 = 0U;
        uint64_t w1 = UINT64_C(0), w2 = UINT64_C(0);
        pr_measure_node(u, n->a, prof, depth + 1U, &d1, &w1);
        pr_measure_node(u, n->b, prof, depth + 1U, &d2, &w2);
        if (out_gpu_depth) *out_gpu_depth = pr_u32_max(d1, d2);
        if (out_work) *out_work = w1 + w2;
        return;
    }
    if (op == (uint8_t)SEED_OP_LET || op == (uint8_t)SEED_OP_ASSIGN) {
        pr_measure_node(u, n->b, prof, depth + 1U, out_gpu_depth, out_work);
        return;
    }
    if (op == (uint8_t)SEED_OP_IF) {
        uint32_t da = 0U, db = 0U, dc = 0U;
        uint64_t wa = UINT64_C(0), wb = UINT64_C(0), wc = UINT64_C(0);
        pr_measure_node(u, n->a, prof, depth + 1U, &da, &wa);
        pr_measure_node(u, n->b, prof, depth + 1U, &db, &wb);
        pr_measure_node(u, n->c & 0xFFFFU, prof, depth + 1U, &dc, &wc);
        if (out_gpu_depth) *out_gpu_depth = pr_u32_max(da, pr_u32_max(db, dc));
        if (out_work) *out_work = wa + wb + wc;
        return;
    }
    if (op == (uint8_t)SEED_OP_STEP) {
        pr_measure_node(u, n->b, prof, depth + 1U, out_gpu_depth, out_work);
        return;
    }
    if (pr_is_leaf_raw(op)) {
        if (out_gpu_depth) *out_gpu_depth = pr_op_gpu_depth(op);
        if (out_work) *out_work = pr_op_work(prof, op);
        return;
    }
    if (pr_is_pure_bin(op)) {
        uint32_t da = 0U, db = 0U;
        uint64_t wa = UINT64_C(0), wb = UINT64_C(0);
        pr_measure_node(u, n->a, prof, depth + 1U, &da, &wa);
        pr_measure_node(u, n->b, prof, depth + 1U, &db, &wb);
        if (out_gpu_depth) *out_gpu_depth = pr_op_gpu_depth(op) + pr_u32_max(da, db);
        if (out_work) *out_work = pr_op_work(prof, op) + wa + wb;
        return;
    }
    if (pr_is_pure_un(op)) {
        uint32_t da = 0U;
        uint64_t wa = UINT64_C(0);
        uint32_t child = (op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM) ? n->b : n->a;
        pr_measure_node(u, child, prof, depth + 1U, &da, &wa);
        if (out_gpu_depth) *out_gpu_depth = pr_op_gpu_depth(op) + da;
        if (out_work) *out_work = pr_op_work(prof, op) + wa;
        return;
    }
    if (op == (uint8_t)SEED_OP_SELECT) {
        uint32_t da = 0U, db = 0U, dc = 0U;
        uint64_t wa = UINT64_C(0), wb = UINT64_C(0), wc = UINT64_C(0);
        pr_measure_node(u, n->a, prof, depth + 1U, &da, &wa);
        pr_measure_node(u, n->b, prof, depth + 1U, &db, &wb);
        pr_measure_node(u, n->c, prof, depth + 1U, &dc, &wc);
        if (out_gpu_depth) *out_gpu_depth = pr_op_gpu_depth(op) + pr_u32_max(da, pr_u32_max(db, dc));
        if (out_work) *out_work = pr_op_work(prof, op) + wa + wb + wc;
        return;
    }
    if (out_gpu_depth) *out_gpu_depth = 0U;
    if (out_work) *out_work = UINT64_C(0);
}

static uint64_t pr_unit_cost(const seed_unit_t *u, pr_profile_t prof) {
    if (!u) {
        return UINT64_C(0);
    }
    uint64_t total = UINT64_C(0);
    for (uint32_t fi = 0U; fi < u->fn_count && fi < SEED_MAX_FNS; ++fi) {
        if (u->fns[fi].is_test || u->fns[fi].is_prop) {
            continue;
        }
        uint32_t d = 0U;
        uint64_t w = UINT64_C(0);
        pr_measure_node(u, u->fns[fi].body_root, prof, 0U, &d, &w);
        total += (prof == PR_PROF_GPU) ? pr_pack_gpu_cost(d, w) : w;
    }
    return total;
}

static void pr_project_unit(const seed_unit_t *src, seed_unit_t *dst, pr_profile_t prof,
                            uint64_t *out_cost) {
    if (!src || !dst) {
        return;
    }
    *dst = *src;
    for (uint32_t fi = 0U; fi < dst->fn_count && fi < SEED_MAX_FNS; ++fi) {
        if (dst->fns[fi].is_test || dst->fns[fi].is_prop) {
            continue;
        }
        pr_reset();
        dst->fns[fi].body_root = pr_walk_stmt(dst, dst->fns[fi].body_root, prof, 6U, 0U);
    }
    seed_sdag_compute_hashes(dst);
    if (out_cost) {
        *out_cost = pr_unit_cost(dst, prof);
    }
}

static void pr_append_orig_blocks(const char *src, size_t len, seed_buf_t *out) {
    size_t i = 0U;
    while (i + 5U < len) {
        bool at_sol = (i == 0U || src[i - 1U] == '\n');
        bool is_test = at_sol && (i + 5U < len) &&
                       src[i] == 't' && src[i + 1U] == 'e' && src[i + 2U] == 's' &&
                       src[i + 3U] == 't' && src[i + 4U] == ' ';
        bool is_prop = at_sol && (i + 9U < len) &&
                       src[i] == 'p' && src[i + 1U] == 'r' && src[i + 2U] == 'o' &&
                       src[i + 3U] == 'p' && src[i + 4U] == 'e' && src[i + 5U] == 'r' &&
                       src[i + 6U] == 't' && src[i + 7U] == 'y' && src[i + 8U] == ' ';
        if (is_test || is_prop) {
            size_t start = i;
            uint32_t depth = 0U;
            bool saw_brace = false;
            while (i < len) {
                if (src[i] == '{') {
                    depth++;
                    saw_brace = true;
                } else if (src[i] == '}') {
                    if (depth > 0U) {
                        depth--;
                    }
                    if (saw_brace && depth == 0U) {
                        i++;
                        break;
                    }
                }
                i++;
            }
            seed_buf_putc(out, '\n');
            for (size_t k = start; k < i && k < len; ++k) {
                seed_buf_putc(out, src[k]);
            }
            seed_buf_putc(out, '\n');
            continue;
        }
        i++;
    }
}

static bool pr_emit_unit_seed(const seed_unit_t *u, const char *orig_src, size_t orig_len,
                              seed_buf_t *ob) {
    if (!u || !ob) {
        return false;
    }
    g_pr_tmp = *u;
    uint32_t saved_fn_cnt = g_pr_tmp.fn_count;
    while (g_pr_tmp.fn_count > 0U &&
           (g_pr_tmp.fns[g_pr_tmp.fn_count - 1U].is_test ||
            g_pr_tmp.fns[g_pr_tmp.fn_count - 1U].is_prop)) {
        g_pr_tmp.fn_count--;
    }
    bool ok = seed_lens_emit_seed(&g_pr_tmp, ob);
    g_pr_tmp.fn_count = saved_fn_cnt;
    if (orig_src && orig_len > 0U) {
        pr_append_orig_blocks(orig_src, orig_len, ob);
    }
    return ok && !ob->overflow;
}

static const char *pr_profile_name(pr_profile_t p) {
    switch (p) {
    case PR_PROF_GPR:  return "gpr";
    case PR_PROF_WASM: return "wasm";
    case PR_PROF_GPU:  return "gpu";
    default:           return "all";
    }
}

static bool pr_parse_profile(const char *s, pr_profile_t *out) {
    if (!s || !out) {
        return false;
    }
    if (seed_streq(s, "gpr"))  { *out = PR_PROF_GPR;  return true; }
    if (seed_streq(s, "wasm")) { *out = PR_PROF_WASM; return true; }
    if (seed_streq(s, "gpu"))  { *out = PR_PROF_GPU;  return true; }
    if (seed_streq(s, "all"))  { *out = PR_PROF_ALL;  return true; }
    return false;
}

int seed_project_cli_main(uint32_t argc, char **argv) {
    if (argc < 2U || !argv) {
        fputs("Usage: seed project <in.seed> --profile <gpr|wasm|gpu|all> [-o <out.seed>] [--verify-smt]\n",
              stderr);
        return 1;
    }
    const char *in_path = NULL;
    const char *out_path = NULL;
    pr_profile_t prof = PR_PROF_ALL;
    bool has_prof = false;
    bool verify_smt = false;

    for (uint32_t i = 1U; i < argc; ++i) {
        if (seed_streq(argv[i], "--profile") && i + 1U < argc) {
            if (!pr_parse_profile(argv[++i], &prof)) {
                fprintf(stderr, "E0401 project:0 unknown profile '%s' (expected gpr|wasm|gpu|all)\n",
                        argv[i]);
                return 1;
            }
            has_prof = true;
        } else if (seed_streq(argv[i], "-o") && i + 1U < argc) {
            out_path = argv[++i];
        } else if (seed_streq(argv[i], "--verify-smt")) {
            verify_smt = true;
        } else if (!in_path && argv[i][0] != '-') {
            in_path = argv[i];
        } else {
            fprintf(stderr, "E0402 project:0 unexpected argument '%s'\n", argv[i]);
            return 1;
        }
    }
    if (!in_path || !has_prof) {
        fputs("Usage: seed project <in.seed> --profile <gpr|wasm|gpu|all> [-o <out.seed>] [--verify-smt]\n",
              stderr);
        return 1;
    }
    if (!seed_parse_file_with_imports(&g_pr_orig, in_path)) {
        fprintf(stderr, "E0100 project:0 cannot parse '%s'\n", in_path);
        return 2;
    }
    (void)seed_air_check_and_erase(&g_pr_orig);
    if (g_pr_orig.diag_count > 0U) {
        seed_buf_t db;
        seed_buf_init(&db, g_pr_diag, sizeof(g_pr_diag));
        seed_diag_format_agent(&g_pr_orig, &db);
        fputs(g_pr_diag, stderr);
        return 2;
    }

    size_t slen = 0U;
    FILE *fp = fopen(in_path, "rb");
    if (fp) {
        slen = fread(g_pr_src, 1U, sizeof(g_pr_src) - 1U, fp);
        fclose(fp);
        g_pr_src[slen] = '\0';
    }

    if (prof == PR_PROF_ALL) {
        uint64_t c_gpr = UINT64_C(0), c_wasm = UINT64_C(0), c_gpu = UINT64_C(0);
        uint32_t p_gpr = 0U, p_wasm = 0U, p_gpu = 0U;
        pr_project_unit(&g_pr_orig, &g_pr_gpr,  PR_PROF_GPR,  &c_gpr);
        pr_project_unit(&g_pr_orig, &g_pr_wasm, PR_PROF_WASM, &c_wasm);
        pr_project_unit(&g_pr_orig, &g_pr_gpu,  PR_PROF_GPU,  &c_gpu);

        if (verify_smt) {
            uint32_t s1 = 0U, r1 = 0U, s2 = 0U, r2 = 0U, s3 = 0U, r3 = 0U;
            uint32_t p4 = 0U, s4 = 0U, r4 = 0U, p5 = 0U, s5 = 0U, r5 = 0U;
            (void)seed_smt_verify_egraph_equiv(&g_pr_orig, &g_pr_gpr,  &p_gpr,  &s1, &r1);
            (void)seed_smt_verify_egraph_equiv(&g_pr_orig, &g_pr_wasm, &p_wasm, &s2, &r2);
            (void)seed_smt_verify_egraph_equiv(&g_pr_orig, &g_pr_gpu,  &p_gpu,  &s3, &r3);
            (void)seed_smt_verify_egraph_equiv(&g_pr_gpr,  &g_pr_wasm, &p4,     &s4, &r4);
            (void)seed_smt_verify_egraph_equiv(&g_pr_wasm, &g_pr_gpu,  &p5,     &s5, &r5);
            if (r1 > 0U || r2 > 0U || r3 > 0U || r4 > 0U || r5 > 0U) {
                fprintf(stderr, "PROJECT_FAIL smt_refuted=%u/%u/%u/%u/%u\n", r1, r2, r3, r4, r5);
                return 2;
            }
        }
        if (out_path) {
            seed_buf_t ob;
            seed_buf_init(&ob, g_pr_out, sizeof(g_pr_out));
            if (!pr_emit_unit_seed(&g_pr_gpr, g_pr_src, slen, &ob)) {
                return 1;
            }
            FILE *ofp = fopen(out_path, "wb");
            if (!ofp) {
                return 1;
            }
            size_t w = fwrite(g_pr_out, 1U, ob.len, ofp);
            fclose(ofp);
            if (w != ob.len) {
                return 1;
            }
        }
        printf("PROJECT_OK profile=gpr cost=%llu smt_proved=%u\n",
               (unsigned long long)c_gpr, p_gpr);
        printf("PROJECT_OK profile=wasm cost=%llu smt_proved=%u\n",
               (unsigned long long)c_wasm, p_wasm);
        printf("PROJECT_OK profile=gpu cost=%llu smt_proved=%u\n",
               (unsigned long long)c_gpu, p_gpu);
        printf("PROJECT_OK profile=all cost=%llu/%llu/%llu smt_proved=%u\n",
               (unsigned long long)c_gpr, (unsigned long long)c_wasm,
               (unsigned long long)c_gpu, p_gpr + p_wasm + p_gpu);
        return 0;
    }

    uint64_t cost = UINT64_C(0);
    uint32_t proved = 0U, skipped = 0U, refuted = 0U;
    seed_unit_t *target = (prof == PR_PROF_GPR) ? &g_pr_gpr
                          : (prof == PR_PROF_WASM) ? &g_pr_wasm : &g_pr_gpu;
    pr_project_unit(&g_pr_orig, target, prof, &cost);

    if (verify_smt) {
        (void)seed_smt_verify_egraph_equiv(&g_pr_orig, target, &proved, &skipped, &refuted);
        if (refuted > 0U) {
            fprintf(stderr, "PROJECT_FAIL profile=%s smt_refuted=%u\n",
                    pr_profile_name(prof), refuted);
            return 2;
        }
    }

    seed_buf_t ob;
    seed_buf_init(&ob, g_pr_out, sizeof(g_pr_out));
    if (!pr_emit_unit_seed(target, g_pr_src, slen, &ob)) {
        return 1;
    }
    if (out_path) {
        FILE *ofp = fopen(out_path, "wb");
        if (!ofp) {
            return 1;
        }
        size_t w = fwrite(g_pr_out, 1U, ob.len, ofp);
        fclose(ofp);
        if (w != ob.len) {
            return 1;
        }
    } else {
        fputs(g_pr_out, stdout);
    }
    printf("PROJECT_OK profile=%s cost=%llu smt_proved=%u\n",
           pr_profile_name(prof), (unsigned long long)cost, proved);
    return 0;
}
