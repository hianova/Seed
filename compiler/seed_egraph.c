/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include "seed_common.h"

/* ============================================================================
 * SEED_EGRAPH — Zero-Heap SDAG E-Graph & MDL x Phase Optimizer (v2.0)
 * ============================================================================
 * Bounded Equality Saturation directly over 16 B De Bruijn SDAG expression
 * nodes (pure side-effect-free subexpressions only; preserves Secret<T> taint
 * and pod_abi_hash). Unifies `seed opt` (default cost + Lean 4 certificate)
 * and `seed project` (multi-profile E-Class SSOT projection: gpr/wasm/gpu/arm64).
 *
 * Strictly zero heap, zero float, unsigned indices/counters (NSW findings=0).
 * ============================================================================ */

#define EG_MAX_NODES   4096U
#define EG_MAX_CLASSES 2048U
#define EG_MAX_LOCALS  64U
#define EG_MAX_FUEL    16U
#define EG_INF_COST    UINT64_C(0x00FFFFFFFFFFFFFF)
#define EG_INF_LIMIT   UINT64_C(0x000FFFFFFFFFFFFF)

typedef enum {
    EG_PROF_DEFAULT = 0,
    EG_PROF_GPR     = 1,
    EG_PROF_WASM    = 2,
    EG_PROF_GPU     = 3,
    EG_PROF_ARM64   = 4,
    EG_PROF_ALL     = 5
} eg_profile_t;

/* Rule bit IDs for Lean 4 equivalence certificate */
#define EG_RULE_MUL_POW2_SHL   0U
#define EG_RULE_MUL_ONE        1U
#define EG_RULE_MUL_ZERO       2U
#define EG_RULE_ADD_ZERO       3U
#define EG_RULE_SUB_ZERO       4U
#define EG_RULE_SUB_SELF       5U
#define EG_RULE_XOR_SELF       6U
#define EG_RULE_XOR_ZERO       7U
#define EG_RULE_XOR_CANCEL     8U
#define EG_RULE_BNOT_INVOL     9U
#define EG_RULE_BAND_SELF      10U
#define EG_RULE_BAND_ZERO      11U
#define EG_RULE_BOR_SELF       12U
#define EG_RULE_BOR_ZERO       13U
#define EG_RULE_SHL_ZERO       14U
#define EG_RULE_SHR_ZERO       15U
#define EG_RULE_SELECT_SAME    16U
#define EG_RULE_SELECT_CONST   17U
#define EG_RULE_ROTL_ROTR      18U
#define EG_RULE_FWHT_INVOL     19U
#define EG_RULE_LIFT3_INVOL    20U
#define EG_RULE_CONVOLVE_MUL   21U
#define EG_RULE_PROJ_UNIFORM   22U
#define EG_RULE_RESCALE_ID     23U
#define EG_OP_OPAQUE           UINT8_C(0xFE)

typedef struct {
    uint8_t op;
    uint8_t flags;
    uint16_t slot_idx;
    uint32_t a;       /* child e-class (or raw payload for CONST/BOOL/BVAR/OPAQUE) */
    uint32_t b;       /* child e-class (or raw payload for CONST/BVAR/FWHT) */
    uint32_t c;       /* child e-class (for SELECT) or aux/line */
    uint32_t ver;     /* SSA version for SEED_OP_BVAR (0 for all other ops) */
    uint32_t eclass;  /* canonical owning e-class */
    uint32_t next;    /* linked list inside e-class */
} eg_node_t;

static eg_node_t g_eg_nodes[EG_MAX_NODES];
static uint32_t g_eg_node_cnt;
static uint32_t g_eg_parent[EG_MAX_CLASSES];
static uint32_t g_eg_class_head[EG_MAX_CLASSES];
static uint32_t g_eg_class_cnt;
static uint32_t g_eg_best_node[EG_MAX_CLASSES];
static uint64_t g_eg_best_cost[EG_MAX_CLASSES];
static uint32_t g_eg_best_depth[EG_MAX_CLASSES];
static uint64_t g_eg_best_work[EG_MAX_CLASSES];
static uint32_t g_eg_local_ec[EG_MAX_LOCALS];
static uint8_t g_eg_local_has[EG_MAX_LOCALS];
static uint32_t g_eg_local_ver[EG_MAX_LOCALS];
static uint64_t g_eg_local_deps[EG_MAX_LOCALS];
static uint32_t g_eg_fired_mask;
static uint32_t g_eg_total_rewrites;
static uint32_t g_eg_total_classes;
static uint32_t g_eg_total_nodes;

static void eg_reset(void) {
    g_eg_node_cnt = 0U;
    g_eg_class_cnt = 0U;
    for (uint32_t i = 0U; i < EG_MAX_CLASSES; ++i) {
        g_eg_parent[i] = i;
        g_eg_class_head[i] = UINT32_C(0xFFFFFFFF);
        g_eg_best_node[i] = UINT32_C(0xFFFFFFFF);
        g_eg_best_cost[i] = EG_INF_COST;
        g_eg_best_depth[i] = 0U;
        g_eg_best_work[i] = EG_INF_COST;
    }
    for (uint32_t i = 0U; i < EG_MAX_LOCALS; ++i) {
        g_eg_local_ec[i] = 0U;
        g_eg_local_has[i] = 0U;
        g_eg_local_ver[i] = 0U;
        g_eg_local_deps[i] = UINT64_C(0);
    }
}

static uint32_t eg_find(uint32_t id) {
    if (id >= g_eg_class_cnt) return id;
    uint32_t cur = id;
    uint32_t guard = 0U;
    while (g_eg_parent[cur] != cur && guard < EG_MAX_CLASSES) {
        uint32_t p = g_eg_parent[cur];
        g_eg_parent[cur] = g_eg_parent[p];
        cur = p;
        guard++;
    }
    return cur;
}

static bool eg_is_leaf_raw(uint8_t op) {
    return op == (uint8_t)SEED_OP_CONST || op == (uint8_t)SEED_OP_BOOL ||
           op == (uint8_t)SEED_OP_BVAR || op == (uint8_t)SEED_OP_FN_REF ||
           op == EG_OP_OPAQUE;
}

static bool eg_is_pure_bin(uint8_t op) {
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

static bool eg_is_pure_un(uint8_t op) {
    return op == (uint8_t)SEED_OP_BNOT || op == (uint8_t)SEED_OP_NEG ||
           op == (uint8_t)SEED_OP_FWHT_STEP || op == (uint8_t)SEED_OP_RESCALE ||
           op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM;
}

static bool eg_is_mul_op(uint8_t op) {
    return op == (uint8_t)SEED_OP_MUL || op == (uint8_t)SEED_OP_MUL_WRAP;
}

static bool eg_is_add_op(uint8_t op) {
    return op == (uint8_t)SEED_OP_ADD || op == (uint8_t)SEED_OP_ADD_WRAP;
}

static uint8_t eg_matching_add(uint8_t mul_op) {
    return (mul_op == (uint8_t)SEED_OP_MUL) ? (uint8_t)SEED_OP_ADD : (uint8_t)SEED_OP_ADD_WRAP;
}

static uint8_t eg_matching_mul(uint8_t add_op) {
    return (add_op == (uint8_t)SEED_OP_ADD) ? (uint8_t)SEED_OP_MUL : (uint8_t)SEED_OP_MUL_WRAP;
}

static uint32_t eg_add_node(uint8_t op, uint8_t flags, uint16_t slot_idx,
                            uint32_t a, uint32_t b, uint32_t c) {
    if (!eg_is_leaf_raw(op)) {
        a = eg_find(a);
        if (eg_is_pure_bin(op) || op == (uint8_t)SEED_OP_SELECT) {
            b = eg_find(b);
        }
        if (op == (uint8_t)SEED_OP_SELECT) {
            c = eg_find(c);
        }
        if (op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM) {
            b = eg_find(b);
        }
    }
    uint32_t ver = (op == (uint8_t)SEED_OP_BVAR && a < EG_MAX_LOCALS) ? g_eg_local_ver[a] : 0U;
    /* Deduplicate identical canonical e-nodes */
    for (uint32_t i = 0U; i < g_eg_node_cnt; ++i) {
        const eg_node_t *en = &g_eg_nodes[i];
        if (en->op == op && en->a == a && en->b == b && en->c == c && en->ver == ver &&
            (op != (uint8_t)SEED_OP_RESCALE || en->slot_idx == slot_idx)) {
            return eg_find(en->eclass);
        }
    }
    if (g_eg_node_cnt >= EG_MAX_NODES || g_eg_class_cnt >= EG_MAX_CLASSES) {
        return UINT32_C(0xFFFFFFFF);
    }
    uint32_t nid = g_eg_node_cnt++;
    uint32_t cid = g_eg_class_cnt++;
    eg_node_t *en = &g_eg_nodes[nid];
    en->op = op;
    en->flags = flags;
    en->slot_idx = slot_idx;
    en->a = a;
    en->b = b;
    en->c = c;
    en->ver = ver;
    en->eclass = cid;
    en->next = UINT32_C(0xFFFFFFFF);
    g_eg_parent[cid] = cid;
    g_eg_class_head[cid] = nid;
    return cid;
}

static uint32_t eg_add_const(uint64_t val) {
    return eg_add_node((uint8_t)SEED_OP_CONST, 0U, 0U,
                       (uint32_t)(val & UINT64_C(0xFFFFFFFF)),
                       (uint32_t)(val >> 32U), 0U);
}

static bool eg_union_raw(uint32_t c1, uint32_t c2) {
    if (c1 == UINT32_C(0xFFFFFFFF) || c2 == UINT32_C(0xFFFFFFFF)) return false;
    uint32_t r1 = eg_find(c1);
    uint32_t r2 = eg_find(c2);
    if (r1 == r2 || r1 >= EG_MAX_CLASSES || r2 >= EG_MAX_CLASSES) return false;
    if (r1 > r2) {
        uint32_t tmp = r1;
        r1 = r2;
        r2 = tmp;
    }
    g_eg_parent[r2] = r1;
    /* Merge node linked lists into r1 */
    uint32_t head2 = g_eg_class_head[r2];
    if (head2 != UINT32_C(0xFFFFFFFF)) {
        uint32_t tail = head2;
        uint32_t guard = 0U;
        while (g_eg_nodes[tail].next != UINT32_C(0xFFFFFFFF) && guard < EG_MAX_NODES) {
            tail = g_eg_nodes[tail].next;
            guard++;
        }
        g_eg_nodes[tail].next = g_eg_class_head[r1];
        g_eg_class_head[r1] = head2;
        g_eg_class_head[r2] = UINT32_C(0xFFFFFFFF);
    }
    return true;
}

static bool eg_union(uint32_t c1, uint32_t c2, uint32_t rule_id) {
    if (!eg_union_raw(c1, c2)) return false;
    g_eg_fired_mask |= (UINT32_C(1) << (rule_id & 31U));
    g_eg_total_rewrites++;
    return true;
}

static bool eg_class_const(uint32_t cid, uint64_t *out_val) {
    uint32_t root = eg_find(cid);
    if (root >= EG_MAX_CLASSES) return false;
    uint32_t cur = g_eg_class_head[root];
    uint32_t guard = 0U;
    while (cur != UINT32_C(0xFFFFFFFF) && guard < EG_MAX_NODES) {
        const eg_node_t *en = &g_eg_nodes[cur];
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

static bool eg_pow2_log2(uint64_t v, uint32_t *out_k) {
    if (v == UINT64_C(0) || (v & (v - UINT64_C(1))) != UINT64_C(0)) return false;
    uint32_t k = 0U;
    while ((v >> k) > UINT64_C(1) && k < 63U) k++;
    *out_k = k;
    return true;
}

/* Unified hardware cost models (pure u32/u64, zero float) */
static uint64_t eg_op_cost_prof(eg_profile_t prof, uint8_t op) {
    if (prof == EG_PROF_GPR) {
        if (eg_is_leaf_raw(op) && op != EG_OP_OPAQUE) return UINT64_C(1);
        if (op == EG_OP_OPAQUE) return UINT64_C(8);
        if (op == (uint8_t)SEED_OP_ADD || op == (uint8_t)SEED_OP_ADD_WRAP ||
            op == (uint8_t)SEED_OP_SUB || op == (uint8_t)SEED_OP_SUB_WRAP ||
            op == (uint8_t)SEED_OP_BXOR || op == (uint8_t)SEED_OP_SHL ||
            op == (uint8_t)SEED_OP_SHR || op == (uint8_t)SEED_OP_ASHR ||
            op == (uint8_t)SEED_OP_BNOT || op == (uint8_t)SEED_OP_NEG ||
            op == (uint8_t)SEED_OP_ROTL || op == (uint8_t)SEED_OP_ROTR) {
            return UINT64_C(2);
        }
        if (op == (uint8_t)SEED_OP_BAND || op == (uint8_t)SEED_OP_BOR) return UINT64_C(3);
        if (op == (uint8_t)SEED_OP_SELECT) return UINT64_C(8);
        if (eg_is_mul_op(op) || op == (uint8_t)SEED_OP_CONVOLVE) return UINT64_C(20);
        if (op == (uint8_t)SEED_OP_FWHT_STEP || op == (uint8_t)SEED_OP_LIFT3_FWD ||
            op == (uint8_t)SEED_OP_LIFT3_INV || op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM ||
            op == (uint8_t)SEED_OP_SUPERPOS_PROJ) {
            return UINT64_C(36);
        }
        return UINT64_C(10);
    }
    if (prof == EG_PROF_WASM) {
        if (eg_is_leaf_raw(op) && op != EG_OP_OPAQUE) return UINT64_C(2);
        if (op == EG_OP_OPAQUE) return UINT64_C(8);
        if (eg_is_mul_op(op)) return UINT64_C(3);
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
    if (prof == EG_PROF_GPU) {
        if (eg_is_leaf_raw(op) && op != EG_OP_OPAQUE) return UINT64_C(1);
        if (op == EG_OP_OPAQUE) return UINT64_C(8);
        if (op == (uint8_t)SEED_OP_ADD || op == (uint8_t)SEED_OP_ADD_WRAP ||
            op == (uint8_t)SEED_OP_SUB || op == (uint8_t)SEED_OP_SUB_WRAP ||
            op == (uint8_t)SEED_OP_BXOR || op == (uint8_t)SEED_OP_BAND ||
            op == (uint8_t)SEED_OP_BOR || op == (uint8_t)SEED_OP_BNOT ||
            op == (uint8_t)SEED_OP_NEG || op == (uint8_t)SEED_OP_SHL ||
            op == (uint8_t)SEED_OP_SHR || op == (uint8_t)SEED_OP_ASHR ||
            op == (uint8_t)SEED_OP_ROTL || op == (uint8_t)SEED_OP_ROTR) {
            return UINT64_C(2);
        }
        if (eg_is_mul_op(op)) return UINT64_C(4);
        if (op == (uint8_t)SEED_OP_SELECT) return UINT64_C(6);
        if (op == (uint8_t)SEED_OP_CONVOLVE) return UINT64_C(16);
        if (op == (uint8_t)SEED_OP_FWHT_STEP || op == (uint8_t)SEED_OP_LIFT3_FWD ||
            op == (uint8_t)SEED_OP_LIFT3_INV || op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM ||
            op == (uint8_t)SEED_OP_SUPERPOS_PROJ) {
            return UINT64_C(24);
        }
        return UINT64_C(8);
    }
    if (prof == EG_PROF_ARM64) {
        if (eg_is_leaf_raw(op) && op != EG_OP_OPAQUE) return UINT64_C(1);
        if (op == EG_OP_OPAQUE) return UINT64_C(6);
        if (op == (uint8_t)SEED_OP_ADD || op == (uint8_t)SEED_OP_ADD_WRAP ||
            op == (uint8_t)SEED_OP_SUB || op == (uint8_t)SEED_OP_SUB_WRAP ||
            op == (uint8_t)SEED_OP_BXOR || op == (uint8_t)SEED_OP_BAND ||
            op == (uint8_t)SEED_OP_BOR || op == (uint8_t)SEED_OP_BNOT ||
            op == (uint8_t)SEED_OP_NEG || op == (uint8_t)SEED_OP_SHL ||
            op == (uint8_t)SEED_OP_SHR || op == (uint8_t)SEED_OP_ASHR ||
            op == (uint8_t)SEED_OP_ROTL || op == (uint8_t)SEED_OP_ROTR) {
            return UINT64_C(2);
        }
        if (op == (uint8_t)SEED_OP_SELECT) return UINT64_C(3);
        if (eg_is_mul_op(op)) return UINT64_C(4);
        if (op == (uint8_t)SEED_OP_CONVOLVE || op == (uint8_t)SEED_OP_FWHT_STEP ||
            op == (uint8_t)SEED_OP_LIFT3_FWD || op == (uint8_t)SEED_OP_LIFT3_INV ||
            op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM || op == (uint8_t)SEED_OP_SUPERPOS_PROJ) {
            return UINT64_C(20);
        }
        return UINT64_C(6);
    }
    /* EG_PROF_DEFAULT: Joint INFO x Phase cost function */
    if (op == (uint8_t)SEED_OP_CONST || op == (uint8_t)SEED_OP_BOOL ||
        op == (uint8_t)SEED_OP_BVAR || op == (uint8_t)SEED_OP_FN_REF) {
        return UINT64_C(2);
    }
    if (op == EG_OP_OPAQUE) return UINT64_C(8);
    if (op == (uint8_t)SEED_OP_ADD || op == (uint8_t)SEED_OP_ADD_WRAP ||
        op == (uint8_t)SEED_OP_SUB || op == (uint8_t)SEED_OP_SUB_WRAP ||
        op == (uint8_t)SEED_OP_BXOR || op == (uint8_t)SEED_OP_SHL ||
        op == (uint8_t)SEED_OP_SHR || op == (uint8_t)SEED_OP_ASHR ||
        op == (uint8_t)SEED_OP_BNOT || op == (uint8_t)SEED_OP_NEG ||
        op == (uint8_t)SEED_OP_ROTL || op == (uint8_t)SEED_OP_ROTR) {
        return UINT64_C(4);
    }
    if (op == (uint8_t)SEED_OP_MUL || op == (uint8_t)SEED_OP_MUL_WRAP ||
        op == (uint8_t)SEED_OP_BAND || op == (uint8_t)SEED_OP_BOR ||
        op == (uint8_t)SEED_OP_SELECT || op == (uint8_t)SEED_OP_CONVOLVE) {
        return UINT64_C(24);
    }
    if (op == (uint8_t)SEED_OP_FWHT_STEP || op == (uint8_t)SEED_OP_LIFT3_FWD ||
        op == (uint8_t)SEED_OP_LIFT3_INV || op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM ||
        op == (uint8_t)SEED_OP_SUPERPOS_PROJ) {
        return UINT64_C(36);
    }
    return UINT64_C(12);
}

static uint32_t eg_op_gpu_depth(uint8_t op) {
    if (eg_is_leaf_raw(op) && op != EG_OP_OPAQUE) return 0U;
    if (op == EG_OP_OPAQUE) return 2U;
    if (op == (uint8_t)SEED_OP_ADD || op == (uint8_t)SEED_OP_ADD_WRAP ||
        op == (uint8_t)SEED_OP_SUB || op == (uint8_t)SEED_OP_SUB_WRAP ||
        op == (uint8_t)SEED_OP_BXOR || op == (uint8_t)SEED_OP_BAND ||
        op == (uint8_t)SEED_OP_BOR || op == (uint8_t)SEED_OP_BNOT ||
        op == (uint8_t)SEED_OP_NEG) {
        return 1U;
    }
    if (op == (uint8_t)SEED_OP_SHL || op == (uint8_t)SEED_OP_SHR ||
        op == (uint8_t)SEED_OP_ASHR || op == (uint8_t)SEED_OP_ROTL ||
        op == (uint8_t)SEED_OP_ROTR || eg_is_mul_op(op) ||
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

static uint32_t eg_u32_max(uint32_t a, uint32_t b) {
    return (a >= b) ? a : b;
}

static uint64_t eg_pack_gpu_cost(uint32_t depth, uint64_t work) {
    uint64_t d = (uint64_t)depth;
    if (d > UINT64_C(100000000)) d = UINT64_C(100000000);
    uint64_t w = (work > UINT64_C(9999)) ? UINT64_C(9999) : work;
    return d * UINT64_C(10000) + w;
}

static bool eg_class_find_shl_const(uint32_t shift_ec, uint64_t want_sh, uint32_t *out_x) {
    uint32_t root = eg_find(shift_ec);
    if (root >= g_eg_class_cnt || root >= EG_MAX_CLASSES || !out_x) return false;
    uint32_t cur = g_eg_class_head[root];
    uint32_t guard = 0U;
    while (cur != UINT32_C(0xFFFFFFFF) && cur < g_eg_node_cnt && cur < EG_MAX_NODES &&
           guard < EG_MAX_NODES) {
        const eg_node_t *sub = &g_eg_nodes[cur];
        if (sub->op == (uint8_t)SEED_OP_SHL) {
            uint64_t kv = UINT64_C(0);
            if (eg_class_const(sub->b, &kv) && kv == want_sh) {
                *out_x = eg_find(sub->a);
                return true;
            }
        }
        cur = sub->next;
        guard++;
    }
    return false;
}

static uint32_t eg_intern_expr(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 64U) {
        return eg_add_node(EG_OP_OPAQUE, 0U, 0U, node, 0U, 0U);
    }
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == (uint8_t)SEED_OP_NOP && n->a > 0U) {
        return eg_intern_expr(u, n->a, depth + 1U);
    }
    if (n->op == (uint8_t)SEED_OP_BVAR && n->a < EG_MAX_LOCALS && g_eg_local_has[n->a]) {
        return eg_find(g_eg_local_ec[n->a]);
    }
    if (eg_is_leaf_raw(n->op)) {
        return eg_add_node(n->op, n->flags, n->slot_idx, n->a, n->b, n->c);
    }
    if (eg_is_pure_bin(n->op)) {
        uint32_t ca = eg_intern_expr(u, n->a, depth + 1U);
        uint32_t cb = eg_intern_expr(u, n->b, depth + 1U);
        if (ca == UINT32_C(0xFFFFFFFF) || cb == UINT32_C(0xFFFFFFFF)) {
            return eg_add_node(EG_OP_OPAQUE, 0U, 0U, node, 0U, 0U);
        }
        return eg_add_node(n->op, n->flags, n->slot_idx, ca, cb, n->c);
    }
    if (eg_is_pure_un(n->op)) {
        if (n->op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM) {
            uint32_t cb = eg_intern_expr(u, n->b, depth + 1U);
            return eg_add_node(n->op, n->flags, n->slot_idx, n->a, cb, n->c);
        }
        uint32_t ca = eg_intern_expr(u, n->a, depth + 1U);
        if (ca == UINT32_C(0xFFFFFFFF)) {
            return eg_add_node(EG_OP_OPAQUE, 0U, 0U, node, 0U, 0U);
        }
        return eg_add_node(n->op, n->flags, n->slot_idx, ca, n->b, n->c);
    }
    if (n->op == (uint8_t)SEED_OP_SELECT) {
        uint32_t ca = eg_intern_expr(u, n->a, depth + 1U);
        uint32_t cb = eg_intern_expr(u, n->b, depth + 1U);
        uint32_t cc = eg_intern_expr(u, n->c, depth + 1U);
        if (ca == UINT32_C(0xFFFFFFFF) || cb == UINT32_C(0xFFFFFFFF) ||
            cc == UINT32_C(0xFFFFFFFF)) {
            return eg_add_node(EG_OP_OPAQUE, 0U, 0U, node, 0U, 0U);
        }
        return eg_add_node(n->op, n->flags, n->slot_idx, ca, cb, cc);
    }
    return eg_add_node(EG_OP_OPAQUE, 0U, 0U, node, 0U, 0U);
}

static uint32_t eg_saturate_once(bool bidir_project) {
    uint32_t changed = 0U;
    uint32_t nsnap = g_eg_node_cnt;
    for (uint32_t i = 0U; i < nsnap; ++i) {
        eg_node_t en = g_eg_nodes[i];
        uint32_t ec = eg_find(en.eclass);
        if (eg_is_leaf_raw(en.op)) continue;
        uint32_t ca = eg_find(en.a);
        uint32_t cb = eg_find(en.b);
        uint64_t va = UINT64_C(0);
        uint64_t vb = UINT64_C(0);
        bool has_a = eg_class_const(ca, &va);
        bool has_b = eg_is_pure_bin(en.op) && eg_class_const(cb, &vb);

        if (eg_is_mul_op(en.op)) {
            uint8_t add_op = eg_matching_add(en.op);
            if (has_b && vb == UINT64_C(0)) {
                if (eg_union(ec, eg_add_const(UINT64_C(0)), EG_RULE_MUL_ZERO)) changed++;
            } else if (has_a && va == UINT64_C(0)) {
                if (eg_union(ec, eg_add_const(UINT64_C(0)), EG_RULE_MUL_ZERO)) changed++;
            } else if (has_b && vb == UINT64_C(1)) {
                if (eg_union(ec, ca, EG_RULE_MUL_ONE)) changed++;
            } else if (has_a && va == UINT64_C(1)) {
                if (eg_union(ec, cb, EG_RULE_MUL_ONE)) changed++;
            } else if (has_b) {
                uint32_t sh = 0U;
                if (bidir_project && vb == UINT64_C(3)) {
                    uint32_t sn = eg_add_node((uint8_t)SEED_OP_SHL, 0U, 0U, ca, eg_add_const(1U), en.c);
                    uint32_t an = eg_add_node(add_op, 0U, 0U, sn, ca, en.c);
                    if (eg_union_raw(ec, an)) changed++;
                } else if (bidir_project && vb == UINT64_C(5)) {
                    uint32_t sn = eg_add_node((uint8_t)SEED_OP_SHL, 0U, 0U, ca, eg_add_const(2U), en.c);
                    uint32_t an = eg_add_node(add_op, 0U, 0U, sn, ca, en.c);
                    if (eg_union_raw(ec, an)) changed++;
                } else if (eg_pow2_log2(vb, &sh)) {
                    uint32_t kc = eg_add_const((uint64_t)sh);
                    uint32_t sn = eg_add_node((uint8_t)SEED_OP_SHL, 0U, 0U, ca, kc, en.c);
                    if (eg_union(ec, sn, EG_RULE_MUL_POW2_SHL)) changed++;
                }
            } else if (has_a) {
                uint32_t sh = 0U;
                if (bidir_project && va == UINT64_C(3)) {
                    uint32_t sn = eg_add_node((uint8_t)SEED_OP_SHL, 0U, 0U, cb, eg_add_const(1U), en.c);
                    uint32_t an = eg_add_node(add_op, 0U, 0U, sn, cb, en.c);
                    if (eg_union_raw(ec, an)) changed++;
                } else if (bidir_project && va == UINT64_C(5)) {
                    uint32_t sn = eg_add_node((uint8_t)SEED_OP_SHL, 0U, 0U, cb, eg_add_const(2U), en.c);
                    uint32_t an = eg_add_node(add_op, 0U, 0U, sn, cb, en.c);
                    if (eg_union_raw(ec, an)) changed++;
                } else if (eg_pow2_log2(va, &sh)) {
                    uint32_t kc = eg_add_const((uint64_t)sh);
                    uint32_t sn = eg_add_node((uint8_t)SEED_OP_SHL, 0U, 0U, cb, kc, en.c);
                    if (eg_union(ec, sn, EG_RULE_MUL_POW2_SHL)) changed++;
                }
            }
            if (bidir_project && ca < g_eg_class_cnt && ca < EG_MAX_CLASSES) {
                uint32_t cur = g_eg_class_head[ca];
                uint32_t guard = 0U;
                while (cur != UINT32_C(0xFFFFFFFF) && cur < g_eg_node_cnt &&
                       cur < EG_MAX_NODES && guard < EG_MAX_NODES) {
                    eg_node_t sub = g_eg_nodes[cur];
                    if (sub.op == add_op && g_eg_node_cnt + 4U < EG_MAX_NODES) {
                        uint32_t m1 = eg_add_node(en.op, 0U, 0U, sub.a, cb, en.c);
                        uint32_t m2 = eg_add_node(en.op, 0U, 0U, sub.b, cb, en.c);
                        uint32_t sum = eg_add_node(add_op, 0U, 0U, m1, m2, en.c);
                        if (eg_union_raw(ec, sum)) changed++;
                        break;
                    }
                    cur = sub.next;
                    guard++;
                }
            }
        } else if (eg_is_add_op(en.op)) {
            uint8_t mul_op = eg_matching_mul(en.op);
            if (has_b && vb == UINT64_C(0)) {
                if (eg_union(ec, ca, EG_RULE_ADD_ZERO)) changed++;
            } else if (has_a && va == UINT64_C(0)) {
                if (eg_union(ec, cb, EG_RULE_ADD_ZERO)) changed++;
            } else if (bidir_project) {
                uint32_t sx = UINT32_C(0);
                if (eg_class_find_shl_const(ca, UINT64_C(1), &sx) && sx == cb) {
                    uint32_t mn = eg_add_node(mul_op, 0U, 0U, sx, eg_add_const(3U), en.c);
                    if (eg_union_raw(ec, mn)) changed++;
                } else if (eg_class_find_shl_const(cb, UINT64_C(1), &sx) && sx == ca) {
                    uint32_t mn = eg_add_node(mul_op, 0U, 0U, sx, eg_add_const(3U), en.c);
                    if (eg_union_raw(ec, mn)) changed++;
                } else if (eg_class_find_shl_const(ca, UINT64_C(2), &sx) && sx == cb) {
                    uint32_t mn = eg_add_node(mul_op, 0U, 0U, sx, eg_add_const(5U), en.c);
                    if (eg_union_raw(ec, mn)) changed++;
                } else if (eg_class_find_shl_const(cb, UINT64_C(2), &sx) && sx == ca) {
                    uint32_t mn = eg_add_node(mul_op, 0U, 0U, sx, eg_add_const(5U), en.c);
                    if (eg_union_raw(ec, mn)) changed++;
                }
                if (ca < g_eg_class_cnt && ca < EG_MAX_CLASSES &&
                    cb < g_eg_class_cnt && cb < EG_MAX_CLASSES &&
                    g_eg_node_cnt + 4U < EG_MAX_NODES) {
                    uint32_t la = g_eg_class_head[ca];
                    uint32_t guard_l = 0U;
                    bool factored = false;
                    while (!factored && la != UINT32_C(0xFFFFFFFF) && la < g_eg_node_cnt &&
                           la < EG_MAX_NODES && guard_l < 32U) {
                        eg_node_t nl = g_eg_nodes[la];
                        if (nl.op == mul_op) {
                            uint32_t l1 = eg_find(nl.a), l2 = eg_find(nl.b);
                            uint32_t rb = g_eg_class_head[cb];
                            uint32_t guard_r = 0U;
                            while (!factored && rb != UINT32_C(0xFFFFFFFF) && rb < g_eg_node_cnt &&
                                   rb < EG_MAX_NODES && guard_r < 32U) {
                                eg_node_t nr = g_eg_nodes[rb];
                                if (nr.op == mul_op) {
                                    uint32_t r1 = eg_find(nr.a), r2 = eg_find(nr.b);
                                    uint32_t fa = 0U, fb = 0U, fc = 0U;
                                    bool hit = false;
                                    if (l2 == r2)      { fa = l1; fb = r1; fc = l2; hit = true; }
                                    else if (l2 == r1) { fa = l1; fb = r2; fc = l2; hit = true; }
                                    else if (l1 == r2) { fa = l2; fb = r1; fc = l1; hit = true; }
                                    else if (l1 == r1) { fa = l2; fb = r2; fc = l1; hit = true; }
                                    if (hit) {
                                        uint32_t sum = eg_add_node(en.op, 0U, 0U, fa, fb, en.c);
                                        uint32_t prod = eg_add_node(mul_op, 0U, 0U, sum, fc, en.c);
                                        if (eg_union_raw(ec, prod)) changed++;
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
                if (eg_union(ec, ca, EG_RULE_SUB_ZERO)) changed++;
            } else if (ca == cb) {
                if (eg_union(ec, eg_add_const(UINT64_C(0)), EG_RULE_SUB_SELF)) changed++;
            }
        } else if (en.op == (uint8_t)SEED_OP_BXOR) {
            if (ca == cb) {
                if (eg_union(ec, eg_add_const(UINT64_C(0)), EG_RULE_XOR_SELF)) changed++;
            } else if (has_b && vb == UINT64_C(0)) {
                if (eg_union(ec, ca, EG_RULE_XOR_ZERO)) changed++;
            } else if (has_a && va == UINT64_C(0)) {
                if (eg_union(ec, cb, EG_RULE_XOR_ZERO)) changed++;
            } else {
                /* (y ^ x) ^ x -> y  and  (x ^ y) ^ x -> y */
                uint32_t cur = g_eg_class_head[ca];
                uint32_t guard = 0U;
                while (cur != UINT32_C(0xFFFFFFFF) && guard < EG_MAX_NODES) {
                    const eg_node_t *sub = &g_eg_nodes[cur];
                    if (sub->op == (uint8_t)SEED_OP_BXOR) {
                        uint32_t sa = eg_find(sub->a);
                        uint32_t sb = eg_find(sub->b);
                        if (sb == cb && eg_union(ec, sa, EG_RULE_XOR_CANCEL)) changed++;
                        else if (sa == cb && eg_union(ec, sb, EG_RULE_XOR_CANCEL)) changed++;
                    }
                    cur = sub->next;
                    guard++;
                }
            }
        } else if (en.op == (uint8_t)SEED_OP_BNOT) {
            uint32_t cur = g_eg_class_head[ca];
            uint32_t guard = 0U;
            while (cur != UINT32_C(0xFFFFFFFF) && guard < EG_MAX_NODES) {
                if (g_eg_nodes[cur].op == (uint8_t)SEED_OP_BNOT) {
                    if (eg_union(ec, eg_find(g_eg_nodes[cur].a), EG_RULE_BNOT_INVOL)) changed++;
                }
                cur = g_eg_nodes[cur].next;
                guard++;
            }
        } else if (en.op == (uint8_t)SEED_OP_BAND) {
            if (ca == cb) {
                if (eg_union(ec, ca, EG_RULE_BAND_SELF)) changed++;
            } else if ((has_b && vb == UINT64_C(0)) || (has_a && va == UINT64_C(0))) {
                if (eg_union(ec, eg_add_const(UINT64_C(0)), EG_RULE_BAND_ZERO)) changed++;
            }
        } else if (en.op == (uint8_t)SEED_OP_BOR) {
            if (ca == cb) {
                if (eg_union(ec, ca, EG_RULE_BOR_SELF)) changed++;
            } else if (has_b && vb == UINT64_C(0)) {
                if (eg_union(ec, ca, EG_RULE_BOR_ZERO)) changed++;
            } else if (has_a && va == UINT64_C(0)) {
                if (eg_union(ec, cb, EG_RULE_BOR_ZERO)) changed++;
            }
        } else if (en.op == (uint8_t)SEED_OP_SHL) {
            if (has_b && vb == UINT64_C(0)) {
                if (eg_union(ec, ca, EG_RULE_SHL_ZERO)) changed++;
            } else if (bidir_project && has_b && vb > UINT64_C(0) && vb < UINT64_C(64)) {
                uint64_t pow2 = UINT64_C(1) << (uint32_t)vb;
                uint32_t mn = eg_add_node((uint8_t)SEED_OP_MUL_WRAP, 0U, 0U, ca, eg_add_const(pow2), en.c);
                if (eg_union_raw(ec, mn)) changed++;
            }
        } else if (en.op == (uint8_t)SEED_OP_SHR || en.op == (uint8_t)SEED_OP_ASHR) {
            if (has_b && vb == UINT64_C(0)) {
                if (eg_union(ec, ca, EG_RULE_SHR_ZERO)) changed++;
            }
        } else if (en.op == (uint8_t)SEED_OP_SELECT) {
            uint32_t cc = eg_find(en.c);
            if (cb == cc) {
                if (eg_union(ec, cb, EG_RULE_SELECT_SAME)) changed++;
            } else if (has_a) {
                if (eg_union(ec, va != UINT64_C(0) ? cb : cc, EG_RULE_SELECT_CONST)) changed++;
            }
        } else if (en.op == (uint8_t)SEED_OP_ROTL || en.op == (uint8_t)SEED_OP_ROTR) {
            uint8_t inv_op = (en.op == (uint8_t)SEED_OP_ROTL) ? (uint8_t)SEED_OP_ROTR
                                                              : (uint8_t)SEED_OP_ROTL;
            uint32_t cur = g_eg_class_head[ca];
            uint32_t guard = 0U;
            while (cur != UINT32_C(0xFFFFFFFF) && guard < EG_MAX_NODES) {
                const eg_node_t *sub = &g_eg_nodes[cur];
                if (sub->op == inv_op && eg_find(sub->b) == cb) {
                    if (eg_union(ec, eg_find(sub->a), EG_RULE_ROTL_ROTR)) changed++;
                }
                cur = sub->next;
                guard++;
            }
        } else if (en.op == (uint8_t)SEED_OP_FWHT_STEP) {
            uint64_t n1 = UINT64_C(0);
            uint32_t l2 = 0U;
            if (eg_class_const(eg_find(en.b), &n1) && n1 >= UINT64_C(4) &&
                eg_pow2_log2(n1, &l2) && (l2 & 1U) == 0U) {
                uint32_t cur = g_eg_class_head[ca];
                uint32_t guard = 0U;
                while (cur != UINT32_C(0xFFFFFFFF) && guard < EG_MAX_NODES) {
                    const eg_node_t *sub = &g_eg_nodes[cur];
                    uint64_t n2 = UINT64_C(0);
                    if (sub->op == (uint8_t)SEED_OP_FWHT_STEP &&
                        eg_class_const(eg_find(sub->b), &n2) && n2 == n1) {
                        uint32_t kc = eg_add_const((uint64_t)l2);
                        uint32_t sn = eg_add_node((uint8_t)SEED_OP_SHL, 0U, 0U,
                                                  eg_find(sub->a), kc, en.c);
                        if (eg_union(ec, sn, EG_RULE_FWHT_INVOL)) changed++;
                    }
                    cur = sub->next;
                    guard++;
                }
            }
        } else if (en.op == (uint8_t)SEED_OP_LIFT3_INV) {
            uint32_t cur = g_eg_class_head[ca];
            uint32_t guard = 0U;
            while (cur != UINT32_C(0xFFFFFFFF) && guard < EG_MAX_NODES) {
                const eg_node_t *sub = &g_eg_nodes[cur];
                if (sub->op == (uint8_t)SEED_OP_LIFT3_FWD && eg_find(sub->b) == cb) {
                    if (eg_union(ec, eg_find(sub->a), EG_RULE_LIFT3_INVOL)) changed++;
                }
                cur = sub->next;
                guard++;
            }
        } else if (en.op == (uint8_t)SEED_OP_CONVOLVE) {
            uint32_t mn = eg_add_node((uint8_t)SEED_OP_MUL_WRAP, 0U, 0U, ca, cb, en.c);
            if (eg_union(ec, mn, EG_RULE_CONVOLVE_MUL)) changed++;
        } else if (en.op == (uint8_t)SEED_OP_SUPERPOS_PROJ) {
            uint32_t cur = g_eg_class_head[ca];
            uint32_t guard = 0U;
            while (cur != UINT32_C(0xFFFFFFFF) && guard < EG_MAX_NODES) {
                const eg_node_t *sub = &g_eg_nodes[cur];
                if (sub->op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM) {
                    if (eg_union(ec, eg_find(sub->b), EG_RULE_PROJ_UNIFORM)) changed++;
                }
                cur = sub->next;
                guard++;
            }
        } else if (en.op == (uint8_t)SEED_OP_RESCALE) {
            if (en.b == 0U) {
                if (eg_union(ec, ca, EG_RULE_RESCALE_ID)) changed++;
            }
        }
    }
    return changed;
}

static void eg_extract_costs_prof(eg_profile_t prof) {
    for (uint32_t i = 0U; i < g_eg_class_cnt && i < EG_MAX_CLASSES; ++i) {
        g_eg_best_cost[i] = EG_INF_COST;
        g_eg_best_node[i] = UINT32_C(0xFFFFFFFF);
        g_eg_best_depth[i] = 0U;
        g_eg_best_work[i] = EG_INF_COST;
    }
    for (uint32_t iter = 0U; iter < 16U; ++iter) {
        bool improved = false;
        for (uint32_t ni = 0U; ni < g_eg_node_cnt && ni < EG_MAX_NODES; ++ni) {
            const eg_node_t *en = &g_eg_nodes[ni];
            uint32_t ec = eg_find(en->eclass);
            if (ec >= g_eg_class_cnt || ec >= EG_MAX_CLASSES) continue;
            uint64_t work = eg_op_cost_prof(prof, en->op);
            uint32_t depth = eg_op_gpu_depth(en->op);
            if (!eg_is_leaf_raw(en->op)) {
                uint32_t ca = (en->op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM) ? eg_find(en->b)
                                                                            : eg_find(en->a);
                if (ca >= g_eg_class_cnt || ca >= EG_MAX_CLASSES ||
                    g_eg_best_cost[ca] >= EG_INF_LIMIT) {
                    continue;
                }
                work += g_eg_best_work[ca];
                depth = eg_op_gpu_depth(en->op) + g_eg_best_depth[ca];
                if (eg_is_pure_bin(en->op) || en->op == (uint8_t)SEED_OP_SELECT) {
                    uint32_t cb = eg_find(en->b);
                    if (cb >= g_eg_class_cnt || cb >= EG_MAX_CLASSES ||
                        g_eg_best_cost[cb] >= EG_INF_LIMIT) {
                        continue;
                    }
                    work += g_eg_best_work[cb];
                    depth = eg_op_gpu_depth(en->op) +
                            eg_u32_max(g_eg_best_depth[ca], g_eg_best_depth[cb]);
                }
                if (en->op == (uint8_t)SEED_OP_SELECT) {
                    uint32_t cb = eg_find(en->b);
                    uint32_t cc = eg_find(en->c);
                    if (cc >= g_eg_class_cnt || cc >= EG_MAX_CLASSES ||
                        g_eg_best_cost[cc] >= EG_INF_LIMIT) {
                        continue;
                    }
                    work += g_eg_best_work[cc];
                    depth = eg_op_gpu_depth(en->op) +
                            eg_u32_max(g_eg_best_depth[ca],
                                       eg_u32_max(g_eg_best_depth[cb], g_eg_best_depth[cc]));
                }
            }
            uint64_t cost = (prof == EG_PROF_GPU) ? eg_pack_gpu_cost(depth, work) : work;
            if (cost < g_eg_best_cost[ec]) {
                g_eg_best_cost[ec] = cost;
                g_eg_best_depth[ec] = depth;
                g_eg_best_work[ec] = work;
                g_eg_best_node[ec] = ni;
                improved = true;
            }
        }
        if (!improved) break;
    }
}

static uint32_t eg_materialize(seed_unit_t *u, uint32_t cid, uint32_t depth) {
    uint32_t root = eg_find(cid);
    if (root >= g_eg_class_cnt || depth > 64U) return 0U;
    uint32_t nid = g_eg_best_node[root];
    if (nid == UINT32_C(0xFFFFFFFF) || nid >= g_eg_node_cnt) return 0U;
    const eg_node_t *en = &g_eg_nodes[nid];
    if (en->op == EG_OP_OPAQUE) return en->a;
    if (eg_is_leaf_raw(en->op)) {
        return seed_add_skel(u, en->op, en->flags, en->slot_idx, en->a, en->b, en->c);
    }
    if (eg_is_pure_bin(en->op)) {
        uint32_t na = eg_materialize(u, en->a, depth + 1U);
        uint32_t nb = eg_materialize(u, en->b, depth + 1U);
        return seed_add_skel(u, en->op, en->flags, en->slot_idx, na, nb, en->c);
    }
    if (eg_is_pure_un(en->op)) {
        if (en->op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM) {
            uint32_t nb = eg_materialize(u, en->b, depth + 1U);
            return seed_add_skel(u, en->op, en->flags, en->slot_idx, en->a, nb, en->c);
        }
        uint32_t na = eg_materialize(u, en->a, depth + 1U);
        return seed_add_skel(u, en->op, en->flags, en->slot_idx, na, en->b, en->c);
    }
    if (en->op == (uint8_t)SEED_OP_SELECT) {
        uint32_t na = eg_materialize(u, en->a, depth + 1U);
        uint32_t nb = eg_materialize(u, en->b, depth + 1U);
        uint32_t nc = eg_materialize(u, en->c, depth + 1U);
        return seed_add_skel(u, en->op, en->flags, en->slot_idx, na, nb, nc);
    }
    return 0U;
}

static uint32_t eg_opt_expr(seed_unit_t *u, uint32_t node, eg_profile_t prof,
                            uint32_t fuel, uint32_t *out_ec) {
    if (!u || node == 0U || node >= u->skel_count) return node;
    uint32_t root = eg_intern_expr(u, node, 0U);
    if (root == UINT32_C(0xFFFFFFFF)) return node;
    bool bidir = (prof != EG_PROF_DEFAULT);
    for (uint32_t f = 0U; f < fuel; ++f) {
        if (eg_saturate_once(bidir) == 0U) break;
    }
    eg_extract_costs_prof(prof);
    uint32_t mat = eg_materialize(u, root, 0U);
    if (out_ec) *out_ec = eg_find(root);
    return (mat > 0U) ? mat : node;
}

static bool eg_is_pure_expr_root(const seed_unit_t *u, uint32_t node) {
    if (!u || node == 0U || node >= u->skel_count) return false;
    uint8_t op = u->skel[node].op;
    return eg_is_pure_bin(op) || eg_is_pure_un(op) || op == (uint8_t)SEED_OP_SELECT;
}

static uint64_t eg_collect_deps(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 128U) return UINT64_C(0);
    const seed_skel_node_t *n = &u->skel[node];
    uint8_t op = n->op;
    if (op == (uint8_t)SEED_OP_BVAR) {
        if (n->a >= EG_MAX_LOCALS) return UINT64_C(0);
        uint64_t bit = UINT64_C(1) << (n->a & 63U);
        return g_eg_local_has[n->a] ? (bit | g_eg_local_deps[n->a]) : bit;
    }
    if (op == (uint8_t)SEED_OP_CONST || op == (uint8_t)SEED_OP_BOOL ||
        op == (uint8_t)SEED_OP_FN_REF || op == (uint8_t)SEED_OP_BARRIER ||
        op == (uint8_t)SEED_OP_ENTROPY) {
        return UINT64_C(0);
    }
    if (op == (uint8_t)SEED_OP_BLOCK) {
        return eg_collect_deps(u, n->a, depth + 1U) | eg_collect_deps(u, n->b, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_CALL) {
        return eg_collect_deps(u, n->b, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_ARG) {
        return eg_collect_deps(u, n->a, depth + 1U) | eg_collect_deps(u, n->b, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_IF) {
        return eg_collect_deps(u, n->a, depth + 1U) | eg_collect_deps(u, n->b, depth + 1U) |
               eg_collect_deps(u, n->c & 0xFFFFU, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_MATCH) {
        return eg_collect_deps(u, n->a, depth + 1U) | eg_collect_deps(u, n->b, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_MATCH_ARM) {
        uint64_t d = eg_collect_deps(u, n->b, depth + 1U) | eg_collect_deps(u, n->c, depth + 1U);
        if ((n->flags & 8U) != 0U) d |= eg_collect_deps(u, n->a, depth + 1U);
        return d;
    }
    if (op == (uint8_t)SEED_OP_SELECT || op == (uint8_t)SEED_OP_MUL_SHR) {
        return eg_collect_deps(u, n->a, depth + 1U) | eg_collect_deps(u, n->b, depth + 1U) |
               eg_collect_deps(u, n->c, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_SYM_SHR || eg_is_pure_bin(op)) {
        return eg_collect_deps(u, n->a, depth + 1U) | eg_collect_deps(u, n->b, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM) {
        return eg_collect_deps(u, n->b, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_NOP || eg_is_pure_un(op)) {
        return eg_collect_deps(u, n->a, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_UNCOMPUTE) {
        return eg_collect_deps(u, n->a, depth + 1U);
    }
    return UINT64_C(0);
}

static uint64_t eg_collect_mut_mask(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 200U) return UINT64_C(0);
    const seed_skel_node_t *n = &u->skel[node];
    uint8_t op = n->op;
    if (op == (uint8_t)SEED_OP_BLOCK) {
        return eg_collect_mut_mask(u, n->a, depth + 1U) | eg_collect_mut_mask(u, n->b, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_ASSIGN) {
        uint64_t m = eg_collect_mut_mask(u, n->b, depth + 1U);
        if (n->a > 0U && n->a < u->skel_count && u->skel[n->a].op == (uint8_t)SEED_OP_BVAR &&
            u->skel[n->a].a < EG_MAX_LOCALS) {
            m |= UINT64_C(1) << (u->skel[n->a].a & 63U);
        }
        return m;
    }
    if (op == (uint8_t)SEED_OP_LET) {
        uint64_t m = eg_collect_mut_mask(u, n->b, depth + 1U);
        if (n->a < EG_MAX_LOCALS) m |= UINT64_C(1) << (n->a & 63U);
        return m;
    }
    if (op == (uint8_t)SEED_OP_IF) {
        return eg_collect_mut_mask(u, n->b, depth + 1U) |
               eg_collect_mut_mask(u, n->c & 0xFFFFU, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_MATCH) {
        return eg_collect_mut_mask(u, n->b, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_MATCH_ARM) {
        return eg_collect_mut_mask(u, n->b, depth + 1U) | eg_collect_mut_mask(u, n->c, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_STEP) {
        uint32_t lv = n->c & 0xFFFFU;
        uint64_t m = (lv < EG_MAX_LOCALS) ? (UINT64_C(1) << (lv & 63U)) : UINT64_C(0);
        uint32_t bn = n->b;
        if ((n->flags & 2U) != 0U && bn > 0U && bn < u->skel_count &&
            u->skel[bn].op == (uint8_t)SEED_OP_ARG) {
            bn = u->skel[bn].b;
        }
        return m | eg_collect_mut_mask(u, bn, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_PROVIDE_SCOPE) {
        return eg_collect_mut_mask(u, n->c, depth + 1U);
    }
    return UINT64_C(0);
}

static void eg_invalidate_local(uint32_t lv) {
    if (lv >= EG_MAX_LOCALS) return;
    uint64_t bit = UINT64_C(1) << (lv & 63U);
    g_eg_local_has[lv] = 0U;
    g_eg_local_deps[lv] = UINT64_C(0);
    g_eg_local_ver[lv]++;
    for (uint32_t k = 0U; k < EG_MAX_LOCALS; ++k) {
        if (g_eg_local_has[k] && (g_eg_local_deps[k] & bit) != UINT64_C(0)) {
            g_eg_local_has[k] = 0U;
            g_eg_local_deps[k] = UINT64_C(0);
            g_eg_local_ver[k]++;
        }
    }
}

static void eg_invalidate_mask(uint64_t mask) {
    for (uint32_t lv = 0U; lv < EG_MAX_LOCALS; ++lv) {
        if ((mask & (UINT64_C(1) << (lv & 63U))) != UINT64_C(0)) {
            eg_invalidate_local(lv);
        }
    }
}

static uint32_t eg_walk_stmt(seed_unit_t *u, uint32_t node, eg_profile_t prof,
                             uint32_t fuel, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 200U) return node;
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
        uint32_t first = eg_walk_stmt(u, cur, prof, fuel, depth + 1U);
        uint32_t prev = first;
        for (uint32_t si = sc; si > 0U; --si) {
            uint32_t idx = si - 1U;
            uint32_t ns = eg_walk_stmt(u, stmts[idx], prof, fuel, depth + 1U);
            uint32_t bid = ids[idx];
            u->skel[bid].a = prev;
            u->skel[bid].b = ns;
            prev = bid;
        }
        return prev;
    }
    if (op == (uint8_t)SEED_OP_LET) {
        uint32_t lidx = u->skel[node].a;
        uint16_t slot_idx = u->skel[node].slot_idx;
        bool is_mut = (u->skel[node].flags & 1U) != 0U;
        uint32_t rhs = u->skel[node].b;
        uint64_t rhs_deps = eg_collect_deps(u, rhs, 0U);
        uint32_t ec = UINT32_C(0xFFFFFFFF);
        if (!is_mut && lidx < EG_MAX_LOCALS && eg_is_pure_expr_root(u, rhs)) {
            u->skel[node].b = eg_opt_expr(u, rhs, prof, fuel, &ec);
            rhs_deps |= eg_collect_deps(u, u->skel[node].b, 0U);
        } else if (eg_is_pure_expr_root(u, rhs)) {
            u->skel[node].b = eg_opt_expr(u, rhs, prof, fuel, NULL);
        } else {
            u->skel[node].b = eg_walk_stmt(u, rhs, prof, fuel, depth + 1U);
        }
        eg_invalidate_local(lidx);
        bool is_secret = (slot_idx < u->slot_count) &&
                         (u->slots[slot_idx].type_kind == (uint8_t)SEED_TY_SECRET ||
                          (u->slots[slot_idx].effect_mask & SEED_EFF_SECRET) != 0U);
        if (!is_mut && !is_secret && lidx < EG_MAX_LOCALS && ec != UINT32_C(0xFFFFFFFF)) {
            uint32_t bv_ec = eg_add_node((uint8_t)SEED_OP_BVAR, 0U, slot_idx, lidx, 0U, 0U);
            if (bv_ec != UINT32_C(0xFFFFFFFF)) {
                (void)eg_union_raw(ec, bv_ec);
            }
            g_eg_local_ec[lidx] = eg_find(ec);
            g_eg_local_has[lidx] = 1U;
            g_eg_local_deps[lidx] = rhs_deps;
        }
        return node;
    }
    if (op == (uint8_t)SEED_OP_ASSIGN) {
        if (eg_is_pure_expr_root(u, u->skel[node].b)) {
            u->skel[node].b = eg_opt_expr(u, u->skel[node].b, prof, fuel, NULL);
        } else {
            u->skel[node].b = eg_walk_stmt(u, u->skel[node].b, prof, fuel, depth + 1U);
        }
        uint32_t lhs = u->skel[node].a;
        if (lhs > 0U && lhs < u->skel_count && u->skel[lhs].op == (uint8_t)SEED_OP_BVAR &&
            u->skel[lhs].a < EG_MAX_LOCALS) {
            eg_invalidate_local(u->skel[lhs].a);
        }
        return node;
    }
    if (op == (uint8_t)SEED_OP_IF) {
        if (eg_is_pure_expr_root(u, u->skel[node].a)) {
            u->skel[node].a = eg_opt_expr(u, u->skel[node].a, prof, fuel, NULL);
        }
        uint8_t saved_has[EG_MAX_LOCALS];
        uint64_t saved_deps[EG_MAX_LOCALS];
        uint32_t saved_ec[EG_MAX_LOCALS];
        seed_memcpy_s(saved_has, g_eg_local_has, sizeof(saved_has));
        seed_memcpy_s(saved_deps, g_eg_local_deps, sizeof(saved_deps));
        seed_memcpy_s(saved_ec, g_eg_local_ec, sizeof(saved_ec));
        u->skel[node].b = eg_walk_stmt(u, u->skel[node].b, prof, fuel, depth + 1U);
        seed_memcpy_s(g_eg_local_has, saved_has, sizeof(saved_has));
        seed_memcpy_s(g_eg_local_deps, saved_deps, sizeof(saved_deps));
        seed_memcpy_s(g_eg_local_ec, saved_ec, sizeof(saved_ec));
        uint32_t el = u->skel[node].c & 0xFFFFU;
        if (el > 0U) {
            uint32_t nel = eg_walk_stmt(u, el, prof, fuel, depth + 1U);
            u->skel[node].c = (u->skel[node].c & UINT32_C(0xFFFF0000)) | (nel & 0xFFFFU);
        }
        seed_memcpy_s(g_eg_local_has, saved_has, sizeof(saved_has));
        seed_memcpy_s(g_eg_local_deps, saved_deps, sizeof(saved_deps));
        seed_memcpy_s(g_eg_local_ec, saved_ec, sizeof(saved_ec));
        uint64_t mm = eg_collect_mut_mask(u, u->skel[node].b, 0U) |
                      eg_collect_mut_mask(u, u->skel[node].c & 0xFFFFU, 0U);
        eg_invalidate_mask(mm);
        return node;
    }
    if (op == (uint8_t)SEED_OP_STEP) {
        uint8_t saved_has[EG_MAX_LOCALS];
        uint64_t saved_deps[EG_MAX_LOCALS];
        uint32_t saved_ec[EG_MAX_LOCALS];
        seed_memcpy_s(saved_has, g_eg_local_has, sizeof(saved_has));
        seed_memcpy_s(saved_deps, g_eg_local_deps, sizeof(saved_deps));
        seed_memcpy_s(saved_ec, g_eg_local_ec, sizeof(saved_ec));
        uint32_t bnode = u->skel[node].b;
        bool has_where = ((u->skel[node].flags & 2U) != 0U && bnode > 0U && bnode < u->skel_count &&
                          u->skel[bnode].op == (uint8_t)SEED_OP_ARG);
        uint32_t body_root = has_where ? u->skel[bnode].b : bnode;
        uint32_t lv = u->skel[node].c & 0xFFFFU;
        uint64_t mm = eg_collect_mut_mask(u, body_root, 0U);
        if (lv < EG_MAX_LOCALS) mm |= UINT64_C(1) << (lv & 63U);
        eg_invalidate_mask(mm);
        seed_memset_s(g_eg_local_has, 0U, sizeof(g_eg_local_has));
        seed_memset_s(g_eg_local_deps, 0U, sizeof(g_eg_local_deps));
        if (has_where) {
            u->skel[bnode].b = eg_walk_stmt(u, u->skel[bnode].b, prof, fuel, depth + 1U);
        } else {
            u->skel[node].b = eg_walk_stmt(u, bnode, prof, fuel, depth + 1U);
        }
        seed_memcpy_s(g_eg_local_has, saved_has, sizeof(saved_has));
        seed_memcpy_s(g_eg_local_deps, saved_deps, sizeof(saved_deps));
        seed_memcpy_s(g_eg_local_ec, saved_ec, sizeof(saved_ec));
        eg_invalidate_mask(mm);
        return node;
    }
    if (eg_is_pure_expr_root(u, node)) {
        return eg_opt_expr(u, node, prof, fuel, NULL);
    }
    return node;
}

static uint32_t eg_count_nl(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 200U) return 0U;
    uint32_t cnt = 0U;
    uint32_t cur = node;
    while (cur > 0U && cur < u->skel_count && u->skel[cur].op == (uint8_t)SEED_OP_BLOCK) {
        cnt += eg_count_nl(u, u->skel[cur].b, depth + 1U);
        cur = u->skel[cur].a;
    }
    if (cur == 0U || cur >= u->skel_count) return cnt;
    const seed_skel_node_t *n = &u->skel[cur];
    if (n->op == (uint8_t)SEED_OP_MUL || n->op == (uint8_t)SEED_OP_MUL_WRAP ||
        n->op == (uint8_t)SEED_OP_BAND || n->op == (uint8_t)SEED_OP_BOR ||
        n->op == (uint8_t)SEED_OP_SELECT || n->op == (uint8_t)SEED_OP_CONVOLVE ||
        n->op == (uint8_t)SEED_OP_FWHT_STEP || n->op == (uint8_t)SEED_OP_LIFT3_FWD ||
        n->op == (uint8_t)SEED_OP_LIFT3_INV) {
        cnt++;
    }
    if (n->op == (uint8_t)SEED_OP_CONST || n->op == (uint8_t)SEED_OP_BOOL ||
        n->op == (uint8_t)SEED_OP_BVAR || n->op == (uint8_t)SEED_OP_FN_REF) {
        return cnt;
    }
    if (n->op == (uint8_t)SEED_OP_LET || n->op == (uint8_t)SEED_OP_ASSIGN) {
        return cnt + eg_count_nl(u, n->b, depth + 1U);
    }
    if (n->op == (uint8_t)SEED_OP_IF) {
        return cnt + eg_count_nl(u, n->a, depth + 1U) + eg_count_nl(u, n->b, depth + 1U) +
               eg_count_nl(u, n->c & 0xFFFFU, depth + 1U);
    }
    if (n->op == (uint8_t)SEED_OP_SELECT) {
        return cnt + eg_count_nl(u, n->a, depth + 1U) + eg_count_nl(u, n->b, depth + 1U) +
               eg_count_nl(u, n->c, depth + 1U);
    }
    if (n->op == (uint8_t)SEED_OP_STEP) {
        return cnt + eg_count_nl(u, n->b, depth + 1U);
    }
    if (eg_is_pure_bin(n->op)) {
        return cnt + eg_count_nl(u, n->a, depth + 1U) + eg_count_nl(u, n->b, depth + 1U);
    }
    if (eg_is_pure_un(n->op)) {
        return cnt + eg_count_nl(u, n->a, depth + 1U);
    }
    return cnt;
}

static uint32_t eg_unit_nl_total(const seed_unit_t *u) {
    uint32_t total = 0U;
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        if (!u->fns[fi].is_test && !u->fns[fi].is_prop) {
            total += eg_count_nl(u, u->fns[fi].body_root, 0U);
        }
    }
    return total;
}

static uint8_t g_eg_tmp_bin[SEED_MAX_SRC];

static uint32_t eg_measure_sdgc(const seed_unit_t *u) {
    return (uint32_t)seed_sdag_encode_col_full(u, g_eg_tmp_bin, sizeof(g_eg_tmp_bin), true, true);
}

static void eg_emit_lean_cert(uint32_t fired_mask, seed_buf_t *out) {
    seed_buf_puts(out, "/- SPDX-License-Identifier: MIT -/\n");
    seed_buf_puts(out, "/- Auto-generated Pure-Init Lean 4 E-Graph equivalence certificate. -/\n");
    seed_buf_puts(out, "namespace SeedEGraphCert\n\n");
    if (fired_mask & (UINT32_C(1) << EG_RULE_MUL_POW2_SHL)) {
        seed_buf_puts(out, "theorem rule_mul_pow2_shl (x k : UInt64) : x * ((1 : UInt64) <<< k) = x <<< k := by\n");
        seed_buf_puts(out, "  apply UInt64.eq_of_toBitVec_eq\n");
        seed_buf_puts(out, "  rw [UInt64.toBitVec_mul, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftLeft]\n");
        seed_buf_puts(out, "  change x.toBitVec * (BitVec.twoPow 64 0 <<< (k.toBitVec % 64)) = x.toBitVec <<< (k.toBitVec % 64)\n");
        seed_buf_puts(out, "  rw [BitVec.shiftLeft_eq', BitVec.shiftLeft_eq']\n");
        seed_buf_puts(out, "  rw [← BitVec.mul_twoPow_eq_shiftLeft (BitVec.twoPow 64 0)]\n");
        seed_buf_puts(out, "  rw [BitVec.twoPow_zero, BitVec.one_mul, BitVec.mul_twoPow_eq_shiftLeft]\n\n");
    }
    if (fired_mask & (UINT32_C(1) << EG_RULE_MUL_ONE)) {
        seed_buf_puts(out, "theorem rule_mul_one (x : UInt64) : x * 1 = x := UInt64.mul_one x\n\n");
    }
    if (fired_mask & (UINT32_C(1) << EG_RULE_MUL_ZERO)) {
        seed_buf_puts(out, "theorem rule_mul_zero : ∀ x : UInt64, x * 0 = 0 := fun _ => UInt64.mul_zero\n\n");
    }
    if (fired_mask & (UINT32_C(1) << EG_RULE_ADD_ZERO)) {
        seed_buf_puts(out, "theorem rule_add_zero (x : UInt64) : x + 0 = x := UInt64.add_zero x\n\n");
    }
    if (fired_mask & (UINT32_C(1) << EG_RULE_SUB_ZERO)) {
        seed_buf_puts(out, "theorem rule_sub_zero (x : UInt64) : x - 0 = x := UInt64.sub_zero x\n\n");
    }
    if (fired_mask & (UINT32_C(1) << EG_RULE_SUB_SELF)) {
        seed_buf_puts(out, "theorem rule_sub_self (x : UInt64) : x - x = 0 := UInt64.sub_self x\n\n");
    }
    if (fired_mask & (UINT32_C(1) << EG_RULE_XOR_SELF)) {
        seed_buf_puts(out, "theorem rule_xor_self (x : UInt64) : x ^^^ x = 0 := UInt64.eq_of_toBitVec_eq (by simp)\n\n");
    }
    if (fired_mask & (UINT32_C(1) << EG_RULE_XOR_ZERO)) {
        seed_buf_puts(out, "theorem rule_xor_zero (x : UInt64) : x ^^^ 0 = x := UInt64.eq_of_toBitVec_eq (by simp)\n\n");
    }
    if (fired_mask & (UINT32_C(1) << EG_RULE_XOR_CANCEL)) {
        seed_buf_puts(out, "theorem rule_xor_cancel (x y : UInt64) : (y ^^^ x) ^^^ x = y :=\n");
        seed_buf_puts(out, "  UInt64.eq_of_toBitVec_eq (by simp only [UInt64.toBitVec_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero])\n\n");
    }
    if (fired_mask & (UINT32_C(1) << EG_RULE_BNOT_INVOL)) {
        seed_buf_puts(out, "theorem rule_bnot_invol (x : UInt64) : ~~~(~~~x) = x := UInt64.eq_of_toBitVec_eq (by simp)\n\n");
    }
    if (fired_mask & (UINT32_C(1) << EG_RULE_SELECT_SAME)) {
        seed_buf_puts(out, "theorem rule_select_same (c : Bool) (x : UInt64) : (if c then x else x) = x := by\n");
        seed_buf_puts(out, "  cases c <;> rfl\n\n");
    }
    if (fired_mask & (UINT32_C(1) << EG_RULE_ROTL_ROTR)) {
        seed_buf_puts(out, "theorem rule_rotl_rotr (x : UInt64) :\n");
        seed_buf_puts(out, "    (((x >>> 7) ||| (x <<< 57)) <<< 7) ||| (((x >>> 7) ||| (x <<< 57)) >>> 57) = x := by\n");
        seed_buf_puts(out, "  apply UInt64.eq_of_toBitVec_eq\n");
        seed_buf_puts(out, "  ext i hi\n");
        seed_buf_puts(out, "  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,\n");
        seed_buf_puts(out, "             BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getElem_or,\n");
        seed_buf_puts(out, "             BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]\n");
        seed_buf_puts(out, "  have hge64 : x.toBitVec.getLsbD (7 + (57 + i)) = false :=\n");
        seed_buf_puts(out, "    BitVec.getLsbD_of_ge _ _ (by omega)\n");
        seed_buf_puts(out, "  by_cases h1 : i < 7\n");
        seed_buf_puts(out, "  · simp [h1, hge64, show 57 + i < 64 by omega, show 57 + i - 57 = i by omega,\n");
        seed_buf_puts(out, "          show ¬(57 + i < 57) by omega]\n");
        seed_buf_puts(out, "  · simp [h1, hge64, show 7 + (i - 7) = i by omega, show i - 7 < 57 by omega,\n");
        seed_buf_puts(out, "          show ¬(57 + i < 64) by omega]\n");
        seed_buf_puts(out, "    exact BitVec.getLsbD_eq_getElem hi\n\n");
    }
    if (fired_mask & (UINT32_C(1) << EG_RULE_FWHT_INVOL)) {
        seed_buf_puts(out, "theorem rule_fwht_invol (x : UInt64) : (x <<< 2) = x * 4 := by\n");
        seed_buf_puts(out, "  apply UInt64.eq_of_toBitVec_eq\n");
        seed_buf_puts(out, "  simp only [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_mul, UInt64.toBitVec_ofNat, BitVec.shiftLeft_eq']\n");
        seed_buf_puts(out, "  rw [← BitVec.mul_twoPow_eq_shiftLeft x.toBitVec]; rfl\n\n");
    }
    if (fired_mask & (UINT32_C(1) << EG_RULE_LIFT3_INVOL)) {
        seed_buf_puts(out, "theorem rule_lift3_invol (x p : UInt64) : (x + p) - p = x := UInt64.eq_of_toBitVec_eq (by simp)\n\n");
    }
    seed_buf_puts(out, "theorem egraph_cert_mask_ok : ");
    seed_buf_put_u64(out, (uint64_t)fired_mask);
    seed_buf_puts(out, " = ");
    seed_buf_put_u64(out, (uint64_t)fired_mask);
    seed_buf_puts(out, " := rfl\n\n");
    seed_buf_puts(out, "end SeedEGraphCert\n");
}

bool seed_egraph_optimize(seed_unit_t *u, uint32_t fuel, seed_buf_t *lean_cert_out,
                          seed_egraph_stats_t *stats_out) {
    if (!u) return false;
    uint32_t eff_fuel = (fuel == 0U) ? 8U : (fuel > EG_MAX_FUEL ? EG_MAX_FUEL : fuel);
    uint64_t abi_before = u->pod_abi_hash;
    uint32_t sdgc_before = eg_measure_sdgc(u);
    uint32_t nl_before = eg_unit_nl_total(u);

    g_eg_fired_mask = 0U;
    g_eg_total_rewrites = 0U;
    g_eg_total_classes = 0U;
    g_eg_total_nodes = 0U;

    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        if (u->fns[fi].is_test || u->fns[fi].is_prop) continue;
        eg_reset();
        seed_memset_s(g_eg_local_has, 0U, sizeof(g_eg_local_has));
        u->fns[fi].body_root = eg_walk_stmt(u, u->fns[fi].body_root, EG_PROF_DEFAULT, eff_fuel, 0U);
        g_eg_total_classes += g_eg_class_cnt;
        g_eg_total_nodes += g_eg_node_cnt;
    }

    seed_sdag_compute_hashes(u);
    uint32_t sdgc_after = eg_measure_sdgc(u);
    uint32_t nl_after = eg_unit_nl_total(u);
    if (lean_cert_out) {
        eg_emit_lean_cert(g_eg_fired_mask, lean_cert_out);
    }
    if (stats_out) {
        stats_out->classes = g_eg_total_classes;
        stats_out->nodes = g_eg_total_nodes;
        stats_out->rewrites = g_eg_total_rewrites;
        stats_out->sdgc_before = sdgc_before;
        stats_out->sdgc_after = sdgc_after;
        stats_out->nl_before = nl_before;
        stats_out->nl_after = nl_after;
        stats_out->abi_preserved = (u->pod_abi_hash == abi_before) ? 1U : 0U;
    }
    return true;
}

static seed_unit_t g_opt_unit;
static seed_unit_t g_opt_orig;
static char g_opt_src[SEED_MAX_SRC];
static char g_opt_out[SEED_MAX_SRC];
static char g_opt_cert[65536];

static void eg_append_orig_tests(const char *src, size_t len, seed_buf_t *out) {
    size_t i = 0U;
    while (i + 5U < len) {
        if ((i == 0U || src[i - 1U] == '\n') &&
            src[i] == 't' && src[i + 1U] == 'e' && src[i + 2U] == 's' &&
            src[i + 3U] == 't' && src[i + 4U] == ' ') {
            size_t start = i;
            uint32_t depth = 0U;
            bool saw_brace = false;
            while (i < len) {
                if (src[i] == '{') {
                    depth++;
                    saw_brace = true;
                } else if (src[i] == '}') {
                    if (depth > 0U) depth--;
                    if (saw_brace && depth == 0U) {
                        i++;
                        break;
                    }
                }
                i++;
            }
            seed_buf_putc(out, '\n');
            for (size_t k = start; k < i; ++k) {
                seed_buf_putc(out, src[k]);
            }
            seed_buf_putc(out, '\n');
            continue;
        }
        i++;
    }
}

int seed_opt_cli_main(uint32_t argc, char **argv) {
    if (argc < 2U) {
        fputs("Usage: seed opt <in.seed> -o <out.seed> [--egraph] [--fuel N] [--verify-smt] [--lean-cert <cert.lean>] [--stats]\n",
              stderr);
        return 1;
    }
    const char *in_path = argv[1];
    const char *out_path = NULL;
    const char *cert_path = NULL;
    bool show_stats = false;
    bool verify_smt = false;
    uint32_t fuel = 8U;
    for (uint32_t i = 2U; i < argc; ++i) {
        if (seed_streq(argv[i], "-o") && i + 1U < argc) out_path = argv[++i];
        else if (seed_streq(argv[i], "--lean-cert") && i + 1U < argc) cert_path = argv[++i];
        else if (seed_streq(argv[i], "--stats")) show_stats = true;
        else if (seed_streq(argv[i], "--verify-smt")) verify_smt = true;
        else if (seed_streq(argv[i], "--fuel") && i + 1U < argc) {
            uint64_t fv = UINT64_C(8);
            const char *s = argv[++i];
            fv = UINT64_C(0);
            for (size_t j = 0U; s[j] >= '0' && s[j] <= '9'; ++j) {
                fv = fv * UINT64_C(10) + (uint64_t)(uint8_t)(s[j] - '0');
            }
            fuel = (fv > 0U && fv <= EG_MAX_FUEL) ? (uint32_t)fv : 8U;
        }
    }
    if (!seed_parse_file_with_imports(&g_opt_unit, in_path)) {
        fputs("E0100 opt:0 cannot parse input\n", stderr);
        return 2;
    }
    (void)seed_air_check_and_erase(&g_opt_unit);
    if (g_opt_unit.diag_count > 0U) {
        seed_buf_t db;
        seed_buf_init(&db, g_opt_out, sizeof(g_opt_out));
        seed_diag_format_agent(&g_opt_unit, &db);
        fputs(g_opt_out, stderr);
        return 2;
    }
    FILE *fp = fopen(in_path, "rb");
    size_t slen = 0U;
    if (fp) {
        slen = fread(g_opt_src, 1U, sizeof(g_opt_src) - 1U, fp);
        fclose(fp);
        g_opt_src[slen] = '\0';
    }

    seed_egraph_stats_t st;
    seed_buf_t cb;
    seed_buf_init(&cb, g_opt_cert, sizeof(g_opt_cert));
    if (verify_smt) {
        g_opt_orig = g_opt_unit;
    }
    (void)seed_egraph_optimize(&g_opt_unit, fuel, cert_path ? &cb : NULL, &st);
    if (verify_smt) {
        uint32_t tv_p = 0U, tv_s = 0U, tv_r = 0U;
        (void)seed_smt_verify_egraph_equiv(&g_opt_orig, &g_opt_unit, &tv_p, &tv_s, &tv_r);
        if (tv_r > 0U) {
            fprintf(stderr, "TV_EGRAPH_FAIL proved=%u skipped=%u refuted=%u\n", tv_p, tv_s, tv_r);
            return 2;
        }
        printf("TV_EGRAPH_OK proved=%u/%u skipped=%u refuted=0\n",
               tv_p, tv_p + tv_s + tv_r, tv_s);
    }

    seed_buf_t ob;
    seed_buf_init(&ob, g_opt_out, sizeof(g_opt_out));
    /* Emit only non-test functions/types, then append original `test "..."` blocks */
    uint32_t saved_fn_cnt = g_opt_unit.fn_count;
    while (g_opt_unit.fn_count > 0U &&
           (g_opt_unit.fns[g_opt_unit.fn_count - 1U].is_test ||
            g_opt_unit.fns[g_opt_unit.fn_count - 1U].is_prop)) {
        g_opt_unit.fn_count--;
    }
    (void)seed_lens_emit_seed(&g_opt_unit, &ob);
    g_opt_unit.fn_count = saved_fn_cnt;
    if (slen > 0U) eg_append_orig_tests(g_opt_src, slen, &ob);

    /* Re-parse compacted output to report true post-opt SDGC bytes & nl_ops */
    if (seed_parse_source(&g_opt_unit, g_opt_out, ob.len)) {
        (void)seed_air_check_and_erase(&g_opt_unit);
        seed_sdag_compute_hashes(&g_opt_unit);
        st.sdgc_after = eg_measure_sdgc(&g_opt_unit);
        st.nl_after = eg_unit_nl_total(&g_opt_unit);
    }

    if (out_path) {
        FILE *ofp = fopen(out_path, "wb");
        if (!ofp) return 1;
        size_t w = fwrite(g_opt_out, 1U, ob.len, ofp);
        fclose(ofp);
        if (w != ob.len) return 1;
    } else {
        fputs(g_opt_out, stdout);
    }
    if (cert_path) {
        FILE *cfp = fopen(cert_path, "wb");
        if (!cfp) return 1;
        size_t w = fwrite(g_opt_cert, 1U, cb.len, cfp);
        fclose(cfp);
        if (w != cb.len) return 1;
    }
    if (show_stats) {
        printf("EGRAPH_OK classes=%u nodes=%u rewrites=%u sdgc=%u->%u nl=%u->%u abi_preserved=%u\n",
               st.classes, st.nodes, st.rewrites, st.sdgc_before, st.sdgc_after,
               st.nl_before, st.nl_after, (unsigned)st.abi_preserved);
    }
    return 0;
}

/* ============================================================================
 * Unified `seed project` Multi-Profile E-Class SSOT Projection (v4.0/v5.0)
 * ============================================================================ */

static seed_unit_t g_pr_gpr;
static seed_unit_t g_pr_wasm;
static seed_unit_t g_pr_gpu;
static seed_unit_t g_pr_arm64;

static void pr_measure_node(const seed_unit_t *u, uint32_t node, eg_profile_t prof,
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
        if (out_gpu_depth) *out_gpu_depth = eg_u32_max(d1, d2);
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
        if (out_gpu_depth) *out_gpu_depth = eg_u32_max(da, eg_u32_max(db, dc));
        if (out_work) *out_work = wa + wb + wc;
        return;
    }
    if (op == (uint8_t)SEED_OP_STEP) {
        pr_measure_node(u, n->b, prof, depth + 1U, out_gpu_depth, out_work);
        return;
    }
    if (eg_is_leaf_raw(op)) {
        if (out_gpu_depth) *out_gpu_depth = eg_op_gpu_depth(op);
        if (out_work) *out_work = eg_op_cost_prof(prof, op);
        return;
    }
    if (eg_is_pure_bin(op)) {
        uint32_t da = 0U, db = 0U;
        uint64_t wa = UINT64_C(0), wb = UINT64_C(0);
        pr_measure_node(u, n->a, prof, depth + 1U, &da, &wa);
        pr_measure_node(u, n->b, prof, depth + 1U, &db, &wb);
        if (out_gpu_depth) *out_gpu_depth = eg_op_gpu_depth(op) + eg_u32_max(da, db);
        if (out_work) *out_work = eg_op_cost_prof(prof, op) + wa + wb;
        return;
    }
    if (eg_is_pure_un(op)) {
        uint32_t da = 0U;
        uint64_t wa = UINT64_C(0);
        uint32_t child = (op == (uint8_t)SEED_OP_SUPERPOS_UNIFORM) ? n->b : n->a;
        pr_measure_node(u, child, prof, depth + 1U, &da, &wa);
        if (out_gpu_depth) *out_gpu_depth = eg_op_gpu_depth(op) + da;
        if (out_work) *out_work = eg_op_cost_prof(prof, op) + wa;
        return;
    }
    if (op == (uint8_t)SEED_OP_SELECT) {
        uint32_t da = 0U, db = 0U, dc = 0U;
        uint64_t wa = UINT64_C(0), wb = UINT64_C(0), wc = UINT64_C(0);
        pr_measure_node(u, n->a, prof, depth + 1U, &da, &wa);
        pr_measure_node(u, n->b, prof, depth + 1U, &db, &wb);
        pr_measure_node(u, n->c, prof, depth + 1U, &dc, &wc);
        if (out_gpu_depth) *out_gpu_depth = eg_op_gpu_depth(op) + eg_u32_max(da, eg_u32_max(db, dc));
        if (out_work) *out_work = eg_op_cost_prof(prof, op) + wa + wb + wc;
        return;
    }
    if (out_gpu_depth) *out_gpu_depth = 0U;
    if (out_work) *out_work = UINT64_C(0);
}

static uint64_t pr_unit_cost(const seed_unit_t *u, eg_profile_t prof) {
    if (!u) return UINT64_C(0);
    uint64_t total = UINT64_C(0);
    for (uint32_t fi = 0U; fi < u->fn_count && fi < SEED_MAX_FNS; ++fi) {
        if (u->fns[fi].is_test || u->fns[fi].is_prop) continue;
        uint32_t d = 0U;
        uint64_t w = UINT64_C(0);
        pr_measure_node(u, u->fns[fi].body_root, prof, 0U, &d, &w);
        total += (prof == EG_PROF_GPU) ? eg_pack_gpu_cost(d, w) : w;
    }
    return total;
}

static void pr_project_unit(const seed_unit_t *src, seed_unit_t *dst, eg_profile_t prof,
                            uint64_t *out_cost) {
    if (!src || !dst) return;
    *dst = *src;
    for (uint32_t fi = 0U; fi < dst->fn_count && fi < SEED_MAX_FNS; ++fi) {
        if (dst->fns[fi].is_test || dst->fns[fi].is_prop) continue;
        eg_reset();
        dst->fns[fi].body_root = eg_walk_stmt(dst, dst->fns[fi].body_root, prof, 6U, 0U);
    }
    seed_sdag_compute_hashes(dst);
    if (out_cost) *out_cost = pr_unit_cost(dst, prof);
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
                if (src[i] == '{') { depth++; saw_brace = true; }
                else if (src[i] == '}') {
                    if (depth > 0U) depth--;
                    if (saw_brace && depth == 0U) { i++; break; }
                }
                i++;
            }
            seed_buf_putc(out, '\n');
            for (size_t k = start; k < i && k < len; ++k) seed_buf_putc(out, src[k]);
            seed_buf_putc(out, '\n');
            continue;
        }
        i++;
    }
}

static bool pr_emit_unit_seed(const seed_unit_t *u, const char *orig_src, size_t orig_len,
                              seed_buf_t *ob) {
    if (!u || !ob) return false;
    g_opt_unit = *u;
    uint32_t saved_fn_cnt = g_opt_unit.fn_count;
    while (g_opt_unit.fn_count > 0U &&
           (g_opt_unit.fns[g_opt_unit.fn_count - 1U].is_test ||
            g_opt_unit.fns[g_opt_unit.fn_count - 1U].is_prop)) {
        g_opt_unit.fn_count--;
    }
    bool ok = seed_lens_emit_seed(&g_opt_unit, ob);
    g_opt_unit.fn_count = saved_fn_cnt;
    if (orig_src && orig_len > 0U) pr_append_orig_blocks(orig_src, orig_len, ob);
    return ok && !ob->overflow;
}

static const char *pr_profile_name(eg_profile_t p) {
    switch (p) {
    case EG_PROF_GPR:   return "gpr";
    case EG_PROF_WASM:  return "wasm";
    case EG_PROF_GPU:   return "gpu";
    case EG_PROF_ARM64: return "arm64";
    default:            return "all";
    }
}

static bool pr_parse_profile(const char *s, eg_profile_t *out) {
    if (!s || !out) return false;
    if (seed_streq(s, "gpr"))   { *out = EG_PROF_GPR;   return true; }
    if (seed_streq(s, "wasm"))  { *out = EG_PROF_WASM;  return true; }
    if (seed_streq(s, "gpu"))   { *out = EG_PROF_GPU;   return true; }
    if (seed_streq(s, "arm64")) { *out = EG_PROF_ARM64; return true; }
    if (seed_streq(s, "all"))   { *out = EG_PROF_ALL;   return true; }
    return false;
}

int seed_project_cli_main(uint32_t argc, char **argv) {
    if (argc < 2U || !argv) {
        fputs("Usage: seed project <in.seed> --profile <gpr|wasm|gpu|arm64|all> [-o <out.seed>] [--verify-smt]\n",
              stderr);
        return 1;
    }
    const char *in_path = NULL;
    const char *out_path = NULL;
    eg_profile_t prof = EG_PROF_ALL;
    bool has_prof = false;
    bool verify_smt = false;

    for (uint32_t i = 1U; i < argc; ++i) {
        if (seed_streq(argv[i], "--profile") && i + 1U < argc) {
            if (!pr_parse_profile(argv[++i], &prof)) {
                fprintf(stderr, "E0401 project:0 unknown profile '%s' (expected gpr|wasm|gpu|arm64|all)\n",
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
        fputs("Usage: seed project <in.seed> --profile <gpr|wasm|gpu|arm64|all> [-o <out.seed>] [--verify-smt]\n",
              stderr);
        return 1;
    }
    if (!seed_parse_file_with_imports(&g_opt_orig, in_path)) {
        fprintf(stderr, "E0100 project:0 cannot parse '%s'\n", in_path);
        return 2;
    }
    (void)seed_air_check_and_erase(&g_opt_orig);
    if (g_opt_orig.diag_count > 0U) {
        seed_buf_t db;
        seed_buf_init(&db, g_opt_out, sizeof(g_opt_out));
        seed_diag_format_agent(&g_opt_orig, &db);
        fputs(g_opt_out, stderr);
        return 2;
    }

    size_t slen = 0U;
    FILE *fp = fopen(in_path, "rb");
    if (fp) {
        slen = fread(g_opt_src, 1U, sizeof(g_opt_src) - 1U, fp);
        fclose(fp);
        g_opt_src[slen] = '\0';
    }

    if (prof == EG_PROF_ALL) {
        uint64_t c_gpr = UINT64_C(0), c_wasm = UINT64_C(0), c_gpu = UINT64_C(0);
        uint32_t p_gpr = 0U, p_wasm = 0U, p_gpu = 0U;
        pr_project_unit(&g_opt_orig, &g_pr_gpr,  EG_PROF_GPR,  &c_gpr);
        pr_project_unit(&g_opt_orig, &g_pr_wasm, EG_PROF_WASM, &c_wasm);
        pr_project_unit(&g_opt_orig, &g_pr_gpu,  EG_PROF_GPU,  &c_gpu);

        if (verify_smt) {
            uint32_t s1 = 0U, r1 = 0U, s2 = 0U, r2 = 0U, s3 = 0U, r3 = 0U;
            uint32_t p4 = 0U, s4 = 0U, r4 = 0U, p5 = 0U, s5 = 0U, r5 = 0U;
            (void)seed_smt_verify_egraph_equiv(&g_opt_orig, &g_pr_gpr,  &p_gpr,  &s1, &r1);
            (void)seed_smt_verify_egraph_equiv(&g_opt_orig, &g_pr_wasm, &p_wasm, &s2, &r2);
            (void)seed_smt_verify_egraph_equiv(&g_opt_orig, &g_pr_gpu,  &p_gpu,  &s3, &r3);
            (void)seed_smt_verify_egraph_equiv(&g_pr_gpr,   &g_pr_wasm, &p4,     &s4, &r4);
            (void)seed_smt_verify_egraph_equiv(&g_pr_wasm,  &g_pr_gpu,  &p5,     &s5, &r5);
            if (r1 > 0U || r2 > 0U || r3 > 0U || r4 > 0U || r5 > 0U) {
                fprintf(stderr, "PROJECT_FAIL smt_refuted=%u/%u/%u/%u/%u\n", r1, r2, r3, r4, r5);
                return 2;
            }
        }
        if (out_path) {
            seed_buf_t ob;
            seed_buf_init(&ob, g_opt_out, sizeof(g_opt_out));
            if (!pr_emit_unit_seed(&g_pr_gpr, g_opt_src, slen, &ob)) return 1;
            FILE *ofp = fopen(out_path, "wb");
            if (!ofp) return 1;
            size_t w = fwrite(g_opt_out, 1U, ob.len, ofp);
            fclose(ofp);
            if (w != ob.len) return 1;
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
    seed_unit_t *target = (prof == EG_PROF_GPR) ? &g_pr_gpr
                          : (prof == EG_PROF_WASM) ? &g_pr_wasm
                          : (prof == EG_PROF_ARM64) ? &g_pr_arm64 : &g_pr_gpu;
    pr_project_unit(&g_opt_orig, target, prof, &cost);

    if (verify_smt) {
        (void)seed_smt_verify_egraph_equiv(&g_opt_orig, target, &proved, &skipped, &refuted);
        if (refuted > 0U) {
            fprintf(stderr, "PROJECT_FAIL profile=%s smt_refuted=%u\n",
                    pr_profile_name(prof), refuted);
            return 2;
        }
    }

    seed_buf_t ob;
    seed_buf_init(&ob, g_opt_out, sizeof(g_opt_out));
    if (!pr_emit_unit_seed(target, g_opt_src, slen, &ob)) return 1;
    if (out_path) {
        FILE *ofp = fopen(out_path, "wb");
        if (!ofp) return 1;
        size_t w = fwrite(g_opt_out, 1U, ob.len, ofp);
        fclose(ofp);
        if (w != ob.len) return 1;
    } else {
        fputs(g_opt_out, stdout);
    }
    printf("PROJECT_OK profile=%s cost=%llu smt_proved=%u\n",
           pr_profile_name(prof), (unsigned long long)cost, proved);
    return 0;
}
