/* SPDX-License-Identifier: MIT */
#include <stdio.h>

#include "seed_common.h"

/* ============================================================================
 * SEED_CAUSAL — Clockless Causal Poset / Wavefront Analyzer (Seed v4.0 Pillar 2)
 * ============================================================================
 * Replaces global linear clock step(N) reasoning with an intra-function SDAG
 * data-dependency causal poset (respecting BVAR/LET/ASSIGN/FIELD_SET/SLICE
 * and explicit Observe/HostIO/Entropy/Barrier serialization barriers).
 *
 * Computes per function:
 *   - ops          : causal event count (excluding trivial leaves/wrappers)
 *   - depth        : light-cone critical path length (wavefront strata count)
 *   - max_width    : exact maximum antichain width via Dilworth's theorem
 *                    (Kuhn bipartite matching on the comparability DAG)
 *   - commutable   : unordered pairs (i < j) with neither i < j nor j < i
 *   - barriers     : explicit serialization barriers (Observe/HostIO/etc.)
 *   - level[node]  : clockless wavefront stratum for each causal event node
 *
 * Strict invariants:
 *   - Pure C17 (-std=c17 -O2 -Wall -Wextra -Werror)
 *   - Zero heap (no malloc/calloc/realloc/free)
 *   - Zero floats/doubles, zero network
 *   - NSW-clean unsigned arithmetic and entry-guarded loop bounds
 * ============================================================================ */

#define CAUSAL_MAX_NODES   512U
#define CAUSAL_WORDS       (CAUSAL_MAX_NODES / 64U)
#define CAUSAL_MAX_VARS    64U
#define CAUSAL_MAX_DEPTH   200U
#define CAUSAL_NONE        UINT32_C(0xFFFFFFFF)
#define CAUSAL_DOT_CAP     131072U

typedef struct {
    uint32_t skel_idx;
    uint8_t op;
    uint8_t is_barrier;
    uint8_t is_mem_write;
    uint8_t is_mem_read;
    uint32_t var_idx;
    uint32_t level;
    uint64_t reach[CAUSAL_WORDS];
    uint64_t dir_pred[CAUSAL_WORDS];
} causal_node_t;

typedef struct {
    uint32_t last_def[CAUSAL_MAX_VARS];
    uint64_t var_readers[CAUSAL_MAX_VARS][CAUSAL_WORDS];
    uint32_t last_mem_write;
    uint64_t mem_readers[CAUSAL_WORDS];
    uint32_t last_barrier;
    uint32_t ctrl_dep;
} causal_env_t;

typedef struct {
    uint32_t node_count;
    uint32_t depth;
    uint32_t strata_width;
    uint32_t max_width;
    uint32_t commutable_pairs;
    uint32_t barriers;
    uint8_t truncated;
    uint8_t strict_fail;
    uint8_t pad[2];
    uint32_t strata_counts[CAUSAL_MAX_NODES];
    causal_node_t nodes[CAUSAL_MAX_NODES];
} causal_graph_t;

static seed_unit_t g_causal_unit;
static causal_graph_t g_causal_g;
static causal_env_t g_causal_env;
static causal_env_t g_causal_saved[4];
static uint32_t g_causal_match_r[CAUSAL_MAX_NODES];
static uint8_t g_causal_seen[CAUSAL_MAX_NODES];
static char g_causal_diag[16384];
static char g_causal_dot[CAUSAL_DOT_CAP];

static void cg_bitset_zero(uint64_t *bs) {
    for (uint32_t w = 0U; w < CAUSAL_WORDS; ++w) {
        bs[w] = UINT64_C(0);
    }
}

static void cg_bitset_set(uint64_t *bs, uint32_t idx) {
    if (idx < CAUSAL_MAX_NODES) {
        uint32_t w = idx >> 6U;
        uint32_t b = idx & 63U;
        bs[w] |= (UINT64_C(1) << b);
    }
}

static bool cg_bitset_test(const uint64_t *bs, uint32_t idx) {
    if (idx >= CAUSAL_MAX_NODES) {
        return false;
    }
    uint32_t w = idx >> 6U;
    uint32_t b = idx & 63U;
    return ((bs[w] >> b) & UINT64_C(1)) != UINT64_C(0);
}

static void cg_bitset_or(uint64_t *dst, const uint64_t *src) {
    for (uint32_t w = 0U; w < CAUSAL_WORDS; ++w) {
        dst[w] |= src[w];
    }
}

static void cg_env_init(causal_env_t *env) {
    for (uint32_t v = 0U; v < CAUSAL_MAX_VARS; ++v) {
        env->last_def[v] = CAUSAL_NONE;
        cg_bitset_zero(env->var_readers[v]);
    }
    env->last_mem_write = CAUSAL_NONE;
    cg_bitset_zero(env->mem_readers);
    env->last_barrier = CAUSAL_NONE;
    env->ctrl_dep = CAUSAL_NONE;
}

static void cg_env_copy(causal_env_t *dst, const causal_env_t *src) {
    for (uint32_t v = 0U; v < CAUSAL_MAX_VARS; ++v) {
        dst->last_def[v] = src->last_def[v];
        for (uint32_t w = 0U; w < CAUSAL_WORDS; ++w) {
            dst->var_readers[v][w] = src->var_readers[v][w];
        }
    }
    dst->last_mem_write = src->last_mem_write;
    for (uint32_t w = 0U; w < CAUSAL_WORDS; ++w) {
        dst->mem_readers[w] = src->mem_readers[w];
    }
    dst->last_barrier = src->last_barrier;
    dst->ctrl_dep = src->ctrl_dep;
}

static void cg_graph_init(causal_graph_t *g) {
    g->node_count = 0U;
    g->depth = 0U;
    g->strata_width = 0U;
    g->max_width = 0U;
    g->commutable_pairs = 0U;
    g->barriers = 0U;
    g->truncated = 0U;
    g->strict_fail = 0U;
    g->pad[0] = 0U;
    g->pad[1] = 0U;
    for (uint32_t i = 0U; i < CAUSAL_MAX_NODES; ++i) {
        g->strata_counts[i] = 0U;
    }
}

static const char *cg_op_name(uint8_t op) {
    switch ((seed_op_t)op) {
    case SEED_OP_ADD: return "ADD";
    case SEED_OP_ADD_SAT: return "ADD_SAT";
    case SEED_OP_ADD_WRAP: return "ADD_WRAP";
    case SEED_OP_SUB: return "SUB";
    case SEED_OP_SUB_SAT: return "SUB_SAT";
    case SEED_OP_SUB_WRAP: return "SUB_WRAP";
    case SEED_OP_MUL: return "MUL";
    case SEED_OP_MUL_WRAP: return "MUL_WRAP";
    case SEED_OP_MUL_SHR: return "MUL_SHR";
    case SEED_OP_NEG: return "NEG";
    case SEED_OP_BNOT: return "BNOT";
    case SEED_OP_LNOT: return "LNOT";
    case SEED_OP_BAND: return "BAND";
    case SEED_OP_BOR: return "BOR";
    case SEED_OP_BXOR: return "BXOR";
    case SEED_OP_SHL: return "SHL";
    case SEED_OP_SHR: return "SHR";
    case SEED_OP_ASHR: return "ASHR";
    case SEED_OP_SYM_SHR: return "SYM_SHR";
    case SEED_OP_ROTL: return "ROTL";
    case SEED_OP_ROTR: return "ROTR";
    case SEED_OP_CLZ: return "CLZ";
    case SEED_OP_CTZ: return "CTZ";
    case SEED_OP_POPCNT: return "POPCNT";
    case SEED_OP_CMP_EQ: return "EQ";
    case SEED_OP_CMP_NE: return "NE";
    case SEED_OP_CMP_LT: return "LT";
    case SEED_OP_CMP_LE: return "LE";
    case SEED_OP_CMP_GT: return "GT";
    case SEED_OP_CMP_GE: return "GE";
    case SEED_OP_LAND: return "LAND";
    case SEED_OP_LOR: return "LOR";
    case SEED_OP_MUX: return "MUX";
    case SEED_OP_SELECT: return "SELECT";
    case SEED_OP_PROJ_LT: return "PROJ_LT";
    case SEED_OP_LIFT3_FWD: return "LIFT3_FWD";
    case SEED_OP_LIFT3_INV: return "LIFT3_INV";
    case SEED_OP_FWHT_STEP: return "FWHT_STEP";
    case SEED_OP_CONVOLVE: return "CONVOLVE";
    case SEED_OP_RESCALE: return "RESCALE";
    case SEED_OP_SUPERPOS_UNIFORM: return "SUPERPOS_UNIFORM";
    case SEED_OP_SUPERPOS_PROJ: return "SUPERPOS_PROJ";
    case SEED_OP_BARRIER: return "BARRIER";
    case SEED_OP_OBSERVE: return "OBSERVE";
    case SEED_OP_OBSERVE_PERIOD: return "OBSERVE_PERIOD";
    case SEED_OP_GAUGE_READ: return "GAUGE_READ";
    case SEED_OP_ENTROPY: return "ENTROPY";
    case SEED_OP_LET: return "LET";
    case SEED_OP_ASSIGN: return "ASSIGN";
    case SEED_OP_IF: return "IF";
    case SEED_OP_MATCH: return "MATCH";
    case SEED_OP_STEP: return "STEP";
    case SEED_OP_RET: return "RET";
    case SEED_OP_CALL: return "CALL";
    case SEED_OP_FIELD_GET: return "FIELD_GET";
    case SEED_OP_FIELD_SET: return "FIELD_SET";
    case SEED_OP_INDEX_GET: return "INDEX_GET";
    case SEED_OP_INDEX_SET: return "INDEX_SET";
    case SEED_OP_ARRAY_LIT: return "ARRAY_LIT";
    case SEED_OP_STRUCT_LIT: return "STRUCT_LIT";
    case SEED_OP_SLICE_LEN: return "SLICE_LEN";
    case SEED_OP_SLICE_SUB: return "SLICE_SUB";
    case SEED_OP_SLICE_FROM: return "SLICE_FROM";
    case SEED_OP_SLICE_COPY: return "SLICE_COPY";
    case SEED_OP_SLICE_LOAD_U32: return "SLICE_LOAD_U32";
    case SEED_OP_SLICE_LOAD_U64: return "SLICE_LOAD_U64";
    case SEED_OP_SLICE_STORE_U32: return "SLICE_STORE_U32";
    case SEED_OP_SLICE_STORE_U64: return "SLICE_STORE_U64";
    case SEED_OP_ASSERT_EQ: return "ASSERT_EQ";
    case SEED_OP_PROVIDE_SCOPE: return "PROVIDE_SCOPE";
    case SEED_OP_PERIOD_MUL: return "PERIOD_MUL";
    case SEED_OP_UNCOMPUTE: return "UNCOMPUTE";
    default: return "OP";
    }
}

static void cg_add_dep(causal_graph_t *g, uint32_t cur, uint32_t pred) {
    if (cur >= g->node_count || pred >= cur) {
        return;
    }
    cg_bitset_set(g->nodes[cur].dir_pred, pred);
    cg_bitset_set(g->nodes[cur].reach, pred);
    cg_bitset_or(g->nodes[cur].reach, g->nodes[pred].reach);
}

static void cg_add_dep_bitset(causal_graph_t *g, uint32_t cur, const uint64_t *bs) {
    if (cur >= g->node_count) {
        return;
    }
    for (uint32_t p = 0U; p < cur; ++p) {
        if (cg_bitset_test(bs, p)) {
            cg_add_dep(g, cur, p);
        }
    }
}

static uint32_t cg_new_node(causal_graph_t *g, uint32_t skel_idx, uint8_t op, uint8_t is_barrier) {
    if (g->node_count >= CAUSAL_MAX_NODES) {
        g->truncated = 1U;
        return CAUSAL_NONE;
    }
    uint32_t id = g->node_count;
    g->node_count = id + 1U;
    causal_node_t *cn = &g->nodes[id];
    cn->skel_idx = skel_idx;
    cn->op = op;
    cn->is_barrier = is_barrier;
    cn->is_mem_write = 0U;
    cn->is_mem_read = 0U;
    cn->var_idx = CAUSAL_NONE;
    cn->level = 0U;
    cg_bitset_zero(cn->reach);
    cg_bitset_zero(cn->dir_pred);
    if (is_barrier != 0U) {
        g->barriers = g->barriers + 1U;
    }
    return id;
}

static void cg_apply_barrier_before(causal_graph_t *g, causal_env_t *env, uint32_t cur) {
    if (env->last_barrier != CAUSAL_NONE && env->last_barrier < cur) {
        cg_add_dep(g, cur, env->last_barrier);
    }
    if (env->ctrl_dep != CAUSAL_NONE && env->ctrl_dep < cur) {
        cg_add_dep(g, cur, env->ctrl_dep);
    }
}

static void cg_finalize_barrier(causal_graph_t *g, causal_env_t *env, uint32_t cur) {
    /* A serialization barrier causally follows every earlier event in the function. */
    for (uint32_t p = 0U; p < cur; ++p) {
        if (!cg_bitset_test(g->nodes[cur].reach, p)) {
            cg_add_dep(g, cur, p);
        }
    }
    env->last_barrier = cur;
}

static uint32_t cg_root_bvar(const seed_unit_t *u, uint32_t skel_idx) {
    uint32_t cur = skel_idx;
    for (uint32_t step = 0U; step < 16U; ++step) {
        if (cur == 0U || cur >= u->skel_count) {
            return CAUSAL_NONE;
        }
        const seed_skel_node_t *sn = &u->skel[cur];
        if (sn->op == (uint8_t)SEED_OP_BVAR && sn->a < CAUSAL_MAX_VARS) {
            return sn->a;
        }
        if (sn->op == (uint8_t)SEED_OP_NOP || sn->op == (uint8_t)SEED_OP_SLICE_SUB ||
            sn->op == (uint8_t)SEED_OP_SLICE_FROM || sn->op == (uint8_t)SEED_OP_FIELD_GET) {
            cur = sn->a;
            continue;
        }
        return CAUSAL_NONE;
    }
    return CAUSAL_NONE;
}

static bool cg_callee_is_barrier(const seed_unit_t *u, const seed_skel_node_t *sn) {
    if (sn->flags == 1U) {
        return true;
    }
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, sn->a, target, sizeof(target));
    if (seed_streq(target, "host_stdin_read") || seed_streq(target, "host_stdout_write")) {
        return true;
    }
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        char fname[SEED_MAX_IDENT];
        seed_sym_read(u, u->fns[fi].name_sym, fname, sizeof(fname));
        if (seed_streq(fname, target)) {
            uint16_t em = u->fns[fi].effect_mask;
            return (em & (SEED_EFF_OBSERVE | SEED_EFF_HOST_IO | SEED_EFF_ENTROPY | SEED_EFF_GPU)) != 0U;
        }
    }
    return false;
}

static void cg_note_var_read(causal_graph_t *g, causal_env_t *env, uint32_t var_idx, uint32_t user) {
    if (var_idx >= CAUSAL_MAX_VARS || user >= g->node_count) {
        return;
    }
    if (env->last_def[var_idx] != CAUSAL_NONE && env->last_def[var_idx] < user) {
        cg_add_dep(g, user, env->last_def[var_idx]);
    }
    cg_bitset_set(env->var_readers[var_idx], user);
}

static void cg_note_var_write(causal_graph_t *g, causal_env_t *env, uint32_t var_idx, uint32_t writer) {
    if (var_idx >= CAUSAL_MAX_VARS || writer >= g->node_count) {
        return;
    }
    if (env->last_def[var_idx] != CAUSAL_NONE && env->last_def[var_idx] < writer) {
        cg_add_dep(g, writer, env->last_def[var_idx]);
    }
    cg_add_dep_bitset(g, writer, env->var_readers[var_idx]);
    env->last_def[var_idx] = writer;
    cg_bitset_zero(env->var_readers[var_idx]);
    g->nodes[writer].var_idx = var_idx;
}

static uint32_t cg_flatten_block(const seed_unit_t *u, uint32_t node, uint32_t *out, uint32_t cap) {
    uint32_t rev[256];
    uint32_t rc = 0U;
    uint32_t cur = node;
    while (cur > 0U && cur < u->skel_count &&
           u->skel[cur].op == (uint8_t)SEED_OP_BLOCK && rc < 255U) {
        rev[rc] = u->skel[cur].b;
        rc = rc + 1U;
        cur = u->skel[cur].a;
    }
    uint32_t n = 0U;
    if (cur > 0U && n < cap) {
        out[n] = cur;
        n = n + 1U;
    }
    for (uint32_t i = rc; i > 0U && n < cap; --i) {
        out[n] = rev[i - 1U];
        n = n + 1U;
    }
    return n;
}

static void cg_env_merge_max(causal_env_t *dst, const causal_env_t *branch, uint32_t cur_node) {
    (void)cur_node;
    for (uint32_t v = 0U; v < CAUSAL_MAX_VARS; ++v) {
        if (branch->last_def[v] != CAUSAL_NONE) {
            if (dst->last_def[v] == CAUSAL_NONE || branch->last_def[v] > dst->last_def[v]) {
                dst->last_def[v] = branch->last_def[v];
            }
        }
        cg_bitset_or(dst->var_readers[v], branch->var_readers[v]);
    }
    if (branch->last_mem_write != CAUSAL_NONE) {
        if (dst->last_mem_write == CAUSAL_NONE || branch->last_mem_write > dst->last_mem_write) {
            dst->last_mem_write = branch->last_mem_write;
        }
    }
    cg_bitset_or(dst->mem_readers, branch->mem_readers);
    if (branch->last_barrier != CAUSAL_NONE) {
        if (dst->last_barrier == CAUSAL_NONE || branch->last_barrier > dst->last_barrier) {
            dst->last_barrier = branch->last_barrier;
        }
    }
}

/* Recursively lowers an SDAG expression/stmt subtree into causal event nodes.
 * Returns the causal node ID of the result, or CAUSAL_NONE if pure leaf/empty.
 * If out_var is non-NULL and the subtree is a BVAR read, sets *out_var. */
static uint32_t cg_visit(const seed_unit_t *u, causal_graph_t *g, causal_env_t *env,
                         uint32_t skel_idx, uint32_t depth, uint32_t *out_var) {
    if (out_var) {
        *out_var = CAUSAL_NONE;
    }
    if (!u || skel_idx == 0U || skel_idx >= u->skel_count) {
        return CAUSAL_NONE;
    }
    if (depth >= CAUSAL_MAX_DEPTH) {
        g->truncated = 1U;
        return CAUSAL_NONE;
    }
    const seed_skel_node_t *sn = &u->skel[skel_idx];
    uint32_t nd = depth + 1U;

    switch ((seed_op_t)sn->op) {
    case SEED_OP_NOP:
        return cg_visit(u, g, env, sn->a, nd, out_var);
    case SEED_OP_CONST:
    case SEED_OP_BOOL:
    case SEED_OP_PARAM:
    case SEED_OP_FN_REF:
        return CAUSAL_NONE;
    case SEED_OP_BVAR:
        if (sn->a < CAUSAL_MAX_VARS) {
            if (out_var) {
                *out_var = sn->a;
            }
            return env->last_def[sn->a];
        }
        return CAUSAL_NONE;
    case SEED_OP_BLOCK: {
        uint32_t stmts[256];
        uint32_t sc = cg_flatten_block(u, skel_idx, stmts, 256U);
        uint32_t last = CAUSAL_NONE;
        for (uint32_t i = 0U; i < sc; ++i) {
            uint32_t r = cg_visit(u, g, env, stmts[i], nd, NULL);
            if (r != CAUSAL_NONE) {
                last = r;
            }
        }
        return last;
    }
    case SEED_OP_ARG: {
        uint32_t a = cg_visit(u, g, env, sn->a, nd, out_var);
        if (sn->b != 0U) {
            (void)cg_visit(u, g, env, sn->b, nd, NULL);
        }
        return a;
    }
    case SEED_OP_LET: {
        uint32_t vsrc = CAUSAL_NONE;
        uint32_t rhs = cg_visit(u, g, env, sn->b, nd, &vsrc);
        uint32_t id = cg_new_node(g, skel_idx, sn->op, 0U);
        if (id == CAUSAL_NONE) {
            return CAUSAL_NONE;
        }
        cg_apply_barrier_before(g, env, id);
        if (rhs != CAUSAL_NONE) {
            cg_add_dep(g, id, rhs);
        }
        if (vsrc != CAUSAL_NONE) {
            cg_note_var_read(g, env, vsrc, id);
        }
        if (sn->a < CAUSAL_MAX_VARS) {
            cg_note_var_write(g, env, sn->a, id);
        }
        return id;
    }
    case SEED_OP_ASSIGN: {
        uint32_t vsrc = CAUSAL_NONE;
        uint32_t rhs = cg_visit(u, g, env, sn->b, nd, &vsrc);
        uint32_t id = cg_new_node(g, skel_idx, sn->op, 0U);
        if (id == CAUSAL_NONE) {
            return CAUSAL_NONE;
        }
        cg_apply_barrier_before(g, env, id);
        if (rhs != CAUSAL_NONE) {
            cg_add_dep(g, id, rhs);
        }
        if (vsrc != CAUSAL_NONE) {
            cg_note_var_read(g, env, vsrc, id);
        }
        uint32_t dst_v = cg_root_bvar(u, sn->a);
        if (dst_v != CAUSAL_NONE) {
            cg_note_var_write(g, env, dst_v, id);
        }
        return id;
    }
    case SEED_OP_FIELD_SET:
    case SEED_OP_INDEX_SET:
    case SEED_OP_SLICE_STORE_U32:
    case SEED_OP_SLICE_STORE_U64: {
        uint32_t v_b = CAUSAL_NONE;
        uint32_t v_c = CAUSAL_NONE;
        uint32_t rb = cg_visit(u, g, env, sn->b, nd, &v_b);
        uint32_t rc = cg_visit(u, g, env, sn->c, nd, &v_c);
        uint32_t base_v = cg_root_bvar(u, sn->a);
        uint32_t base_n = (base_v == CAUSAL_NONE) ? cg_visit(u, g, env, sn->a, nd, NULL) : CAUSAL_NONE;
        uint32_t id = cg_new_node(g, skel_idx, sn->op, 0U);
        if (id == CAUSAL_NONE) {
            return CAUSAL_NONE;
        }
        g->nodes[id].is_mem_write = 1U;
        cg_apply_barrier_before(g, env, id);
        if (rb != CAUSAL_NONE) cg_add_dep(g, id, rb);
        if (rc != CAUSAL_NONE) cg_add_dep(g, id, rc);
        if (base_n != CAUSAL_NONE) cg_add_dep(g, id, base_n);
        if (v_b != CAUSAL_NONE) cg_note_var_read(g, env, v_b, id);
        if (v_c != CAUSAL_NONE) cg_note_var_read(g, env, v_c, id);
        if (base_v != CAUSAL_NONE) {
            cg_note_var_write(g, env, base_v, id);
        } else {
            if (env->last_mem_write != CAUSAL_NONE && env->last_mem_write < id) {
                cg_add_dep(g, id, env->last_mem_write);
            }
            cg_add_dep_bitset(g, id, env->mem_readers);
            env->last_mem_write = id;
            cg_bitset_zero(env->mem_readers);
        }
        return id;
    }
    case SEED_OP_SLICE_COPY: {
        uint32_t dst_v = cg_root_bvar(u, sn->a);
        uint32_t dst_n = (dst_v == CAUSAL_NONE) ? cg_visit(u, g, env, sn->a, nd, NULL) : CAUSAL_NONE;
        uint32_t arg_nodes[4];
        uint32_t arg_vars[4];
        uint32_t ac = 0U;
        uint32_t cur = sn->b;
        for (uint32_t i = 0U; i < 4U && cur > 0U && cur < u->skel_count; ++i) {
            if (u->skel[cur].op != (uint8_t)SEED_OP_ARG) {
                break;
            }
            arg_vars[ac] = CAUSAL_NONE;
            arg_nodes[ac] = cg_visit(u, g, env, u->skel[cur].a, nd, &arg_vars[ac]);
            ac = ac + 1U;
            cur = u->skel[cur].b;
        }
        uint32_t id = cg_new_node(g, skel_idx, sn->op, 0U);
        if (id == CAUSAL_NONE) {
            return CAUSAL_NONE;
        }
        g->nodes[id].is_mem_read = 1U;
        g->nodes[id].is_mem_write = 1U;
        cg_apply_barrier_before(g, env, id);
        if (dst_n != CAUSAL_NONE) cg_add_dep(g, id, dst_n);
        for (uint32_t i = 0U; i < ac; ++i) {
            if (arg_nodes[i] != CAUSAL_NONE) cg_add_dep(g, id, arg_nodes[i]);
            if (arg_vars[i] != CAUSAL_NONE) cg_note_var_read(g, env, arg_vars[i], id);
        }
        if (dst_v != CAUSAL_NONE) {
            cg_note_var_write(g, env, dst_v, id);
        } else {
            if (env->last_mem_write != CAUSAL_NONE && env->last_mem_write < id) {
                cg_add_dep(g, id, env->last_mem_write);
            }
            cg_add_dep_bitset(g, id, env->mem_readers);
            env->last_mem_write = id;
            cg_bitset_zero(env->mem_readers);
        }
        return id;
    }
    case SEED_OP_OBSERVE:
    case SEED_OP_OBSERVE_PERIOD:
    case SEED_OP_BARRIER:
    case SEED_OP_ENTROPY:
    case SEED_OP_GAUGE_READ:
    case SEED_OP_ASSERT_EQ:
    case SEED_OP_UNCOMPUTE: {
        uint32_t va = CAUSAL_NONE;
        uint32_t vb = CAUSAL_NONE;
        uint32_t ra = CAUSAL_NONE;
        uint32_t rb = CAUSAL_NONE;
        if (sn->op == (uint8_t)SEED_OP_ASSERT_EQ) {
            ra = cg_visit(u, g, env, sn->a, nd, &va);
            rb = cg_visit(u, g, env, sn->b, nd, &vb);
        } else if (sn->op != (uint8_t)SEED_OP_ENTROPY && sn->op != (uint8_t)SEED_OP_GAUGE_READ) {
            ra = cg_visit(u, g, env, sn->a, nd, &va);
        }
        uint32_t id = cg_new_node(g, skel_idx, sn->op, 1U);
        if (id == CAUSAL_NONE) {
            return CAUSAL_NONE;
        }
        if (ra != CAUSAL_NONE) cg_add_dep(g, id, ra);
        if (rb != CAUSAL_NONE) cg_add_dep(g, id, rb);
        if (va != CAUSAL_NONE) cg_note_var_read(g, env, va, id);
        if (vb != CAUSAL_NONE) cg_note_var_read(g, env, vb, id);
        cg_finalize_barrier(g, env, id);
        return id;
    }
    case SEED_OP_IF: {
        uint32_t vc = CAUSAL_NONE;
        uint32_t rc = cg_visit(u, g, env, sn->a, nd, &vc);
        uint32_t id = cg_new_node(g, skel_idx, sn->op, 0U);
        if (id == CAUSAL_NONE) {
            return CAUSAL_NONE;
        }
        cg_apply_barrier_before(g, env, id);
        if (rc != CAUSAL_NONE) cg_add_dep(g, id, rc);
        if (vc != CAUSAL_NONE) cg_note_var_read(g, env, vc, id);
        uint32_t saved_ctrl = env->ctrl_dep;
        uint32_t el_idx = sn->c & UINT32_C(0xFFFF);
        if (depth < 4U) {
            cg_env_copy(&g_causal_saved[depth], env);
            env->ctrl_dep = id;
            uint32_t rt = cg_visit(u, g, env, sn->b, nd, NULL);
            if (rt != CAUSAL_NONE) cg_add_dep(g, rt, id);
            causal_env_t then_snap;
            cg_env_copy(&then_snap, env);
            cg_env_copy(env, &g_causal_saved[depth]);
            env->ctrl_dep = id;
            uint32_t re = cg_visit(u, g, env, el_idx, nd, NULL);
            if (re != CAUSAL_NONE) cg_add_dep(g, re, id);
            cg_env_merge_max(env, &then_snap, id);
            env->ctrl_dep = saved_ctrl;
            return (re != CAUSAL_NONE) ? re : ((rt != CAUSAL_NONE) ? rt : id);
        }
        env->ctrl_dep = id;
        uint32_t rt = cg_visit(u, g, env, sn->b, nd, NULL);
        uint32_t re = cg_visit(u, g, env, el_idx, nd, NULL);
        env->ctrl_dep = saved_ctrl;
        return (re != CAUSAL_NONE) ? re : ((rt != CAUSAL_NONE) ? rt : id);
    }
    case SEED_OP_MATCH: {
        uint32_t vs = CAUSAL_NONE;
        uint32_t rs = cg_visit(u, g, env, sn->a, nd, &vs);
        uint32_t id = cg_new_node(g, skel_idx, sn->op, 0U);
        if (id == CAUSAL_NONE) {
            return CAUSAL_NONE;
        }
        cg_apply_barrier_before(g, env, id);
        if (rs != CAUSAL_NONE) cg_add_dep(g, id, rs);
        if (vs != CAUSAL_NONE) cg_note_var_read(g, env, vs, id);
        uint32_t saved_ctrl = env->ctrl_dep;
        env->ctrl_dep = id;
        uint32_t cur = sn->b;
        uint32_t last = id;
        for (uint32_t guard = 0U; guard < 64U && cur > 0U && cur < u->skel_count; ++guard) {
            const seed_skel_node_t *arm = &u->skel[cur];
            if (arm->op != (uint8_t)SEED_OP_MATCH_ARM) {
                break;
            }
            if ((arm->flags & 8U) != 0U) {
                (void)cg_visit(u, g, env, arm->a, nd, NULL);
            }
            uint32_t rb = cg_visit(u, g, env, arm->b, nd, NULL);
            if (rb != CAUSAL_NONE) {
                last = rb;
            }
            cur = arm->c;
        }
        env->ctrl_dep = saved_ctrl;
        return last;
    }
    case SEED_OP_STEP: {
        uint32_t lim_n = ((sn->flags & 1U) != 0U && sn->slot_idx > 0U)
                             ? cg_visit(u, g, env, sn->slot_idx, nd, NULL)
                             : CAUSAL_NONE;
        uint32_t where_n = CAUSAL_NONE;
        uint32_t body_idx = sn->b;
        if ((sn->flags & 2U) != 0U && sn->b > 0U && sn->b < u->skel_count &&
            u->skel[sn->b].op == (uint8_t)SEED_OP_ARG) {
            where_n = cg_visit(u, g, env, u->skel[sn->b].a, nd, NULL);
            body_idx = u->skel[sn->b].b;
        }
        uint32_t id = cg_new_node(g, skel_idx, sn->op, 0U);
        if (id == CAUSAL_NONE) {
            return CAUSAL_NONE;
        }
        cg_apply_barrier_before(g, env, id);
        if (lim_n != CAUSAL_NONE) cg_add_dep(g, id, lim_n);
        if (where_n != CAUSAL_NONE) cg_add_dep(g, id, where_n);
        uint32_t saved_ctrl = env->ctrl_dep;
        env->ctrl_dep = id;
        uint32_t lv = sn->c & UINT32_C(0xFFFF);
        if (lv < CAUSAL_MAX_VARS) {
            env->last_def[lv] = id;
        }
        uint32_t body_n = cg_visit(u, g, env, body_idx, nd, NULL);
        env->ctrl_dep = saved_ctrl;
        return (body_n != CAUSAL_NONE) ? body_n : id;
    }
    case SEED_OP_CALL: {
        bool is_bar = cg_callee_is_barrier(u, sn);
        uint32_t arg_nodes[SEED_MAX_PARAMS];
        uint32_t arg_vars[SEED_MAX_PARAMS];
        uint32_t ac = 0U;
        uint32_t cur = sn->b;
        for (uint32_t i = 0U; i < SEED_MAX_PARAMS && cur > 0U && cur < u->skel_count; ++i) {
            uint32_t an = (u->skel[cur].op == (uint8_t)SEED_OP_ARG) ? u->skel[cur].a : cur;
            arg_vars[ac] = CAUSAL_NONE;
            arg_nodes[ac] = cg_visit(u, g, env, an, nd, &arg_vars[ac]);
            ac = ac + 1U;
            cur = (u->skel[cur].op == (uint8_t)SEED_OP_ARG) ? u->skel[cur].b : 0U;
        }
        uint32_t id = cg_new_node(g, skel_idx, sn->op, is_bar ? 1U : 0U);
        if (id == CAUSAL_NONE) {
            return CAUSAL_NONE;
        }
        cg_apply_barrier_before(g, env, id);
        for (uint32_t i = 0U; i < ac; ++i) {
            if (arg_nodes[i] != CAUSAL_NONE) cg_add_dep(g, id, arg_nodes[i]);
            if (arg_vars[i] != CAUSAL_NONE) cg_note_var_read(g, env, arg_vars[i], id);
        }
        if (is_bar) {
            cg_finalize_barrier(g, env, id);
        }
        return id;
    }
    case SEED_OP_PROVIDE_SCOPE: {
        (void)cg_visit(u, g, env, sn->b, nd, NULL);
        return cg_visit(u, g, env, sn->c, nd, out_var);
    }
    case SEED_OP_SUPERPOS_UNIFORM:
        return cg_visit(u, g, env, sn->b, nd, out_var);
    case SEED_OP_STRUCT_LIT: {
        uint32_t arg_nodes[SEED_MAX_FIELDS];
        uint32_t arg_vars[SEED_MAX_FIELDS];
        uint32_t ac = 0U;
        uint32_t cur = sn->b;
        for (uint32_t i = 0U; i < SEED_MAX_FIELDS && cur > 0U && cur < u->skel_count; ++i) {
            if (u->skel[cur].op != (uint8_t)SEED_OP_ARG) {
                break;
            }
            arg_vars[ac] = CAUSAL_NONE;
            arg_nodes[ac] = cg_visit(u, g, env, u->skel[cur].a, nd, &arg_vars[ac]);
            ac = ac + 1U;
            cur = u->skel[cur].b;
        }
        uint32_t id = cg_new_node(g, skel_idx, sn->op, 0U);
        if (id == CAUSAL_NONE) {
            return CAUSAL_NONE;
        }
        cg_apply_barrier_before(g, env, id);
        for (uint32_t i = 0U; i < ac; ++i) {
            if (arg_nodes[i] != CAUSAL_NONE) cg_add_dep(g, id, arg_nodes[i]);
            if (arg_vars[i] != CAUSAL_NONE) cg_note_var_read(g, env, arg_vars[i], id);
        }
        return id;
    }
    case SEED_OP_ARRAY_LIT: {
        uint32_t arg_nodes[32];
        uint32_t arg_vars[32];
        uint32_t ac = 0U;
        if (sn->c == 1U) {
            arg_vars[0] = CAUSAL_NONE;
            arg_nodes[0] = cg_visit(u, g, env, sn->a, nd, &arg_vars[0]);
            ac = 1U;
        } else {
            uint32_t cur = sn->a;
            for (uint32_t i = 0U; i < 32U && cur > 0U && cur < u->skel_count; ++i) {
                arg_vars[ac] = CAUSAL_NONE;
                uint32_t an = (u->skel[cur].op == (uint8_t)SEED_OP_ARG) ? u->skel[cur].a : cur;
                arg_nodes[ac] = cg_visit(u, g, env, an, nd, &arg_vars[ac]);
                ac = ac + 1U;
                cur = (u->skel[cur].op == (uint8_t)SEED_OP_ARG) ? u->skel[cur].b : 0U;
            }
        }
        uint32_t id = cg_new_node(g, skel_idx, sn->op, 0U);
        if (id == CAUSAL_NONE) {
            return CAUSAL_NONE;
        }
        cg_apply_barrier_before(g, env, id);
        for (uint32_t i = 0U; i < ac; ++i) {
            if (arg_nodes[i] != CAUSAL_NONE) cg_add_dep(g, id, arg_nodes[i]);
            if (arg_vars[i] != CAUSAL_NONE) cg_note_var_read(g, env, arg_vars[i], id);
        }
        return id;
    }
    case SEED_OP_NEG:
    case SEED_OP_BNOT:
    case SEED_OP_LNOT:
    case SEED_OP_CLZ:
    case SEED_OP_CTZ:
    case SEED_OP_POPCNT:
    case SEED_OP_RET:
    case SEED_OP_LIFT3_FWD:
    case SEED_OP_LIFT3_INV:
    case SEED_OP_SLICE_LEN:
    case SEED_OP_RESCALE: {
        uint32_t va = CAUSAL_NONE;
        uint32_t ra = cg_visit(u, g, env, sn->a, nd, &va);
        uint32_t id = cg_new_node(g, skel_idx, sn->op, 0U);
        if (id == CAUSAL_NONE) {
            return CAUSAL_NONE;
        }
        cg_apply_barrier_before(g, env, id);
        if (ra != CAUSAL_NONE) cg_add_dep(g, id, ra);
        if (va != CAUSAL_NONE) cg_note_var_read(g, env, va, id);
        return id;
    }
    case SEED_OP_FIELD_GET:
    case SEED_OP_INDEX_GET:
    case SEED_OP_SLICE_LOAD_U32:
    case SEED_OP_SLICE_LOAD_U64: {
        uint32_t va = CAUSAL_NONE;
        uint32_t vb = CAUSAL_NONE;
        uint32_t ra = cg_visit(u, g, env, sn->a, nd, &va);
        uint32_t rb = (sn->op == (uint8_t)SEED_OP_FIELD_GET)
                          ? CAUSAL_NONE
                          : cg_visit(u, g, env, sn->b, nd, &vb);
        uint32_t id = cg_new_node(g, skel_idx, sn->op, 0U);
        if (id == CAUSAL_NONE) {
            return CAUSAL_NONE;
        }
        g->nodes[id].is_mem_read = 1U;
        cg_apply_barrier_before(g, env, id);
        if (ra != CAUSAL_NONE) cg_add_dep(g, id, ra);
        if (rb != CAUSAL_NONE) cg_add_dep(g, id, rb);
        if (va != CAUSAL_NONE) cg_note_var_read(g, env, va, id);
        if (vb != CAUSAL_NONE) cg_note_var_read(g, env, vb, id);
        if (va == CAUSAL_NONE && env->last_mem_write != CAUSAL_NONE && env->last_mem_write < id) {
            cg_add_dep(g, id, env->last_mem_write);
        }
        cg_bitset_set(env->mem_readers, id);
        return id;
    }
    case SEED_OP_SELECT:
    case SEED_OP_MUL_SHR:
    case SEED_OP_PERIOD_MUL:
    case SEED_OP_SLICE_SUB: {
        uint32_t va = CAUSAL_NONE;
        uint32_t vb = CAUSAL_NONE;
        uint32_t vc = CAUSAL_NONE;
        uint32_t ra = cg_visit(u, g, env, sn->a, nd, &va);
        uint32_t rb = cg_visit(u, g, env, sn->b, nd, &vb);
        uint32_t rc = cg_visit(u, g, env, sn->c, nd, &vc);
        uint32_t id = cg_new_node(g, skel_idx, sn->op, 0U);
        if (id == CAUSAL_NONE) {
            return CAUSAL_NONE;
        }
        cg_apply_barrier_before(g, env, id);
        if (ra != CAUSAL_NONE) cg_add_dep(g, id, ra);
        if (rb != CAUSAL_NONE) cg_add_dep(g, id, rb);
        if (rc != CAUSAL_NONE) cg_add_dep(g, id, rc);
        if (va != CAUSAL_NONE) cg_note_var_read(g, env, va, id);
        if (vb != CAUSAL_NONE) cg_note_var_read(g, env, vb, id);
        if (vc != CAUSAL_NONE) cg_note_var_read(g, env, vc, id);
        return id;
    }
    default: {
        /* Binary pure/ALU ops (ADD, SUB, MUL, XOR, SHL, CMP, FWHT_STEP, CONVOLVE, MUX, etc.) */
        uint32_t va = CAUSAL_NONE;
        uint32_t vb = CAUSAL_NONE;
        uint32_t ra = cg_visit(u, g, env, sn->a, nd, &va);
        uint32_t rb = cg_visit(u, g, env, sn->b, nd, &vb);
        uint32_t id = cg_new_node(g, skel_idx, sn->op, 0U);
        if (id == CAUSAL_NONE) {
            return CAUSAL_NONE;
        }
        cg_apply_barrier_before(g, env, id);
        if (ra != CAUSAL_NONE) cg_add_dep(g, id, ra);
        if (rb != CAUSAL_NONE) cg_add_dep(g, id, rb);
        if (va != CAUSAL_NONE) cg_note_var_read(g, env, va, id);
        if (vb != CAUSAL_NONE) cg_note_var_read(g, env, vb, id);
        return id;
    }
    }
}

static bool cg_kuhn_dfs(const causal_graph_t *g, uint32_t u_idx) {
    uint32_t n = g->node_count;
    if (u_idx >= n) {
        return false;
    }
    for (uint32_t v = 0U; v < n; ++v) {
        if (v > u_idx && cg_bitset_test(g->nodes[v].reach, u_idx) && g_causal_seen[v] == 0U) {
            g_causal_seen[v] = 1U;
            if (g_causal_match_r[v] == CAUSAL_NONE || cg_kuhn_dfs(g, g_causal_match_r[v])) {
                g_causal_match_r[v] = u_idx;
                return true;
            }
        }
    }
    return false;
}

static void cg_analyze_graph(causal_graph_t *g) {
    uint32_t n = g->node_count;
    g->depth = 0U;
    g->strata_width = 0U;
    g->max_width = 0U;
    g->commutable_pairs = 0U;

    if (n == 0U) {
        return;
    }

    /* Compute clockless wavefront strata: level[i] = 0 or 1 + max(level[pred]) */
    for (uint32_t i = 0U; i < n; ++i) {
        uint32_t max_pred_lvl = 0U;
        bool has_pred = false;
        for (uint32_t p = 0U; p < i; ++p) {
            if (cg_bitset_test(g->nodes[i].reach, p)) {
                if (!has_pred || g->nodes[p].level > max_pred_lvl) {
                    max_pred_lvl = g->nodes[p].level;
                    has_pred = true;
                }
            }
        }
        uint32_t lvl = has_pred ? (max_pred_lvl + 1U) : 0U;
        g->nodes[i].level = lvl;
        if (lvl < CAUSAL_MAX_NODES) {
            g->strata_counts[lvl] = g->strata_counts[lvl] + 1U;
            if (g->strata_counts[lvl] > g->strata_width) {
                g->strata_width = g->strata_counts[lvl];
            }
        }
        if (lvl + 1U > g->depth) {
            g->depth = lvl + 1U;
        }
    }

    /* Verify strict wavefront monotonicity invariant: p < i => level[p] < level[i] */
    for (uint32_t i = 0U; i < n; ++i) {
        for (uint32_t p = 0U; p < i; ++p) {
            if (cg_bitset_test(g->nodes[i].reach, p) &&
                g->nodes[p].level >= g->nodes[i].level) {
                g->strict_fail = 1U;
            }
        }
    }

    /* Count exact commutable unordered pairs (i < j) with i not in reach[j] */
    uint32_t comm = 0U;
    for (uint32_t j = 0U; j < n; ++j) {
        for (uint32_t i = 0U; i < j; ++i) {
            if (!cg_bitset_test(g->nodes[j].reach, i)) {
                comm = comm + 1U;
            }
        }
    }
    g->commutable_pairs = comm;

    /* Exact maximum antichain via Dilworth's theorem: max_antichain = N - max_matching */
    for (uint32_t v = 0U; v < n; ++v) {
        g_causal_match_r[v] = CAUSAL_NONE;
    }
    uint32_t matching = 0U;
    for (uint32_t u_idx = 0U; u_idx < n; ++u_idx) {
        for (uint32_t v = 0U; v < n; ++v) {
            g_causal_seen[v] = 0U;
        }
        if (cg_kuhn_dfs(g, u_idx)) {
            matching = matching + 1U;
        }
    }
    g->max_width = (matching <= n) ? (n - matching) : g->strata_width;
    if (g->max_width < g->strata_width) {
        g->max_width = g->strata_width;
    }
    /* Pigeonhole sanity check: ops <= depth * max_width */
    uint64_t bound = (uint64_t)g->depth * (uint64_t)g->max_width;
    if ((uint64_t)n > bound) {
        g->strict_fail = 1U;
    }
}

static void cg_emit_dot_fn(const char *fn_name, const causal_graph_t *g, seed_buf_t *dot) {
    seed_buf_puts(dot, "  subgraph cluster_");
    seed_buf_puts(dot, fn_name);
    seed_buf_puts(dot, " {\n");
    seed_buf_puts(dot, "    label=\"");
    seed_buf_puts(dot, fn_name);
    seed_buf_puts(dot, " (ops=");
    seed_buf_put_u64(dot, (uint64_t)g->node_count);
    seed_buf_puts(dot, " depth=");
    seed_buf_put_u64(dot, (uint64_t)g->depth);
    seed_buf_puts(dot, " width=");
    seed_buf_put_u64(dot, (uint64_t)g->max_width);
    seed_buf_puts(dot, ")\";\n");

    for (uint32_t i = 0U; i < g->node_count; ++i) {
        const causal_node_t *cn = &g->nodes[i];
        seed_buf_puts(dot, "    ");
        seed_buf_puts(dot, fn_name);
        seed_buf_putc(dot, '_');
        seed_buf_put_u64(dot, (uint64_t)i);
        seed_buf_puts(dot, " [label=\"");
        seed_buf_puts(dot, cg_op_name(cn->op));
        seed_buf_puts(dot, "\\nL");
        seed_buf_put_u64(dot, (uint64_t)cn->level);
        seed_buf_puts(dot, "\"");
        if (cn->is_barrier != 0U) {
            seed_buf_puts(dot, " shape=box style=filled fillcolor=\"#ffdddd\"");
        } else {
            seed_buf_puts(dot, " shape=ellipse");
        }
        seed_buf_puts(dot, "];\n");
    }

    /* Group nodes by clockless wavefront stratum level[node] */
    for (uint32_t lvl = 0U; lvl < g->depth; ++lvl) {
        seed_buf_puts(dot, "    { rank=same;");
        for (uint32_t i = 0U; i < g->node_count; ++i) {
            if (g->nodes[i].level == lvl) {
                seed_buf_putc(dot, ' ');
                seed_buf_puts(dot, fn_name);
                seed_buf_putc(dot, '_');
                seed_buf_put_u64(dot, (uint64_t)i);
                seed_buf_putc(dot, ';');
            }
        }
        seed_buf_puts(dot, " }\n");
    }

    for (uint32_t i = 0U; i < g->node_count; ++i) {
        for (uint32_t p = 0U; p < i; ++p) {
            if (cg_bitset_test(g->nodes[i].dir_pred, p)) {
                seed_buf_puts(dot, "    ");
                seed_buf_puts(dot, fn_name);
                seed_buf_putc(dot, '_');
                seed_buf_put_u64(dot, (uint64_t)p);
                seed_buf_puts(dot, " -> ");
                seed_buf_puts(dot, fn_name);
                seed_buf_putc(dot, '_');
                seed_buf_put_u64(dot, (uint64_t)i);
                seed_buf_puts(dot, ";\n");
            }
        }
    }
    seed_buf_puts(dot, "  }\n");
}

static bool cg_write_file(const char *path, const char *data, size_t len) {
    FILE *fp = fopen(path, "wb");
    if (!fp) {
        return false;
    }
    size_t w = fwrite(data, 1U, len, fp);
    fclose(fp);
    return w == len;
}

int seed_causal_cli_main(uint32_t argc, char **argv) {
    if (!argv || argc < 2U || argc > 64U) {
        puts("Usage: seed causal <in.seed> [--dot <out.dot>] [--strict]");
        return 1;
    }
    const char *in_path = argv[1];
    const char *dot_path = NULL;
    bool strict = false;

    for (uint32_t i = 2U; i < argc; ++i) {
        if (!argv[i]) {
            continue;
        }
        if (seed_streq(argv[i], "--strict")) {
            strict = true;
        } else if (seed_streq(argv[i], "--dot") && i + 1U < argc) {
            dot_path = argv[i + 1U];
            i = i + 1U;
        } else {
            fprintf(stderr, "ERROR: unknown flag %s\n", argv[i]);
            return 1;
        }
    }

    if (!seed_parse_file_with_imports(&g_causal_unit, in_path)) {
        if (g_causal_unit.diag_count == 0U) {
            fprintf(stderr, "E0100 causal:0 cannot read %s\n", in_path);
            return 1;
        }
        seed_buf_t db;
        seed_buf_init(&db, g_causal_diag, sizeof(g_causal_diag));
        seed_diag_format_agent(&g_causal_unit, &db);
        fputs(g_causal_diag, stderr);
        return 2;
    }
    (void)seed_air_check_and_erase(&g_causal_unit);
    if (g_causal_unit.diag_count > 0U) {
        seed_buf_t db;
        seed_buf_init(&db, g_causal_diag, sizeof(g_causal_diag));
        seed_diag_format_agent(&g_causal_unit, &db);
        fputs(g_causal_diag, stderr);
        return 2;
    }

    seed_buf_t dot;
    seed_buf_init(&dot, g_causal_dot, sizeof(g_causal_dot));
    if (dot_path) {
        seed_buf_puts(&dot, "digraph seed_causal {\n");
        seed_buf_puts(&dot, "  rankdir=TB;\n");
    }

    uint32_t fn_analyzed = 0U;
    uint32_t sum_ops = 0U;
    uint32_t max_depth = 0U;
    uint32_t global_max_width = 0U;
    uint32_t sum_comm = 0U;
    uint32_t sum_barriers = 0U;
    uint32_t strict_errors = 0U;

    for (uint32_t fi = 0U; fi < g_causal_unit.fn_count; ++fi) {
        const seed_fn_decl_t *fn = &g_causal_unit.fns[fi];
        if (fn->is_test || fn->is_prop) {
            continue;
        }
        char fname[SEED_MAX_IDENT];
        seed_sym_read(&g_causal_unit, fn->name_sym, fname, sizeof(fname));

        cg_graph_init(&g_causal_g);
        cg_env_init(&g_causal_env);
        (void)cg_visit(&g_causal_unit, &g_causal_g, &g_causal_env, fn->body_root, 0U, NULL);
        cg_analyze_graph(&g_causal_g);

        if (g_causal_g.truncated != 0U || g_causal_g.strict_fail != 0U) {
            strict_errors = strict_errors + 1U;
        }

        fn_analyzed = fn_analyzed + 1U;
        sum_ops = sum_ops + g_causal_g.node_count;
        if (g_causal_g.depth > max_depth) {
            max_depth = g_causal_g.depth;
        }
        if (g_causal_g.max_width > global_max_width) {
            global_max_width = g_causal_g.max_width;
        }
        sum_comm = sum_comm + g_causal_g.commutable_pairs;
        sum_barriers = sum_barriers + g_causal_g.barriers;

        printf("CAUSAL_FN fn=%s ops=%u depth=%u max_width=%u commutable=%u barriers=%u\n",
               fname, g_causal_g.node_count, g_causal_g.depth, g_causal_g.max_width,
               g_causal_g.commutable_pairs, g_causal_g.barriers);

        if (dot_path) {
            cg_emit_dot_fn(fname, &g_causal_g, &dot);
        }
    }

    printf("CAUSAL_SUMMARY fns=%u ops=%u max_depth=%u max_width=%u commutable=%u barriers=%u\n",
           fn_analyzed, sum_ops, max_depth, global_max_width, sum_comm, sum_barriers);

    if (dot_path) {
        seed_buf_puts(&dot, "}\n");
        if (dot.overflow || !cg_write_file(dot_path, g_causal_dot, dot.len)) {
            fprintf(stderr, "ERROR: cannot write dot output %s\n", dot_path);
            return 1;
        }
    }

    if (strict && strict_errors > 0U) {
        fprintf(stderr, "E0902 causal:0 strict invariant violation count=%u\n", strict_errors);
        return 2;
    }
    return 0;
}
