/* SPDX-License-Identifier: MIT */
#include "seed_common.h"

/* ============================================================================
 * SEED_EMIT_LEAN — On-Demand Pure-Init Lean 4 Spec Emitter v1.0 (`seed verify`)
 * ============================================================================
 * Only invoked by `seed verify` / `seed emit-lean` (daily `seed build` stays
 * 100% Zero-Lean). Emits zero-import, zero-.olean Pure-Init Lean 4 definitions
 * compatible with `lean -DwarningAsError=true`,
 * `auditor lean --pure-init --no-olean --strict`, and `seed audit-lean --strict`.
 *
 * v1.0 supports:
 *   - Pure scalar/bitwise/comparison/match/if/let/call kernels
 *   - `step(MAX [, limit]) i [where <cond>] { ... }` via structural `fuel : Nat`
 *   - `Slice<T>` & `Arena<N>` (`slice_len`, `subslice`, `slice_of`, `index_get`,
 *     `index_set`, `slice_copy`, `slice_load_u32_le`, `slice_load_u64_le`,
 *     `slice_store_u32_le`) with backward `uint64_t` liveness for zero warnings
 * ============================================================================ */

static uint8_t g_lean_local_slice[64];
static uint8_t g_lean_local_elem[64];
static uint32_t g_lean_local_struct[64];
static uint8_t g_lean_skipped[SEED_MAX_FNS];
static uint32_t g_lean_cur_fi = 0U;
static char g_lean_fn_body[32768];

static uint32_t lean_find_type_idx_by_sym(const seed_unit_t *u, uint32_t sym) {
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, sym, target, sizeof(target));
    for (uint32_t ti = 0U; ti < u->type_count; ++ti) {
        char tn[SEED_MAX_IDENT];
        seed_sym_read(u, u->types[ti].name_sym, tn, sizeof(tn));
        if (seed_streq(tn, target) && !u->types[ti].is_alias) {
            return ti;
        }
    }
    return UINT32_C(0xFFFFFFFF);
}

static uint32_t lean_param_struct_idx(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t pi) {
    if (!u || !fn || pi >= fn->param_count) return UINT32_C(0xFFFFFFFF);
    uint32_t ti = fn->params[pi].type_idx;
    if (ti < u->type_count && !u->types[ti].is_alias) return ti;
    uint32_t sl = fn->params[pi].slot_idx;
    if (sl < u->slot_count) {
        const seed_slot_rec_t *s = &u->slots[sl];
        if ((s->type_kind == (uint8_t)SEED_TY_STRUCT || s->type_kind == (uint8_t)SEED_TY_CELL64) &&
            s->aux < u->type_count && !u->types[s->aux].is_alias) {
            return s->aux;
        }
    }
    return UINT32_C(0xFFFFFFFF);
}

static uint32_t lean_var_struct_idx(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t lidx) {
    if (!u || !fn) return UINT32_C(0xFFFFFFFF);
    if (lidx < fn->param_count) return lean_param_struct_idx(u, fn, lidx);
    return (lidx < 64U) ? g_lean_local_struct[lidx] : UINT32_C(0xFFFFFFFF);
}

static uint64_t lean_field_mask(const seed_unit_t *u, uint32_t ti, uint32_t fsym,
                                bool *out_found, bool *out_is_vec) {
    *out_found = false;
    *out_is_vec = false;
    if (!u || ti >= u->type_count) return UINT64_C(0xFFFFFFFFFFFFFFFF);
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, fsym, target, sizeof(target));
    const seed_type_decl_t *td = &u->types[ti];
    for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
        char fn[SEED_MAX_IDENT];
        seed_sym_read(u, td->fields[fi].name_sym, fn, sizeof(fn));
        if (seed_streq(fn, target)) {
            *out_found = true;
            if (td->fields[fi].type_kind == (uint8_t)SEED_TY_VECTOR) {
                *out_is_vec = true;
                return UINT64_C(0);
            }
            uint32_t sz = td->fields[fi].byte_size;
            if (sz == 1U) return UINT64_C(0xFF);
            if (sz == 2U) return UINT64_C(0xFFFF);
            if (sz == 4U) return UINT64_C(0xFFFFFFFF);
            return UINT64_C(0xFFFFFFFFFFFFFFFF);
        }
    }
    return UINT64_C(0xFFFFFFFFFFFFFFFF);
}

static uint32_t lean_struct_lit_idx(const seed_unit_t *u, const seed_skel_node_t *n) {
    if (!u || !n || n->op != SEED_OP_STRUCT_LIT) return UINT32_C(0xFFFFFFFF);
    if ((n->flags & 1U) != 0U && n->slot_idx < u->type_count && !u->types[n->slot_idx].is_alias) {
        return n->slot_idx;
    }
    return lean_find_type_idx_by_sym(u, n->a);
}

static uint32_t lean_expr_struct_idx(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                     uint32_t node, uint32_t depth) {
    if (!u || !fn || node == 0U || node >= u->skel_count || depth > 64U) {
        return UINT32_C(0xFFFFFFFF);
    }
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_STRUCT_LIT) return lean_struct_lit_idx(u, n);
    if (n->op == SEED_OP_BVAR) return lean_var_struct_idx(u, fn, n->a);
    if (n->op == SEED_OP_CALL) {
        char cname[SEED_MAX_IDENT];
        seed_sym_read(u, n->a, cname, sizeof(cname));
        for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
            if (u->fns[fi].is_test || u->fns[fi].is_prop) continue;
            char fn_n[SEED_MAX_IDENT];
            seed_sym_read(u, u->fns[fi].name_sym, fn_n, sizeof(fn_n));
            if (seed_streq(fn_n, cname)) {
                return seed_fn_ret_struct_idx(u, &u->fns[fi]);
            }
        }
        return UINT32_C(0xFFFFFFFF);
    }
    if (n->op == SEED_OP_IF) {
        uint32_t t = lean_expr_struct_idx(u, fn, n->b, depth + 1U);
        return (t < u->type_count) ? t : lean_expr_struct_idx(u, fn, n->c & 0xFFFFU, depth + 1U);
    }
    if (n->op == SEED_OP_MATCH) {
        uint32_t cur = n->b;
        uint32_t g = 0U;
        while (cur > 0U && cur < u->skel_count && g < 64U) {
            const seed_skel_node_t *arm = &u->skel[cur];
            if (arm->op != SEED_OP_MATCH_ARM) break;
            uint32_t t = lean_expr_struct_idx(u, fn, arm->b, depth + 1U);
            if (t < u->type_count) return t;
            cur = arm->c;
            g++;
        }
        return UINT32_C(0xFFFFFFFF);
    }
    if (n->op == SEED_OP_BLOCK) return lean_expr_struct_idx(u, fn, n->b, depth + 1U);
    if (n->op == SEED_OP_NOP) return lean_expr_struct_idx(u, fn, n->a, depth + 1U);
    if (n->op == SEED_OP_PROVIDE_SCOPE) return lean_expr_struct_idx(u, fn, n->c, depth + 1U);
    return UINT32_C(0xFFFFFFFF);
}

static void emit_lean_struct_name(const seed_unit_t *u, uint32_t ti, seed_buf_t *out) {
    char tn[SEED_MAX_IDENT];
    seed_sym_read(u, u->types[ti].name_sym, tn, sizeof(tn));
    seed_buf_puts(out, "SeedPod_");
    seed_buf_puts(out, tn);
}

static void emit_lean_default_val(const seed_unit_t *u, uint32_t struct_ti, seed_buf_t *out) {
    if (struct_ti < u->type_count && !u->types[struct_ti].is_alias) {
        seed_buf_puts(out, "({} : ");
        emit_lean_struct_name(u, struct_ti, out);
        seed_buf_putc(out, ')');
    } else {
        seed_buf_puts(out, "(0 : UInt64)");
    }
}

static uint64_t lean_bit(uint32_t lidx) {
    return (lidx < 64U) ? (UINT64_C(1) << lidx) : UINT64_C(0);
}

static uint64_t lean_elem_mask(uint8_t et) {
    if (et == (uint8_t)SEED_TY_U32 || et == (uint8_t)SEED_TY_I32) {
        return UINT64_C(0xFFFFFFFF);
    }
    if (et == (uint8_t)SEED_TY_U16 || et == (uint8_t)SEED_TY_I16) {
        return UINT64_C(0xFFFF);
    }
    if (et == (uint8_t)SEED_TY_U64 || et == (uint8_t)SEED_TY_I64 ||
        et == (uint8_t)SEED_TY_U128 || et == (uint8_t)SEED_TY_I128) {
        return UINT64_C(0xFFFFFFFFFFFFFFFF);
    }
    return UINT64_C(0xFF);
}

static bool lean_is_ident_ch(uint8_t c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
           (c >= '0' && c <= '9') || c == '_';
}

static bool lean_body_mentions_ident(const char *body, const char *ident) {
    if (!body || !ident || ident[0] == '\0') return false;
    size_t ilen = 0U;
    while (ident[ilen] != '\0') ilen++;
    size_t i = 0U;
    while (body[i] != '\0') {
        if (lean_is_ident_ch((uint8_t)body[i])) {
            size_t st = i;
            while (body[i] != '\0' && lean_is_ident_ch((uint8_t)body[i])) i++;
            if (i - st == ilen) {
                bool eq = true;
                for (size_t k = 0U; k < ilen; ++k) {
                    if (body[st + k] != ident[k]) {
                        eq = false;
                        break;
                    }
                }
                if (eq) return true;
            }
        } else {
            i++;
        }
    }
    return false;
}

static bool lean_var_is_slice(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t lidx) {
    if (!u || !fn) return false;
    if (lidx < fn->param_count) {
        uint32_t sl = fn->params[lidx].slot_idx;
        if (sl < u->slot_count) {
            uint8_t tk = u->slots[sl].type_kind;
            return tk == (uint8_t)SEED_TY_SLICE || tk == (uint8_t)SEED_TY_ARENA;
        }
        return false;
    }
    return lidx < 64U && g_lean_local_slice[lidx] != 0U;
}

static uint8_t lean_var_elem(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t lidx) {
    if (!u || !fn) return (uint8_t)SEED_TY_U8;
    if (lidx < fn->param_count) {
        uint32_t sl = fn->params[lidx].slot_idx;
        if (sl < u->slot_count && u->slots[sl].type_kind == (uint8_t)SEED_TY_SLICE) {
            return (u->slots[sl].pad0 > 0U) ? u->slots[sl].pad0 : (uint8_t)SEED_TY_U8;
        }
        return (uint8_t)SEED_TY_U8;
    }
    if (lidx < 64U && g_lean_local_elem[lidx] > 0U) return g_lean_local_elem[lidx];
    return (uint8_t)SEED_TY_U8;
}

static uint8_t lean_expr_slice_elem(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t node,
                                    uint32_t depth) {
    if (!u || !fn || node == 0U || node >= u->skel_count || depth > 64U) return 0U;
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_NOP) return lean_expr_slice_elem(u, fn, n->a, depth + 1U);
    if (n->op == SEED_OP_BVAR) {
        return lean_var_is_slice(u, fn, n->a) ? lean_var_elem(u, fn, n->a) : 0U;
    }
    if (n->op == SEED_OP_SLICE_SUB) return lean_expr_slice_elem(u, fn, n->a, depth + 1U);
    if (n->op == SEED_OP_SLICE_FROM) {
        uint8_t et = lean_expr_slice_elem(u, fn, n->a, depth + 1U);
        return (et > 0U) ? et : (uint8_t)SEED_TY_U8;
    }
    return 0U;
}

static bool lean_unpack_slice_copy(const seed_unit_t *u, const seed_skel_node_t *n,
                                   uint32_t *dst_off, uint32_t *src, uint32_t *src_off,
                                   uint32_t *len) {
    *dst_off = 0U;
    *src = 0U;
    *src_off = 0U;
    *len = 0U;
    if (!u || !n || n->op != SEED_OP_SLICE_COPY) return false;
    uint32_t cur = n->b;
    uint32_t vals[4] = {0U, 0U, 0U, 0U};
    uint32_t i = 0U;
    while (cur > 0U && cur < u->skel_count && i < 4U) {
        if (u->skel[cur].op == SEED_OP_ARG) {
            vals[i++] = u->skel[cur].a;
            cur = u->skel[cur].b;
        } else {
            vals[i++] = cur;
            break;
        }
    }
    *dst_off = vals[0];
    *src = vals[1];
    *src_off = vals[2];
    *len = vals[3];
    return i == 4U;
}

static void lean_step_unpack(const seed_unit_t *u, const seed_skel_node_t *n,
                             bool *has_lim, uint32_t *lim_expr,
                             bool *has_where, uint32_t *where_expr,
                             uint32_t *body_node, uint32_t *loop_lidx) {
    *has_lim = (n->flags & 1U) != 0U && n->slot_idx > 0U;
    *lim_expr = *has_lim ? (uint32_t)n->slot_idx : 0U;
    *has_where = (n->flags & 2U) != 0U && n->b > 0U && n->b < u->skel_count &&
                 u->skel[n->b].op == SEED_OP_ARG;
    *where_expr = *has_where ? u->skel[n->b].a : 0U;
    *body_node = *has_where ? u->skel[n->b].b : n->b;
    *loop_lidx = n->c & 0xFFFFU;
}

static uint32_t lean_flatten_block(const seed_unit_t *u, uint32_t node, uint32_t *stmts,
                                   uint32_t max_stmts) {
    if (!u || node == 0U || node >= u->skel_count || max_stmts == 0U) return 0U;
    uint32_t rev[256];
    uint32_t rc = 0U;
    uint32_t cur = node;
    while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK && rc < 255U) {
        rev[rc++] = u->skel[cur].b;
        cur = u->skel[cur].a;
    }
    if (cur > 0U && cur < u->skel_count) rev[rc++] = cur;
    uint32_t oc = 0U;
    for (uint32_t i = rc; i > 0U && oc < max_stmts; --i) {
        stmts[oc++] = rev[i - 1U];
    }
    return oc;
}

static int32_t lean_find_fn_idx(const seed_unit_t *u, uint32_t name_sym) {
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        if (u->fns[fi].name_sym == name_sym) return (int32_t)fi;
    }
    return -1;
}

typedef struct {
    bool ashr;
    bool sym_shr;
    bool mul_shr;
    bool add_sat;
    bool sub_sat;
    bool clz;
    bool ctz;
    bool popcnt;
    bool rot;
    bool select;
    bool slice;
    bool slice_copy;
    bool slice_load32;
    bool slice_load64;
    bool slice_store32;
    bool slice_store64;
} lean_helpers_t;

static void scan_helpers_needed(const seed_unit_t *u, uint32_t node, uint32_t depth,
                                lean_helpers_t *h) {
    if (!u || node == 0U || node >= u->skel_count || depth > 128U) return;
    const seed_skel_node_t *n = &u->skel[node];
    switch ((seed_op_t)n->op) {
    case SEED_OP_ASHR: h->ashr = true; break;
    case SEED_OP_SYM_SHR: h->sym_shr = true; break;
    case SEED_OP_MUL_SHR: h->mul_shr = true; break;
    case SEED_OP_ADD_SAT: h->add_sat = true; break;
    case SEED_OP_SUB_SAT: h->sub_sat = true; break;
    case SEED_OP_CLZ: h->clz = true; break;
    case SEED_OP_CTZ: h->ctz = true; break;
    case SEED_OP_POPCNT: h->popcnt = true; break;
    case SEED_OP_ROTL:
    case SEED_OP_ROTR: h->rot = true; break;
    case SEED_OP_SELECT: h->select = true; break;
    case SEED_OP_SLICE_LEN:
    case SEED_OP_SLICE_SUB:
    case SEED_OP_SLICE_FROM:
    case SEED_OP_INDEX_GET:
    case SEED_OP_INDEX_SET: h->slice = true; break;
    case SEED_OP_SLICE_COPY: h->slice = true; h->slice_copy = true; break;
    case SEED_OP_SLICE_LOAD_U32: h->slice = true; h->slice_load32 = true; break;
    case SEED_OP_SLICE_LOAD_U64: h->slice = true; h->slice_load64 = true; break;
    case SEED_OP_SLICE_STORE_U32: h->slice = true; h->slice_store32 = true; break;
    case SEED_OP_SLICE_STORE_U64: h->slice = true; h->slice_store64 = true; break;
    default: break;
    }

    if (n->op == SEED_OP_CONST || n->op == SEED_OP_BOOL || n->op == SEED_OP_BVAR ||
        n->op == SEED_OP_FN_REF || n->op == SEED_OP_BARRIER || n->op == SEED_OP_ENTROPY) {
        return;
    }
    if (n->op == SEED_OP_MATCH) {
        scan_helpers_needed(u, n->a, depth + 1U, h);
        scan_helpers_needed(u, n->b, depth + 1U, h);
        return;
    }
    if (n->op == SEED_OP_MATCH_ARM) {
        if ((n->flags & 8U) != 0U) scan_helpers_needed(u, n->a, depth + 1U, h);
        scan_helpers_needed(u, n->b, depth + 1U, h);
        scan_helpers_needed(u, n->c, depth + 1U, h);
        return;
    }
    if (n->op == SEED_OP_PROVIDE_SCOPE) {
        scan_helpers_needed(u, n->b, depth + 1U, h);
        scan_helpers_needed(u, n->c, depth + 1U, h);
        return;
    }
    if (n->op == SEED_OP_CALL) {
        scan_helpers_needed(u, n->b, depth + 1U, h);
        return;
    }
    if (n->op == SEED_OP_ARG) {
        scan_helpers_needed(u, n->a, depth + 1U, h);
        scan_helpers_needed(u, n->b, depth + 1U, h);
        return;
    }
    if (n->op == SEED_OP_IF) {
        scan_helpers_needed(u, n->a, depth + 1U, h);
        scan_helpers_needed(u, n->b, depth + 1U, h);
        scan_helpers_needed(u, n->c & 0xFFFFU, depth + 1U, h);
        return;
    }
    if (n->op == SEED_OP_MUL_SHR || n->op == SEED_OP_SELECT ||
        n->op == SEED_OP_SLICE_SUB || n->op == SEED_OP_INDEX_SET ||
        n->op == SEED_OP_SLICE_STORE_U32 || n->op == SEED_OP_SLICE_STORE_U64) {
        scan_helpers_needed(u, n->a, depth + 1U, h);
        scan_helpers_needed(u, n->b, depth + 1U, h);
        scan_helpers_needed(u, n->c, depth + 1U, h);
        return;
    }
    if (n->op == SEED_OP_STEP) {
        bool has_lim = false, has_where = false;
        uint32_t lim_expr = 0U, where_expr = 0U, body_node = 0U, loop_lidx = 0U;
        lean_step_unpack(u, n, &has_lim, &lim_expr, &has_where, &where_expr, &body_node,
                         &loop_lidx);
        if (has_lim) scan_helpers_needed(u, lim_expr, depth + 1U, h);
        if (has_where) scan_helpers_needed(u, where_expr, depth + 1U, h);
        scan_helpers_needed(u, body_node, depth + 1U, h);
        return;
    }
    if (n->op == SEED_OP_STRUCT_LIT) {
        uint32_t st_idx = lean_struct_lit_idx(u, n);
        uint32_t cur = n->b;
        uint32_t g = 0U;
        while (cur > 0U && cur < u->skel_count && g < SEED_MAX_FIELDS) {
            const seed_skel_node_t *arg = &u->skel[cur];
            if (arg->op != SEED_OP_ARG) break;
            bool found = false, is_vec = false;
            (void)lean_field_mask(u, st_idx, arg->c, &found, &is_vec);
            if (!is_vec) scan_helpers_needed(u, arg->a, depth + 1U, h);
            cur = arg->b;
            g++;
        }
        return;
    }
    if (n->op == SEED_OP_FIELD_GET) {
        scan_helpers_needed(u, n->a, depth + 1U, h);
        return;
    }
    if (n->op == SEED_OP_FIELD_SET) {
        scan_helpers_needed(u, n->a, depth + 1U, h);
        scan_helpers_needed(u, n->c, depth + 1U, h);
        return;
    }
    if (n->op == SEED_OP_NOP || n->op == SEED_OP_NEG || n->op == SEED_OP_BNOT ||
        n->op == SEED_OP_LNOT || n->op == SEED_OP_CLZ || n->op == SEED_OP_CTZ ||
        n->op == SEED_OP_POPCNT || n->op == SEED_OP_RESCALE ||
        n->op == SEED_OP_SLICE_LEN) {
        scan_helpers_needed(u, n->a, depth + 1U, h);
        return;
    }
    if (n->op == SEED_OP_LET) {
        if (n->slot_idx > 0U && n->slot_idx < u->slot_count &&
            (u->slots[n->slot_idx].type_kind == (uint8_t)SEED_TY_ARENA ||
             u->slots[n->slot_idx].type_kind == (uint8_t)SEED_TY_SLICE)) {
            h->slice = true;
        }
        scan_helpers_needed(u, n->b, depth + 1U, h);
        return;
    }
    scan_helpers_needed(u, n->a, depth + 1U, h);
    scan_helpers_needed(u, n->b, depth + 1U, h);
}

static bool lean_node_unsupported(const seed_unit_t *u, uint32_t node, uint32_t depth,
                                  bool check_calls) {
    if (!u || node == 0U || node >= u->skel_count || depth > 128U) return false;
    const seed_skel_node_t *n = &u->skel[node];
    switch ((seed_op_t)n->op) {
    case SEED_OP_ARRAY_LIT:
    case SEED_OP_BARRIER:
    case SEED_OP_LIFT3_FWD:
    case SEED_OP_LIFT3_INV:
    case SEED_OP_FWHT_STEP:
    case SEED_OP_RESCALE:
    case SEED_OP_CONVOLVE:
    case SEED_OP_OBSERVE:
    case SEED_OP_ENTROPY:
    case SEED_OP_SUPERPOS_PROJ:
        return true;
    case SEED_OP_STRUCT_LIT: {
        uint32_t st_idx = lean_struct_lit_idx(u, n);
        if (st_idx >= u->type_count) return true;
        uint32_t cur = n->b;
        uint32_t g = 0U;
        while (cur > 0U && cur < u->skel_count && g < SEED_MAX_FIELDS) {
            const seed_skel_node_t *arg = &u->skel[cur];
            if (arg->op != SEED_OP_ARG) break;
            bool found = false, is_vec = false;
            (void)lean_field_mask(u, st_idx, arg->c, &found, &is_vec);
            if (!is_vec && lean_node_unsupported(u, arg->a, depth + 1U, check_calls)) {
                return true;
            }
            cur = arg->b;
            g++;
        }
        return false;
    }
    case SEED_OP_FIELD_GET:
        return lean_node_unsupported(u, n->a, depth + 1U, check_calls);
    case SEED_OP_FIELD_SET:
        return lean_node_unsupported(u, n->a, depth + 1U, check_calls) ||
               lean_node_unsupported(u, n->c, depth + 1U, check_calls);
    case SEED_OP_CONST:
    case SEED_OP_BOOL:
    case SEED_OP_BVAR:
    case SEED_OP_FN_REF:
        return false;
    case SEED_OP_CALL: {
        if (check_calls) {
            int32_t cfi = lean_find_fn_idx(u, n->a);
            if (cfi < 0 || (uint32_t)cfi >= SEED_MAX_FNS || g_lean_skipped[(uint32_t)cfi] != 0U) {
                return true;
            }
            const seed_fn_decl_t *cfn = &u->fns[(uint32_t)cfi];
            for (uint32_t pi = 0U; pi < cfn->param_count; ++pi) {
                uint32_t sl = cfn->params[pi].slot_idx;
                if (cfn->params[pi].is_mut && sl < u->slot_count &&
                    u->slots[sl].type_kind == (uint8_t)SEED_TY_SLICE) {
                    return true;
                }
            }
        }
        return lean_node_unsupported(u, n->b, depth + 1U, check_calls);
    }
    case SEED_OP_LET:
        if (n->slot_idx > 0U && n->slot_idx < u->slot_count) {
            uint8_t tk = u->slots[n->slot_idx].type_kind;
            if (tk == (uint8_t)SEED_TY_VECTOR) {
                return true;
            }
        }
        return lean_node_unsupported(u, n->b, depth + 1U, check_calls);
    case SEED_OP_STEP: {
        bool has_lim = false, has_where = false;
        uint32_t lim_expr = 0U, where_expr = 0U, body_node = 0U, loop_lidx = 0U;
        lean_step_unpack(u, n, &has_lim, &lim_expr, &has_where, &where_expr, &body_node,
                         &loop_lidx);
        return (has_lim && lean_node_unsupported(u, lim_expr, depth + 1U, check_calls)) ||
               (has_where && lean_node_unsupported(u, where_expr, depth + 1U, check_calls)) ||
               lean_node_unsupported(u, body_node, depth + 1U, check_calls);
    }
    case SEED_OP_IF:
        return lean_node_unsupported(u, n->a, depth + 1U, check_calls) ||
               lean_node_unsupported(u, n->b, depth + 1U, check_calls) ||
               lean_node_unsupported(u, n->c & 0xFFFFU, depth + 1U, check_calls);
    case SEED_OP_MATCH:
        return lean_node_unsupported(u, n->a, depth + 1U, check_calls) ||
               lean_node_unsupported(u, n->b, depth + 1U, check_calls);
    case SEED_OP_MATCH_ARM:
        return ((n->flags & 8U) != 0U && lean_node_unsupported(u, n->a, depth + 1U, check_calls)) ||
               lean_node_unsupported(u, n->b, depth + 1U, check_calls) ||
               lean_node_unsupported(u, n->c, depth + 1U, check_calls);
    case SEED_OP_PROVIDE_SCOPE:
        return lean_node_unsupported(u, n->b, depth + 1U, check_calls) ||
               lean_node_unsupported(u, n->c, depth + 1U, check_calls);
    case SEED_OP_MUL_SHR:
    case SEED_OP_SELECT:
    case SEED_OP_SLICE_SUB:
    case SEED_OP_INDEX_SET:
    case SEED_OP_SLICE_STORE_U32:
    case SEED_OP_SLICE_STORE_U64:
        return lean_node_unsupported(u, n->a, depth + 1U, check_calls) ||
               lean_node_unsupported(u, n->b, depth + 1U, check_calls) ||
               lean_node_unsupported(u, n->c, depth + 1U, check_calls);
    case SEED_OP_BLOCK:
    case SEED_OP_ARG:
    case SEED_OP_ASSIGN:
    case SEED_OP_SLICE_COPY:
    case SEED_OP_SLICE_LOAD_U32:
    case SEED_OP_SLICE_LOAD_U64:
    case SEED_OP_SLICE_FROM:
    case SEED_OP_INDEX_GET:
    case SEED_OP_ASSERT_EQ:
        return lean_node_unsupported(u, n->a, depth + 1U, check_calls) ||
               lean_node_unsupported(u, n->b, depth + 1U, check_calls);
    case SEED_OP_NOP:
    case SEED_OP_NEG:
    case SEED_OP_BNOT:
    case SEED_OP_LNOT:
    case SEED_OP_CLZ:
    case SEED_OP_CTZ:
    case SEED_OP_POPCNT:
    case SEED_OP_SLICE_LEN:
        return lean_node_unsupported(u, n->a, depth + 1U, check_calls);
    case SEED_OP_SUPERPOS_UNIFORM:
        return lean_node_unsupported(u, n->b, depth + 1U, check_calls);
    default:
        return lean_node_unsupported(u, n->a, depth + 1U, check_calls) ||
               lean_node_unsupported(u, n->b, depth + 1U, check_calls);
    }
}

static bool lean_fn_base_skip(const seed_unit_t *u, const seed_fn_decl_t *fn) {
    if (fn->is_test || fn->is_prop) return true;
    if ((fn->effect_mask & (SEED_EFF_GPU | SEED_EFF_HOST_IO)) != 0U) return true;
    for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
        uint32_t sl = fn->params[pi].slot_idx;
        if (sl < u->slot_count) {
            uint8_t pk = u->slots[sl].type_kind;
            if (pk == (uint8_t)SEED_TY_VECTOR || pk == (uint8_t)SEED_TY_ARENA) {
                return true;
            }
        }
    }
    if (fn->ret_slot < u->slot_count) {
        uint8_t rk = u->slots[fn->ret_slot].type_kind;
        if (rk == (uint8_t)SEED_TY_SLICE || rk == (uint8_t)SEED_TY_ARENA ||
            rk == (uint8_t)SEED_TY_VECTOR) {
            return true;
        }
    }
    return lean_node_unsupported(u, fn->body_root, 0U, false);
}

static uint64_t lean_collect_refs(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 128U) return UINT64_C(0);
    const seed_skel_node_t *n = &u->skel[node];
    switch ((seed_op_t)n->op) {
    case SEED_OP_CONST:
    case SEED_OP_BOOL:
    case SEED_OP_FN_REF:
    case SEED_OP_BARRIER:
    case SEED_OP_ENTROPY:
        return UINT64_C(0);
    case SEED_OP_BVAR:
        return lean_bit(n->a);
    case SEED_OP_CALL:
        return lean_collect_refs(u, n->b, depth + 1U);
    case SEED_OP_ARG:
        return lean_collect_refs(u, n->a, depth + 1U) | lean_collect_refs(u, n->b, depth + 1U);
    case SEED_OP_IF:
        return lean_collect_refs(u, n->a, depth + 1U) | lean_collect_refs(u, n->b, depth + 1U) |
               lean_collect_refs(u, n->c & 0xFFFFU, depth + 1U);
    case SEED_OP_MATCH:
        return lean_collect_refs(u, n->a, depth + 1U) | lean_collect_refs(u, n->b, depth + 1U);
    case SEED_OP_MATCH_ARM:
        return (((n->flags & 8U) != 0U) ? lean_collect_refs(u, n->a, depth + 1U) : UINT64_C(0)) |
               lean_collect_refs(u, n->b, depth + 1U) | lean_collect_refs(u, n->c, depth + 1U);
    case SEED_OP_PROVIDE_SCOPE:
        return lean_collect_refs(u, n->b, depth + 1U) | lean_collect_refs(u, n->c, depth + 1U);
    case SEED_OP_STEP: {
        bool has_lim = false, has_where = false;
        uint32_t lim_expr = 0U, where_expr = 0U, body_node = 0U, loop_lidx = 0U;
        lean_step_unpack(u, n, &has_lim, &lim_expr, &has_where, &where_expr, &body_node,
                         &loop_lidx);
        uint64_t m = lean_collect_refs(u, body_node, depth + 1U);
        if (has_where) m |= lean_collect_refs(u, where_expr, depth + 1U);
        m &= ~lean_bit(loop_lidx);
        if (has_lim) m |= lean_collect_refs(u, lim_expr, depth + 1U);
        return m;
    }
    case SEED_OP_STRUCT_LIT: {
        uint32_t st_idx = lean_struct_lit_idx(u, n);
        uint64_t m = UINT64_C(0);
        uint32_t cur = n->b;
        uint32_t g = 0U;
        while (cur > 0U && cur < u->skel_count && g < SEED_MAX_FIELDS) {
            const seed_skel_node_t *arg = &u->skel[cur];
            if (arg->op != SEED_OP_ARG) break;
            bool found = false, is_vec = false;
            (void)lean_field_mask(u, st_idx, arg->c, &found, &is_vec);
            if (!is_vec) m |= lean_collect_refs(u, arg->a, depth + 1U);
            cur = arg->b;
            g++;
        }
        return m;
    }
    case SEED_OP_FIELD_GET:
        return lean_collect_refs(u, n->a, depth + 1U);
    case SEED_OP_FIELD_SET:
        return lean_collect_refs(u, n->a, depth + 1U) | lean_collect_refs(u, n->c, depth + 1U);
    case SEED_OP_LET:
        return lean_collect_refs(u, n->b, depth + 1U);
    case SEED_OP_ASSIGN:
        return lean_collect_refs(u, n->b, depth + 1U);
    case SEED_OP_MUL_SHR:
    case SEED_OP_SELECT:
    case SEED_OP_SLICE_SUB:
    case SEED_OP_INDEX_SET:
    case SEED_OP_SLICE_STORE_U32:
    case SEED_OP_SLICE_STORE_U64:
        return lean_collect_refs(u, n->a, depth + 1U) | lean_collect_refs(u, n->b, depth + 1U) |
               lean_collect_refs(u, n->c, depth + 1U);
    case SEED_OP_NOP:
    case SEED_OP_NEG:
    case SEED_OP_BNOT:
    case SEED_OP_LNOT:
    case SEED_OP_CLZ:
    case SEED_OP_CTZ:
    case SEED_OP_POPCNT:
    case SEED_OP_SLICE_LEN:
        return lean_collect_refs(u, n->a, depth + 1U);
    case SEED_OP_SUPERPOS_UNIFORM:
        return lean_collect_refs(u, n->b, depth + 1U);
    default:
        return lean_collect_refs(u, n->a, depth + 1U) | lean_collect_refs(u, n->b, depth + 1U);
    }
}

static uint64_t lean_collect_muts(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 128U) return UINT64_C(0);
    const seed_skel_node_t *n = &u->skel[node];
    switch ((seed_op_t)n->op) {
    case SEED_OP_ASSIGN:
    case SEED_OP_FIELD_SET:
    case SEED_OP_INDEX_SET:
    case SEED_OP_SLICE_COPY:
    case SEED_OP_SLICE_STORE_U32:
    case SEED_OP_SLICE_STORE_U64: {
        uint64_t m = UINT64_C(0);
        if (n->a > 0U && n->a < u->skel_count && u->skel[n->a].op == SEED_OP_BVAR) {
            m |= lean_bit(u->skel[n->a].a);
        }
        return m;
    }
    case SEED_OP_LET:
        return lean_collect_muts(u, n->b, depth + 1U);
    case SEED_OP_BLOCK:
        return lean_collect_muts(u, n->a, depth + 1U) | lean_collect_muts(u, n->b, depth + 1U);
    case SEED_OP_IF:
        return lean_collect_muts(u, n->b, depth + 1U) |
               lean_collect_muts(u, n->c & 0xFFFFU, depth + 1U);
    case SEED_OP_MATCH:
        return lean_collect_muts(u, n->b, depth + 1U);
    case SEED_OP_MATCH_ARM:
        return lean_collect_muts(u, n->b, depth + 1U) | lean_collect_muts(u, n->c, depth + 1U);
    case SEED_OP_PROVIDE_SCOPE:
        return lean_collect_muts(u, n->c, depth + 1U);
    case SEED_OP_STEP: {
        bool has_lim = false, has_where = false;
        uint32_t lim_expr = 0U, where_expr = 0U, body_node = 0U, loop_lidx = 0U;
        lean_step_unpack(u, n, &has_lim, &lim_expr, &has_where, &where_expr, &body_node,
                         &loop_lidx);
        uint64_t bound = (loop_lidx < 64U) ? ((UINT64_C(1) << loop_lidx) - UINT64_C(1))
                                           : UINT64_C(0xFFFFFFFFFFFFFFFF);
        return lean_collect_muts(u, body_node, depth + 1U) & bound;
    }
    default:
        return UINT64_C(0);
    }
}

static uint64_t lean_bound_mask(uint32_t limit_lidx) {
    if (limit_lidx == 0U) return UINT64_C(0);
    if (limit_lidx >= 64U) return UINT64_C(0xFFFFFFFFFFFFFFFF);
    return (UINT64_C(1) << limit_lidx) - UINT64_C(1);
}

static uint32_t lean_mask_to_list(uint64_t mask, uint32_t *out_list) {
    uint32_t cnt = 0U;
    for (uint32_t i = 0U; i < 64U; ++i) {
        if ((mask & (UINT64_C(1) << i)) != UINT64_C(0)) {
            out_list[cnt++] = i;
        }
    }
    return cnt;
}

static void emit_lean_bvar(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t lidx,
                           seed_buf_t *out) {
    if (lidx < fn->param_count) {
        char pn[SEED_MAX_IDENT];
        seed_sym_read(u, fn->params[lidx].name_sym, pn, sizeof(pn));
        seed_buf_puts(out, pn);
    } else {
        seed_buf_puts(out, "v");
        seed_buf_put_u64(out, (uint64_t)lidx);
    }
}

static void emit_lean_indent(seed_buf_t *out, uint32_t indent) {
    for (uint32_t i = 0U; i < indent; ++i) seed_buf_puts(out, "  ");
}

static void emit_lean_tuple_vars(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                 const uint32_t *vars, uint32_t cnt, seed_buf_t *out) {
    if (cnt == 1U) {
        emit_lean_bvar(u, fn, vars[0], out);
        return;
    }
    seed_buf_putc(out, '(');
    for (uint32_t i = 0U; i < cnt; ++i) {
        if (i > 0U) seed_buf_puts(out, ", ");
        emit_lean_bvar(u, fn, vars[i], out);
    }
    seed_buf_putc(out, ')');
}

static void emit_lean_var_type(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t lidx,
                               seed_buf_t *out) {
    uint32_t st = lean_var_struct_idx(u, fn, lidx);
    if (st < u->type_count) {
        emit_lean_struct_name(u, st, out);
    } else if (lean_var_is_slice(u, fn, lidx)) {
        seed_buf_puts(out, "SeedSlice");
    } else {
        seed_buf_puts(out, "UInt64");
    }
}

static void emit_lean_tuple_type(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                 const uint32_t *vars, uint32_t cnt, seed_buf_t *out) {
    if (cnt == 1U) {
        emit_lean_var_type(u, fn, vars[0], out);
        return;
    }
    seed_buf_putc(out, '(');
    for (uint32_t i = 0U; i < cnt; ++i) {
        if (i > 0U) seed_buf_puts(out, " × ");
        emit_lean_var_type(u, fn, vars[i], out);
    }
    seed_buf_putc(out, ')');
}

static void emit_expr_lean(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t node,
                           seed_buf_t *out, uint32_t depth);
static void emit_stmt_seq_lean(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t fi,
                               uint32_t body_node, uint64_t live_out,
                               const uint32_t *ret_vars, uint32_t ret_cnt,
                               bool emit_tail_val, bool ret_unit_zero,
                               uint64_t *out_live_in,
                               seed_buf_t *out, uint32_t indent, uint32_t depth);

static void emit_slice_copy_call_lean(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                      const seed_skel_node_t *n, seed_buf_t *out, uint32_t depth) {
    uint32_t dst_off = 0U, src = 0U, src_off = 0U, len = 0U;
    (void)lean_unpack_slice_copy(u, n, &dst_off, &src, &src_off, &len);
    seed_buf_puts(out, "(seed_slice_copy ");
    emit_expr_lean(u, fn, n->a, out, depth + 1U);
    seed_buf_putc(out, ' ');
    emit_expr_lean(u, fn, dst_off, out, depth + 1U);
    seed_buf_putc(out, ' ');
    emit_expr_lean(u, fn, src, out, depth + 1U);
    seed_buf_putc(out, ' ');
    emit_expr_lean(u, fn, src_off, out, depth + 1U);
    seed_buf_putc(out, ' ');
    emit_expr_lean(u, fn, len, out, depth + 1U);
    seed_buf_putc(out, ')');
}

static void emit_slice_store_call_lean(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                       const seed_skel_node_t *n, seed_buf_t *out,
                                       uint32_t depth) {
    seed_buf_puts(out, (n->op == SEED_OP_SLICE_STORE_U64)
                           ? "(seed_slice_store_u64_le "
                           : "(seed_slice_store_u32_le ");
    emit_expr_lean(u, fn, n->a, out, depth + 1U);
    seed_buf_putc(out, ' ');
    emit_expr_lean(u, fn, n->b, out, depth + 1U);
    seed_buf_putc(out, ' ');
    emit_expr_lean(u, fn, n->c, out, depth + 1U);
    seed_buf_putc(out, ')');
}

static void emit_expr_lean(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t node,
                           seed_buf_t *out, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 256U) {
        seed_buf_puts(out, "(0 : UInt64)");
        return;
    }
    const seed_skel_node_t *n = &u->skel[node];
    switch ((seed_op_t)n->op) {
    case SEED_OP_NOP:
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        return;
    case SEED_OP_CONST: {
        uint64_t v = (uint64_t)n->a | ((uint64_t)n->b << 32U);
        seed_buf_putc(out, '(');
        seed_buf_put_u64(out, v);
        seed_buf_puts(out, " : UInt64)");
        return;
    }
    case SEED_OP_BOOL:
        seed_buf_puts(out, n->a ? "(1 : UInt64)" : "(0 : UInt64)");
        return;
    case SEED_OP_BVAR:
        emit_lean_bvar(u, fn, n->a, out);
        return;
    case SEED_OP_SLICE_LEN:
        seed_buf_puts(out, "(seed_slice_len ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SLICE_SUB:
        seed_buf_puts(out, "(seed_subslice ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ' ');
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ' ');
        emit_expr_lean(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SLICE_FROM:
        seed_buf_puts(out, "(seed_subslice ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " (0 : UInt64) ");
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_INDEX_GET:
        seed_buf_puts(out, "(seed_slice_get ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ' ');
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SLICE_LOAD_U32:
        seed_buf_puts(out, "(seed_slice_load_u32_le ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ' ');
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SLICE_LOAD_U64:
        seed_buf_puts(out, "(seed_slice_load_u64_le ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ' ');
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SLICE_COPY:
        emit_slice_copy_call_lean(u, fn, n, out, depth);
        seed_buf_puts(out, ".2");
        return;
    case SEED_OP_SLICE_STORE_U32:
    case SEED_OP_SLICE_STORE_U64:
        emit_slice_store_call_lean(u, fn, n, out, depth);
        seed_buf_puts(out, ".2");
        return;
    case SEED_OP_ADD:
    case SEED_OP_ADD_WRAP:
        seed_buf_putc(out, '(');
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " + ");
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SUB:
    case SEED_OP_SUB_WRAP:
        seed_buf_putc(out, '(');
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " - ");
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_MUL:
    case SEED_OP_MUL_WRAP:
        seed_buf_putc(out, '(');
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " * ");
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_BAND:
        seed_buf_putc(out, '(');
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " &&& ");
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_BOR:
        seed_buf_putc(out, '(');
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " ||| ");
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_BXOR:
        seed_buf_putc(out, '(');
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " ^^^ ");
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SHL:
        seed_buf_putc(out, '(');
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " <<< (");
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, " &&& (63 : UInt64)))");
        return;
    case SEED_OP_SHR:
        seed_buf_putc(out, '(');
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " >>> (");
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, " &&& (63 : UInt64)))");
        return;
    case SEED_OP_ASHR:
        seed_buf_puts(out, "(seed_ashr_i64 ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ' ');
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SYM_SHR:
        seed_buf_puts(out, "(seed_sym_shr_i64 ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ' ');
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_MUL_SHR:
        seed_buf_puts(out, "(seed_mul_shr_i64 ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ' ');
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ' ');
        emit_expr_lean(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_CLZ:
        seed_buf_puts(out, "(seed_clz64 ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_CTZ:
        seed_buf_puts(out, "(seed_ctz64 ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_POPCNT:
        seed_buf_puts(out, "(seed_popcnt64 ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_ROTL:
        seed_buf_puts(out, "(seed_rotl64 ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ' ');
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_ROTR:
        seed_buf_puts(out, "(seed_rotr64 ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ' ');
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SELECT:
        seed_buf_puts(out, "(seed_select64 ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ' ');
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ' ');
        emit_expr_lean(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_CMP_LT:
    case SEED_OP_CMP_LE:
    case SEED_OP_CMP_GT:
    case SEED_OP_CMP_GE:
    case SEED_OP_CMP_EQ:
    case SEED_OP_CMP_NE: {
        const char *op = "==";
        if (n->op == SEED_OP_CMP_NE) op = "!=";
        else if (n->op == SEED_OP_CMP_LT) op = "<";
        else if (n->op == SEED_OP_CMP_LE) op = "<=";
        else if (n->op == SEED_OP_CMP_GT) op = ">";
        else if (n->op == SEED_OP_CMP_GE) op = ">=";
        bool is_uns = (n->flags & SEED_CMP_UNSIGNED) != 0U;
        seed_buf_puts(out, "(if (");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, is_uns ? ") " : ").toInt64 ");
        seed_buf_puts(out, op);
        seed_buf_puts(out, " (");
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, is_uns ? ") then (1 : UInt64) else (0 : UInt64))"
                                  : ").toInt64 then (1 : UInt64) else (0 : UInt64))");
        return;
    }
    case SEED_OP_NEG:
        seed_buf_puts(out, "((0 : UInt64) - ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_BNOT:
        seed_buf_putc(out, '(');
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " ^^^ (0xFFFFFFFFFFFFFFFF : UInt64))");
        return;
    case SEED_OP_LNOT:
        seed_buf_puts(out, "(if ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " == 0 then (1 : UInt64) else (0 : UInt64))");
        return;
    case SEED_OP_LAND:
        seed_buf_puts(out, "(if (");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " != 0)\n    && (");
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, " != 0) then (1 : UInt64) else (0 : UInt64))");
        return;
    case SEED_OP_LOR:
        seed_buf_puts(out, "(if (");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " != 0)\n    || (");
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, " != 0) then (1 : UInt64) else (0 : UInt64))");
        return;
    case SEED_OP_SUPERPOS_UNIFORM:
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        return;
    case SEED_OP_IF: {
        uint32_t el = n->c & 0xFFFFU;
        seed_buf_puts(out, "(if ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " != 0 then\n    ");
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, "\n  else\n    ");
        emit_expr_lean(u, fn, el, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    }
    case SEED_OP_MATCH: {
        uint32_t cur = n->b;
        uint32_t closes = 0U;
        while (cur > 0U && cur < u->skel_count && closes < 64U) {
            const seed_skel_node_t *arm = &u->skel[cur];
            if (arm->op != SEED_OP_MATCH_ARM) break;
            if ((arm->flags & 1U) != 0U || arm->c == 0U) {
                emit_expr_lean(u, fn, arm->b, out, depth + 1U);
                break;
            }
            seed_buf_puts(out, "(if ");
            emit_expr_lean(u, fn, n->a, out, depth + 1U);
            if ((arm->flags & 2U) != 0U) {
                seed_buf_puts(out, arm->a ? " != 0 then " : " == 0 then ");
            } else if ((arm->flags & 4U) != 0U) {
                seed_buf_puts(out, " == ((0 : UInt64) - (");
                seed_buf_put_u64(out, (uint64_t)arm->a);
                seed_buf_puts(out, " : UInt64)) then ");
            } else if ((arm->flags & 8U) != 0U) {
                seed_buf_puts(out, " == ");
                emit_expr_lean(u, fn, arm->a, out, depth + 1U);
                seed_buf_puts(out, " then ");
            } else {
                seed_buf_puts(out, " == (");
                seed_buf_put_u64(out, (uint64_t)arm->a);
                seed_buf_puts(out, " : UInt64) then ");
            }
            emit_expr_lean(u, fn, arm->b, out, depth + 1U);
            seed_buf_puts(out, "\n  else ");
            closes++;
            cur = arm->c;
        }
        for (uint32_t ci = 0U; ci < closes; ++ci) seed_buf_putc(out, ')');
        return;
    }
    case SEED_OP_ASSERT_EQ:
        seed_buf_puts(out, "(if ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " == ");
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, " then (1 : UInt64) else (0 : UInt64))");
        return;
    case SEED_OP_PROVIDE_SCOPE:
        emit_expr_lean(u, fn, n->c, out, depth + 1U);
        return;
    case SEED_OP_MUX:
        seed_buf_puts(out, "(if ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " != 0 then ");
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, " else (0 : UInt64))");
        return;
    case SEED_OP_BLOCK:
        emit_stmt_seq_lean(u, fn, g_lean_cur_fi, node, UINT64_C(0), NULL, 0U, true, false, NULL,
                           out, 2U, depth + 1U);
        return;
    case SEED_OP_CALL: {
        char callee[SEED_MAX_IDENT];
        seed_sym_read(u, n->a, callee, sizeof(callee));
        seed_buf_puts(out, "(seed_fn_");
        seed_buf_puts(out, callee);
        uint32_t cur = n->b;
        uint32_t idx = 0U;
        while (cur > 0U && cur < u->skel_count && idx < 16U) {
            seed_buf_putc(out, ' ');
            if (u->skel[cur].op == SEED_OP_ARG) {
                emit_expr_lean(u, fn, u->skel[cur].a, out, depth + 1U);
                cur = u->skel[cur].b;
            } else {
                emit_expr_lean(u, fn, cur, out, depth + 1U);
                cur = 0U;
            }
            idx++;
        }
        seed_buf_putc(out, ')');
        return;
    }
    case SEED_OP_STRUCT_LIT: {
        uint32_t st_idx = lean_struct_lit_idx(u, n);
        if (st_idx >= u->type_count) {
            seed_buf_puts(out, "(0 : UInt64)");
            return;
        }
        const seed_type_decl_t *td = &u->types[st_idx];
        seed_buf_putc(out, '(');
        emit_lean_struct_name(u, st_idx, out);
        seed_buf_puts(out, ".mk");
        for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
            const seed_field_t *f = &td->fields[fi];
            if (f->type_kind == (uint8_t)SEED_TY_VECTOR) continue;
            char fn_target[SEED_MAX_IDENT];
            seed_sym_read(u, f->name_sym, fn_target, sizeof(fn_target));
            uint64_t mask = UINT64_C(0xFFFFFFFFFFFFFFFF);
            if (f->byte_size == 1U) mask = UINT64_C(0xFF);
            else if (f->byte_size == 2U) mask = UINT64_C(0xFFFF);
            else if (f->byte_size == 4U) mask = UINT64_C(0xFFFFFFFF);
            uint32_t arg_expr = UINT32_C(0);
            bool found_arg = false;
            uint32_t cur = n->b;
            uint32_t g = 0U;
            while (cur > 0U && cur < u->skel_count && g < SEED_MAX_FIELDS) {
                const seed_skel_node_t *arg = &u->skel[cur];
                if (arg->op != SEED_OP_ARG) break;
                char an[SEED_MAX_IDENT];
                seed_sym_read(u, arg->c, an, sizeof(an));
                if (seed_streq(an, fn_target)) {
                    arg_expr = arg->a;
                    found_arg = true;
                    break;
                }
                cur = arg->b;
                g++;
            }
            seed_buf_puts(out, "\n    ");
            if (!found_arg) {
                seed_buf_puts(out, "(0 : UInt64)");
            } else if (mask != UINT64_C(0xFFFFFFFFFFFFFFFF)) {
                seed_buf_putc(out, '(');
                emit_expr_lean(u, fn, arg_expr, out, depth + 1U);
                seed_buf_puts(out, " &&& (");
                seed_buf_put_u64(out, mask);
                seed_buf_puts(out, " : UInt64))");
            } else {
                seed_buf_putc(out, '(');
                emit_expr_lean(u, fn, arg_expr, out, depth + 1U);
                seed_buf_putc(out, ')');
            }
        }
        seed_buf_putc(out, ')');
        return;
    }
    case SEED_OP_FIELD_GET: {
        uint32_t st_idx = lean_expr_struct_idx(u, fn, n->a, 0U);
        bool found = false, is_vec = false;
        (void)lean_field_mask(u, st_idx, n->b, &found, &is_vec);
        if (!found || is_vec) {
            seed_buf_puts(out, "(0 : UInt64)");
            return;
        }
        char fn_n[SEED_MAX_IDENT];
        seed_sym_read(u, n->b, fn_n, sizeof(fn_n));
        seed_buf_putc(out, '(');
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, '.');
        seed_buf_puts(out, fn_n);
        seed_buf_putc(out, ')');
        return;
    }
    case SEED_OP_ADD_SAT:
        seed_buf_puts(out, "(seed_sat_add_i64 ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ' ');
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SUB_SAT:
        seed_buf_puts(out, "(seed_sat_sub_i64 ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ' ');
        emit_expr_lean(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    default:
        seed_buf_puts(out, "(0 : UInt64)");
        return;
    }
}

static void lean_track_let_type(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                const seed_skel_node_t *ln, uint8_t *prev_sl, uint8_t *prev_el) {
    uint32_t lidx = ln->a;
    if (lidx >= 64U) return;
    *prev_sl = g_lean_local_slice[lidx];
    *prev_el = g_lean_local_elem[lidx];
    g_lean_local_struct[lidx] = UINT32_C(0xFFFFFFFF);
    if (ln->slot_idx > 0U && ln->slot_idx < u->slot_count &&
        u->slots[ln->slot_idx].type_kind == (uint8_t)SEED_TY_ARENA) {
        g_lean_local_slice[lidx] = 1U;
        g_lean_local_elem[lidx] = (uint8_t)SEED_TY_U8;
        return;
    }
    if (ln->slot_idx > 0U && ln->slot_idx < u->slot_count &&
        (u->slots[ln->slot_idx].type_kind == (uint8_t)SEED_TY_STRUCT ||
         u->slots[ln->slot_idx].type_kind == (uint8_t)SEED_TY_CELL64) &&
        u->slots[ln->slot_idx].aux < u->type_count &&
        !u->types[u->slots[ln->slot_idx].aux].is_alias) {
        g_lean_local_struct[lidx] = u->slots[ln->slot_idx].aux;
        g_lean_local_slice[lidx] = 0U;
        g_lean_local_elem[lidx] = 0U;
        return;
    }
    uint32_t st = lean_expr_struct_idx(u, fn, ln->b, 0U);
    if (st < u->type_count) {
        g_lean_local_struct[lidx] = st;
        g_lean_local_slice[lidx] = 0U;
        g_lean_local_elem[lidx] = 0U;
        return;
    }
    uint8_t et = 0U;
    if (ln->slot_idx > 0U && ln->slot_idx < u->slot_count &&
        u->slots[ln->slot_idx].type_kind == (uint8_t)SEED_TY_SLICE) {
        et = (u->slots[ln->slot_idx].pad0 > 0U) ? u->slots[ln->slot_idx].pad0 : (uint8_t)SEED_TY_U8;
    } else {
        et = lean_expr_slice_elem(u, fn, ln->b, 0U);
    }
    if (et != 0U) {
        g_lean_local_slice[lidx] = 1U;
        g_lean_local_elem[lidx] = et;
    } else {
        g_lean_local_slice[lidx] = 0U;
        g_lean_local_elem[lidx] = 0U;
    }
}

static void emit_step_name(uint32_t fi, uint32_t node, seed_buf_t *out) {
    seed_buf_puts(out, "seed_step_");
    seed_buf_put_u64(out, (uint64_t)fi);
    seed_buf_putc(out, '_');
    seed_buf_put_u64(out, (uint64_t)node);
}

static void lean_step_sig_vars(const seed_unit_t *u, const seed_skel_node_t *sn,
                               uint32_t *mut_vars, uint32_t *mut_cnt,
                               uint32_t *free_vars, uint32_t *free_cnt) {
    bool has_lim = false, has_where = false;
    uint32_t lim_expr = 0U, where_expr = 0U, body_node = 0U, loop_lidx = 0U;
    lean_step_unpack(u, sn, &has_lim, &lim_expr, &has_where, &where_expr, &body_node, &loop_lidx);
    uint64_t bound = lean_bound_mask(loop_lidx);
    uint64_t mut_mask = lean_collect_muts(u, body_node, 0U) & bound;
    uint64_t ref_mask = lean_collect_refs(u, body_node, 0U);
    if (has_where) ref_mask |= lean_collect_refs(u, where_expr, 0U);
    uint64_t free_mask = ref_mask & bound & ~mut_mask;
    *mut_cnt = lean_mask_to_list(mut_mask, mut_vars);
    *free_cnt = lean_mask_to_list(free_mask, free_vars);
}

static void emit_branch_with_muts_lean(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t fi,
                                       uint32_t node, uint64_t mut_mask,
                                       const uint32_t *mut_vars, uint32_t mut_cnt,
                                       bool has_val, seed_buf_t *out, uint32_t indent,
                                       uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 128U) {
        if (has_val && mut_cnt == 0U) seed_buf_puts(out, "(0 : UInt64)");
        else if (has_val) {
            seed_buf_puts(out, "((0 : UInt64), ");
            emit_lean_tuple_vars(u, fn, mut_vars, mut_cnt, out);
            seed_buf_putc(out, ')');
        } else if (mut_cnt > 0U) {
            emit_lean_tuple_vars(u, fn, mut_vars, mut_cnt, out);
        } else {
            seed_buf_puts(out, "()");
        }
        return;
    }
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_IF) {
        uint32_t el = n->c & 0xFFFFU;
        seed_buf_puts(out, "(if ");
        emit_expr_lean(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " != (0 : UInt64) then\n");
        emit_stmt_seq_lean(u, fn, fi, n->b, mut_mask, mut_vars, mut_cnt, has_val, false, NULL,
                           out, indent + 1U, depth + 1U);
        seed_buf_putc(out, '\n');
        emit_lean_indent(out, indent);
        seed_buf_puts(out, "else\n");
        emit_stmt_seq_lean(u, fn, fi, el, mut_mask, mut_vars, mut_cnt, has_val, false, NULL,
                           out, indent + 1U, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    }
    if (n->op == SEED_OP_MATCH) {
        uint32_t cur = n->b;
        uint32_t closes = 0U;
        while (cur > 0U && cur < u->skel_count && closes < 64U) {
            const seed_skel_node_t *arm = &u->skel[cur];
            if (arm->op != SEED_OP_MATCH_ARM) break;
            if ((arm->flags & 1U) != 0U || arm->c == 0U) {
                if (closes > 0U) {
                    seed_buf_putc(out, '\n');
                    emit_lean_indent(out, indent);
                    seed_buf_puts(out, "else\n");
                }
                emit_stmt_seq_lean(u, fn, fi, arm->b, mut_mask, mut_vars, mut_cnt, has_val, false,
                                   NULL, out, indent + (closes > 0U ? 1U : 0U), depth + 1U);
                break;
            }
            if (closes > 0U) {
                seed_buf_putc(out, '\n');
                emit_lean_indent(out, indent);
                seed_buf_puts(out, "else ");
            }
            seed_buf_puts(out, "(if ");
            emit_expr_lean(u, fn, n->a, out, depth + 1U);
            if ((arm->flags & 2U) != 0U) {
                seed_buf_puts(out, arm->a ? " != 0 then\n" : " == 0 then\n");
            } else if ((arm->flags & 4U) != 0U) {
                seed_buf_puts(out, " == ((0 : UInt64) - (");
                seed_buf_put_u64(out, (uint64_t)arm->a);
                seed_buf_puts(out, " : UInt64)) then\n");
            } else if ((arm->flags & 8U) != 0U) {
                seed_buf_puts(out, " == ");
                emit_expr_lean(u, fn, arm->a, out, depth + 1U);
                seed_buf_puts(out, " then\n");
            } else {
                seed_buf_puts(out, " == (");
                seed_buf_put_u64(out, (uint64_t)arm->a);
                seed_buf_puts(out, " : UInt64) then\n");
            }
            emit_stmt_seq_lean(u, fn, fi, arm->b, mut_mask, mut_vars, mut_cnt, has_val, false,
                               NULL, out, indent + 1U, depth + 1U);
            closes++;
            cur = arm->c;
        }
        for (uint32_t ci = 0U; ci < closes; ++ci) seed_buf_putc(out, ')');
        return;
    }
    emit_stmt_seq_lean(u, fn, fi, node, mut_mask, mut_vars, mut_cnt, has_val, false, NULL,
                       out, indent, depth + 1U);
}

static void emit_stmt_seq_lean(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t fi,
                               uint32_t body_node, uint64_t live_out,
                               const uint32_t *ret_vars, uint32_t ret_cnt,
                               bool emit_tail_val, bool ret_unit_zero,
                               uint64_t *out_live_in,
                               seed_buf_t *out, uint32_t indent, uint32_t depth) {
    uint32_t stmts[256];
    uint32_t sc = lean_flatten_block(u, body_node, stmts, 256U);
    if (sc == 0U || depth > 128U) {
        emit_lean_indent(out, indent);
        if (ret_cnt > 0U && !emit_tail_val) emit_lean_tuple_vars(u, fn, ret_vars, ret_cnt, out);
        else seed_buf_puts(out, "(0 : UInt64)");
        return;
    }

    /* Check whether last statement is a value expression vs pure statement. */
    uint32_t last_op = u->skel[stmts[sc - 1U]].op;
    bool last_is_stmt = (last_op == SEED_OP_LET || last_op == SEED_OP_ASSIGN ||
                         last_op == SEED_OP_FIELD_SET || last_op == SEED_OP_INDEX_SET ||
                         last_op == SEED_OP_STEP);
    uint32_t exec_sc = (emit_tail_val && !last_is_stmt) ? (sc - 1U) : sc;
    uint32_t tail_node = (emit_tail_val && !last_is_stmt) ? stmts[sc - 1U] : 0U;

    /* Backward liveness pass over exec_sc statements for zero unused-let warnings. */
    uint8_t is_dead[256];
    uint8_t ret_used[256];
    uint64_t live_after[256];
    uint64_t live = live_out;
    if (tail_node > 0U) live |= lean_collect_refs(u, tail_node, 0U);
    for (uint32_t i = 0U; i < ret_cnt; ++i) live |= lean_bit(ret_vars[i]);

    for (uint32_t ri = exec_sc; ri > 0U; --ri) {
        uint32_t idx = ri - 1U;
        const seed_skel_node_t *sn = &u->skel[stmts[idx]];
        is_dead[idx] = 0U;
        ret_used[idx] = 1U;
        live_after[idx] = live;
        if (sn->op == SEED_OP_LET) {
            uint64_t vbit = lean_bit(sn->a);
            bool vlive = (live & vbit) != UINT64_C(0);
            ret_used[idx] = vlive ? 1U : 0U;
            if (sn->b > 0U && sn->b < u->skel_count &&
                (u->skel[sn->b].op == SEED_OP_SLICE_COPY ||
                 u->skel[sn->b].op == SEED_OP_SLICE_STORE_U32 ||
                 u->skel[sn->b].op == SEED_OP_SLICE_STORE_U64)) {
                const seed_skel_node_t *rn = &u->skel[sn->b];
                uint64_t dbit = (rn->a > 0U && rn->a < u->skel_count &&
                                 u->skel[rn->a].op == SEED_OP_BVAR)
                                    ? lean_bit(u->skel[rn->a].a)
                                    : UINT64_C(0);
                bool dlive = (live & dbit) != UINT64_C(0);
                if (!vlive && !dlive) {
                    is_dead[idx] = 1U;
                } else {
                    live = (live & ~vbit) | lean_collect_refs(u, sn->b, 0U);
                }
            } else if (sn->b > 0U && sn->b < u->skel_count &&
                       (u->skel[sn->b].op == SEED_OP_IF ||
                        u->skel[sn->b].op == SEED_OP_MATCH)) {
                uint64_t mm = lean_collect_muts(u, sn->b, 0U) & live;
                if (!vlive && mm == UINT64_C(0)) {
                    is_dead[idx] = 1U;
                } else {
                    live = (live & ~vbit) | lean_collect_refs(u, sn->b, 0U);
                }
            } else if (!vlive) {
                is_dead[idx] = 1U;
            } else {
                live = (live & ~vbit) | lean_collect_refs(u, sn->b, 0U);
            }
        } else if (sn->op == SEED_OP_ASSIGN) {
            uint64_t vbit = (sn->a > 0U && sn->a < u->skel_count &&
                             u->skel[sn->a].op == SEED_OP_BVAR)
                                ? lean_bit(u->skel[sn->a].a)
                                : UINT64_C(0);
            if ((live & vbit) == UINT64_C(0)) {
                is_dead[idx] = 1U;
            } else {
                live = (live & ~vbit) | lean_collect_refs(u, sn->b, 0U);
            }
        } else if (sn->op == SEED_OP_FIELD_SET) {
            uint64_t dbit = (sn->a > 0U && sn->a < u->skel_count &&
                             u->skel[sn->a].op == SEED_OP_BVAR)
                                ? lean_bit(u->skel[sn->a].a)
                                : UINT64_C(0);
            if ((live & dbit) == UINT64_C(0)) {
                is_dead[idx] = 1U;
            } else {
                live |= dbit | lean_collect_refs(u, sn->c, 0U);
            }
        } else if (sn->op == SEED_OP_INDEX_SET) {
            uint64_t dbit = (sn->a > 0U && sn->a < u->skel_count &&
                             u->skel[sn->a].op == SEED_OP_BVAR)
                                ? lean_bit(u->skel[sn->a].a)
                                : UINT64_C(0);
            if ((live & dbit) == UINT64_C(0)) {
                is_dead[idx] = 1U;
            } else {
                live |= dbit | lean_collect_refs(u, sn->b, 0U) | lean_collect_refs(u, sn->c, 0U);
            }
        } else if (sn->op == SEED_OP_SLICE_COPY || sn->op == SEED_OP_SLICE_STORE_U32 ||
                   sn->op == SEED_OP_SLICE_STORE_U64) {
            uint64_t dbit = (sn->a > 0U && sn->a < u->skel_count &&
                             u->skel[sn->a].op == SEED_OP_BVAR)
                                ? lean_bit(u->skel[sn->a].a)
                                : UINT64_C(0);
            if ((live & dbit) == UINT64_C(0)) {
                is_dead[idx] = 1U;
            } else {
                live |= lean_collect_refs(u, stmts[idx], 0U);
            }
        } else if (sn->op == SEED_OP_STEP) {
            uint32_t mv[64], fv[64], mc = 0U, fc = 0U;
            lean_step_sig_vars(u, sn, mv, &mc, fv, &fc);
            uint64_t mm = UINT64_C(0);
            for (uint32_t k = 0U; k < mc; ++k) mm |= lean_bit(mv[k]);
            if ((live & mm) == UINT64_C(0)) {
                is_dead[idx] = 1U;
            } else {
                bool has_lim = false, has_where = false;
                uint32_t lim_expr = 0U, where_expr = 0U, bnode = 0U, ll = 0U;
                lean_step_unpack(u, sn, &has_lim, &lim_expr, &has_where, &where_expr, &bnode, &ll);
                for (uint32_t k = 0U; k < fc; ++k) live |= lean_bit(fv[k]);
                live |= mm;
                if (has_lim) live |= lean_collect_refs(u, lim_expr, 0U);
            }
        } else if (sn->op == SEED_OP_IF || sn->op == SEED_OP_MATCH) {
            uint64_t mm = lean_collect_muts(u, stmts[idx], 0U) & live;
            if (mm == UINT64_C(0)) {
                is_dead[idx] = 1U;
            } else {
                live |= lean_collect_refs(u, stmts[idx], 0U);
            }
        } else {
            is_dead[idx] = 1U;
        }
    }

    if (out_live_in) *out_live_in = live;

    /* Emit live statements in forward order, tracking local slice/struct types. */
    uint8_t saved_sl[64];
    uint8_t saved_el[64];
    uint32_t saved_st[64];
    for (uint32_t i = 0U; i < 64U; ++i) {
        saved_sl[i] = g_lean_local_slice[i];
        saved_el[i] = g_lean_local_elem[i];
        saved_st[i] = g_lean_local_struct[i];
    }

    for (uint32_t i = 0U; i < exec_sc; ++i) {
        const seed_skel_node_t *sn = &u->skel[stmts[i]];
        if (sn->op == SEED_OP_LET) {
            uint8_t psl = 0U, pel = 0U;
            lean_track_let_type(u, fn, sn, &psl, &pel);
            if (is_dead[i]) continue;
            emit_lean_indent(out, indent);
            if (sn->slot_idx > 0U && sn->slot_idx < u->slot_count &&
                u->slots[sn->slot_idx].type_kind == (uint8_t)SEED_TY_ARENA) {
                uint32_t acap = (u->slots[sn->slot_idx].aux > 0U) ? u->slots[sn->slot_idx].aux : 64U;
                seed_buf_puts(out, "let v");
                seed_buf_put_u64(out, (uint64_t)sn->a);
                seed_buf_puts(out, " : SeedSlice := seed_slice_mk (");
                seed_buf_put_u64(out, (uint64_t)acap);
                seed_buf_puts(out, " : UInt64) (");
                seed_buf_put_u64(out, (uint64_t)acap);
                seed_buf_puts(out, " : UInt64)\n");
                continue;
            }
            if (sn->b > 0U && sn->b < u->skel_count &&
                (u->skel[sn->b].op == SEED_OP_SLICE_COPY ||
                 u->skel[sn->b].op == SEED_OP_SLICE_STORE_U32 ||
                 u->skel[sn->b].op == SEED_OP_SLICE_STORE_U64)) {
                const seed_skel_node_t *rn = &u->skel[sn->b];
                uint32_t dlidx = (rn->a > 0U && rn->a < u->skel_count &&
                                  u->skel[rn->a].op == SEED_OP_BVAR)
                                     ? u->skel[rn->a].a
                                     : UINT32_C(0xFFFFFFFF);
                bool dst_live = (dlidx != UINT32_C(0xFFFFFFFF)) &&
                                ((live_after[i] & lean_bit(dlidx)) != UINT64_C(0));
                seed_buf_puts(out, "let (");
                if (dst_live) emit_lean_bvar(u, fn, dlidx, out);
                else seed_buf_putc(out, '_');
                seed_buf_puts(out, ", ");
                if (ret_used[i]) {
                    seed_buf_putc(out, 'v');
                    seed_buf_put_u64(out, (uint64_t)sn->a);
                } else {
                    seed_buf_putc(out, '_');
                }
                seed_buf_puts(out, ") := ");
                if (rn->op == SEED_OP_SLICE_COPY) {
                    emit_slice_copy_call_lean(u, fn, rn, out, depth + 1U);
                } else {
                    emit_slice_store_call_lean(u, fn, rn, out, depth + 1U);
                }
                seed_buf_putc(out, '\n');
                continue;
            }
            if (sn->b > 0U && sn->b < u->skel_count &&
                (u->skel[sn->b].op == SEED_OP_IF || u->skel[sn->b].op == SEED_OP_MATCH)) {
                uint64_t mm = lean_collect_muts(u, sn->b, 0U) & live_after[i];
                if (mm != UINT64_C(0)) {
                    uint32_t mv[64];
                    uint32_t mc = lean_mask_to_list(mm, mv);
                    seed_buf_puts(out, "let (");
                    if (ret_used[i]) {
                        seed_buf_putc(out, 'v');
                        seed_buf_put_u64(out, (uint64_t)sn->a);
                    } else {
                        seed_buf_putc(out, '_');
                    }
                    seed_buf_puts(out, ", ");
                    emit_lean_tuple_vars(u, fn, mv, mc, out);
                    seed_buf_puts(out, ") :=\n");
                    emit_lean_indent(out, indent + 1U);
                    emit_branch_with_muts_lean(u, fn, fi, sn->b, mm, mv, mc, true,
                                               out, indent + 1U, depth + 1U);
                    seed_buf_putc(out, '\n');
                    continue;
                }
            }
            seed_buf_puts(out, "let v");
            seed_buf_put_u64(out, (uint64_t)sn->a);
            seed_buf_puts(out, " : ");
            emit_lean_var_type(u, fn, sn->a, out);
            seed_buf_puts(out, " := ");
            emit_expr_lean(u, fn, sn->b, out, depth + 1U);
            seed_buf_putc(out, '\n');
            continue;
        }
        if (is_dead[i]) continue;
        if (sn->op == SEED_OP_ASSIGN) {
            uint32_t dlidx = (sn->a > 0U && sn->a < u->skel_count &&
                              u->skel[sn->a].op == SEED_OP_BVAR)
                                 ? u->skel[sn->a].a
                                 : 0U;
            emit_lean_indent(out, indent);
            seed_buf_puts(out, "let ");
            emit_lean_bvar(u, fn, dlidx, out);
            seed_buf_puts(out, " : ");
            emit_lean_var_type(u, fn, dlidx, out);
            seed_buf_puts(out, " := ");
            emit_expr_lean(u, fn, sn->b, out, depth + 1U);
            seed_buf_putc(out, '\n');
        } else if (sn->op == SEED_OP_FIELD_SET) {
            uint32_t dlidx = (sn->a > 0U && sn->a < u->skel_count &&
                              u->skel[sn->a].op == SEED_OP_BVAR)
                                 ? u->skel[sn->a].a
                                 : 0U;
            uint32_t st_idx = lean_var_struct_idx(u, fn, dlidx);
            bool found = false, is_vec = false;
            uint64_t mask = lean_field_mask(u, st_idx, sn->b, &found, &is_vec);
            if (found && !is_vec && st_idx < u->type_count) {
                char fn_n[SEED_MAX_IDENT];
                seed_sym_read(u, sn->b, fn_n, sizeof(fn_n));
                emit_lean_indent(out, indent);
                seed_buf_puts(out, "let ");
                emit_lean_bvar(u, fn, dlidx, out);
                seed_buf_puts(out, " : ");
                emit_lean_struct_name(u, st_idx, out);
                seed_buf_puts(out, " := { ");
                emit_lean_bvar(u, fn, dlidx, out);
                seed_buf_puts(out, " with ");
                seed_buf_puts(out, fn_n);
                seed_buf_puts(out, " := ");
                if (mask != UINT64_C(0xFFFFFFFFFFFFFFFF)) {
                    seed_buf_putc(out, '(');
                    emit_expr_lean(u, fn, sn->c, out, depth + 1U);
                    seed_buf_puts(out, " &&& (");
                    seed_buf_put_u64(out, mask);
                    seed_buf_puts(out, " : UInt64))");
                } else {
                    emit_expr_lean(u, fn, sn->c, out, depth + 1U);
                }
                seed_buf_puts(out, " }\n");
            }
        } else if (sn->op == SEED_OP_INDEX_SET) {
            uint32_t dlidx = (sn->a > 0U && sn->a < u->skel_count &&
                              u->skel[sn->a].op == SEED_OP_BVAR)
                                 ? u->skel[sn->a].a
                                 : 0U;
            uint64_t mask = lean_elem_mask(lean_var_elem(u, fn, dlidx));
            emit_lean_indent(out, indent);
            seed_buf_puts(out, "let ");
            emit_lean_bvar(u, fn, dlidx, out);
            seed_buf_puts(out, " : SeedSlice := seed_slice_set ");
            emit_lean_bvar(u, fn, dlidx, out);
            seed_buf_putc(out, ' ');
            emit_expr_lean(u, fn, sn->b, out, depth + 1U);
            seed_buf_putc(out, ' ');
            emit_expr_lean(u, fn, sn->c, out, depth + 1U);
            seed_buf_puts(out, " (");
            seed_buf_put_u64(out, mask);
            seed_buf_puts(out, " : UInt64)\n");
        } else if (sn->op == SEED_OP_SLICE_COPY || sn->op == SEED_OP_SLICE_STORE_U32 ||
                   sn->op == SEED_OP_SLICE_STORE_U64) {
            uint32_t dlidx = (sn->a > 0U && sn->a < u->skel_count &&
                              u->skel[sn->a].op == SEED_OP_BVAR)
                                 ? u->skel[sn->a].a
                                 : 0U;
            emit_lean_indent(out, indent);
            seed_buf_puts(out, "let (");
            emit_lean_bvar(u, fn, dlidx, out);
            seed_buf_puts(out, ", _) := ");
            if (sn->op == SEED_OP_SLICE_COPY) {
                emit_slice_copy_call_lean(u, fn, sn, out, depth + 1U);
            } else {
                emit_slice_store_call_lean(u, fn, sn, out, depth + 1U);
            }
            seed_buf_putc(out, '\n');
        } else if (sn->op == SEED_OP_STEP) {
            uint32_t mv[64], fv[64], mc = 0U, fc = 0U;
            lean_step_sig_vars(u, sn, mv, &mc, fv, &fc);
            bool has_lim = false, has_where = false;
            uint32_t lim_expr = 0U, where_expr = 0U, bnode = 0U, ll = 0U;
            lean_step_unpack(u, sn, &has_lim, &lim_expr, &has_where, &where_expr, &bnode, &ll);
            emit_lean_indent(out, indent);
            seed_buf_puts(out, "let ");
            if (mc == 1U) {
                if ((live_after[i] & lean_bit(mv[0])) != UINT64_C(0)) {
                    emit_lean_bvar(u, fn, mv[0], out);
                } else {
                    seed_buf_putc(out, '_');
                }
            } else {
                seed_buf_putc(out, '(');
                for (uint32_t k = 0U; k < mc; ++k) {
                    if (k > 0U) seed_buf_puts(out, ", ");
                    if ((live_after[i] & lean_bit(mv[k])) != UINT64_C(0)) {
                        emit_lean_bvar(u, fn, mv[k], out);
                    } else {
                        seed_buf_putc(out, '_');
                    }
                }
                seed_buf_putc(out, ')');
            }
            seed_buf_puts(out, " := ");
            emit_step_name(fi, stmts[i], out);
            for (uint32_t k = 0U; k < fc; ++k) {
                seed_buf_putc(out, ' ');
                emit_lean_bvar(u, fn, fv[k], out);
            }
            for (uint32_t k = 0U; k < mc; ++k) {
                seed_buf_putc(out, ' ');
                emit_lean_bvar(u, fn, mv[k], out);
            }
            seed_buf_puts(out, " (0 : UInt64) ");
            if (has_lim) {
                seed_buf_puts(out, "(if ");
                emit_expr_lean(u, fn, lim_expr, out, depth + 1U);
                seed_buf_puts(out, " < (");
                seed_buf_put_u64(out, (uint64_t)sn->a);
                seed_buf_puts(out, " : UInt64) then ");
                emit_expr_lean(u, fn, lim_expr, out, depth + 1U);
                seed_buf_puts(out, " else (");
                seed_buf_put_u64(out, (uint64_t)sn->a);
                seed_buf_puts(out, " : UInt64)) ");
            } else {
                seed_buf_putc(out, '(');
                seed_buf_put_u64(out, (uint64_t)sn->a);
                seed_buf_puts(out, " : UInt64) ");
            }
            seed_buf_put_u64(out, (uint64_t)sn->a);
            seed_buf_putc(out, '\n');
        } else if (sn->op == SEED_OP_IF || sn->op == SEED_OP_MATCH) {
            uint64_t mm = lean_collect_muts(u, stmts[i], 0U);
            if (mm != UINT64_C(0)) {
                uint32_t mv[64];
                uint32_t mc = lean_mask_to_list(mm, mv);
                emit_lean_indent(out, indent);
                seed_buf_puts(out, "let ");
                if (mc == 1U) {
                    if ((live_after[i] & lean_bit(mv[0])) != UINT64_C(0)) {
                        emit_lean_bvar(u, fn, mv[0], out);
                    } else {
                        seed_buf_putc(out, '_');
                    }
                } else {
                    seed_buf_putc(out, '(');
                    for (uint32_t k = 0U; k < mc; ++k) {
                        if (k > 0U) seed_buf_puts(out, ", ");
                        if ((live_after[i] & lean_bit(mv[k])) != UINT64_C(0)) {
                            emit_lean_bvar(u, fn, mv[k], out);
                        } else {
                            seed_buf_putc(out, '_');
                        }
                    }
                    seed_buf_putc(out, ')');
                }
                seed_buf_puts(out, " :=\n");
                emit_lean_indent(out, indent + 1U);
                emit_branch_with_muts_lean(u, fn, fi, stmts[i], mm, mv, mc, false,
                                           out, indent + 1U, depth + 1U);
                seed_buf_putc(out, '\n');
            }
        }
    }

    emit_lean_indent(out, indent);
    uint32_t ret_st = ret_unit_zero ? seed_fn_ret_struct_idx(u, fn) : UINT32_C(0xFFFFFFFF);
    if (emit_tail_val && ret_cnt > 0U) {
        seed_buf_putc(out, '(');
        if (tail_node > 0U) emit_expr_lean(u, fn, tail_node, out, depth + 1U);
        else emit_lean_default_val(u, ret_st, out);
        seed_buf_puts(out, ", ");
        emit_lean_tuple_vars(u, fn, ret_vars, ret_cnt, out);
        seed_buf_putc(out, ')');
    } else if (emit_tail_val) {
        if (tail_node > 0U) emit_expr_lean(u, fn, tail_node, out, depth + 1U);
        else emit_lean_default_val(u, ret_st, out);
    } else if (ret_cnt > 0U) {
        emit_lean_tuple_vars(u, fn, ret_vars, ret_cnt, out);
    } else if (ret_unit_zero) {
        emit_lean_default_val(u, ret_st, out);
    } else {
        seed_buf_puts(out, "()");
    }

    for (uint32_t i = 0U; i < 64U; ++i) {
        g_lean_local_slice[i] = saved_sl[i];
        g_lean_local_elem[i] = saved_el[i];
        g_lean_local_struct[i] = saved_st[i];
    }
}

/* Post-order pass: emit top-level structural-recursion helpers for every `step`. */
static void emit_step_helpers_lean(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t fi,
                                   uint32_t node, seed_buf_t *out, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 128U) return;
    uint32_t stmts[256];
    uint32_t sc = lean_flatten_block(u, node, stmts, 256U);

    uint8_t saved_sl[64];
    uint8_t saved_el[64];
    for (uint32_t i = 0U; i < 64U; ++i) {
        saved_sl[i] = g_lean_local_slice[i];
        saved_el[i] = g_lean_local_elem[i];
    }

    for (uint32_t i = 0U; i < sc; ++i) {
        uint32_t snode = stmts[i];
        const seed_skel_node_t *sn = &u->skel[snode];
        if (sn->op == SEED_OP_LET) {
            uint8_t psl = 0U, pel = 0U;
            lean_track_let_type(u, fn, sn, &psl, &pel);
            emit_step_helpers_lean(u, fn, fi, sn->b, out, depth + 1U);
            continue;
        }
        if (sn->op == SEED_OP_IF) {
            emit_step_helpers_lean(u, fn, fi, sn->b, out, depth + 1U);
            emit_step_helpers_lean(u, fn, fi, sn->c & 0xFFFFU, out, depth + 1U);
            continue;
        }
        if (sn->op == SEED_OP_MATCH) {
            uint32_t cur = sn->b;
            uint32_t guard = 0U;
            while (cur > 0U && cur < u->skel_count && guard < 64U) {
                const seed_skel_node_t *arm = &u->skel[cur];
                if (arm->op != SEED_OP_MATCH_ARM) break;
                emit_step_helpers_lean(u, fn, fi, arm->b, out, depth + 1U);
                cur = arm->c;
                guard++;
            }
            continue;
        }
        if (sn->op == SEED_OP_PROVIDE_SCOPE) {
            emit_step_helpers_lean(u, fn, fi, sn->c, out, depth + 1U);
            continue;
        }
        if (sn->op == SEED_OP_STEP) {
            bool has_lim = false, has_where = false;
            uint32_t lim_expr = 0U, where_expr = 0U, body_node = 0U, loop_lidx = 0U;
            lean_step_unpack(u, sn, &has_lim, &lim_expr, &has_where, &where_expr, &body_node,
                             &loop_lidx);

            uint8_t lp_sl = 0U, lp_el = 0U;
            if (loop_lidx < 64U) {
                lp_sl = g_lean_local_slice[loop_lidx];
                lp_el = g_lean_local_elem[loop_lidx];
                g_lean_local_slice[loop_lidx] = 0U;
                g_lean_local_elem[loop_lidx] = 0U;
            }
            /* Emit inner steps BEFORE this helper so Lean sees them in scope. */
            emit_step_helpers_lean(u, fn, fi, body_node, out, depth + 1U);

            uint32_t mv[64], fv[64], mc = 0U, fc = 0U;
            lean_step_sig_vars(u, sn, mv, &mc, fv, &fc);
            if (mc > 0U) {
                seed_buf_puts(out, "def ");
                emit_step_name(fi, snode, out);
                for (uint32_t k = 0U; k < fc; ++k) {
                    seed_buf_puts(out, " (");
                    emit_lean_bvar(u, fn, fv[k], out);
                    seed_buf_puts(out, " : ");
                    emit_lean_var_type(u, fn, fv[k], out);
                    seed_buf_putc(out, ')');
                }
                for (uint32_t k = 0U; k < mc; ++k) {
                    seed_buf_puts(out, " (");
                    emit_lean_bvar(u, fn, mv[k], out);
                    seed_buf_puts(out, " : ");
                    emit_lean_var_type(u, fn, mv[k], out);
                    seed_buf_putc(out, ')');
                }
                seed_buf_puts(out, " (v");
                seed_buf_put_u64(out, (uint64_t)loop_lidx);
                seed_buf_puts(out, " seed_lim : UInt64) (seed_fuel : Nat) : ");
                emit_lean_tuple_type(u, fn, mv, mc, out);
                seed_buf_puts(out, " :=\n"
                                   "  match seed_fuel with\n"
                                   "  | 0 => ");
                emit_lean_tuple_vars(u, fn, mv, mc, out);
                seed_buf_puts(out, "\n  | seed_rem + 1 =>\n"
                                   "    if v");
                seed_buf_put_u64(out, (uint64_t)loop_lidx);
                seed_buf_puts(out, " < seed_lim");
                if (has_where) {
                    seed_buf_puts(out, " && (");
                    emit_expr_lean(u, fn, where_expr, out, depth + 1U);
                    seed_buf_puts(out, " != (0 : UInt64))");
                }
                seed_buf_puts(out, " then\n      let ");
                emit_lean_tuple_vars(u, fn, mv, mc, out);
                seed_buf_puts(out, " :=\n");
                uint64_t mm = UINT64_C(0);
                for (uint32_t k = 0U; k < mc; ++k) mm |= lean_bit(mv[k]);
                emit_stmt_seq_lean(u, fn, fi, body_node, mm, mv, mc, false, false, NULL,
                                   out, 4U, depth + 1U);
                seed_buf_puts(out, "\n      ");
                emit_step_name(fi, snode, out);
                for (uint32_t k = 0U; k < fc; ++k) {
                    seed_buf_putc(out, ' ');
                    emit_lean_bvar(u, fn, fv[k], out);
                }
                for (uint32_t k = 0U; k < mc; ++k) {
                    seed_buf_putc(out, ' ');
                    emit_lean_bvar(u, fn, mv[k], out);
                }
                seed_buf_puts(out, " (v");
                seed_buf_put_u64(out, (uint64_t)loop_lidx);
                seed_buf_puts(out, " + (1 : UInt64)) seed_lim seed_rem\n"
                                   "    else ");
                emit_lean_tuple_vars(u, fn, mv, mc, out);
                seed_buf_puts(out, "\n\n");
            }
            if (loop_lidx < 64U) {
                g_lean_local_slice[loop_lidx] = lp_sl;
                g_lean_local_elem[loop_lidx] = lp_el;
            }
        }
    }

    for (uint32_t i = 0U; i < 64U; ++i) {
        g_lean_local_slice[i] = saved_sl[i];
        g_lean_local_elem[i] = saved_el[i];
    }
}

static void emit_lean_helpers(const lean_helpers_t *h, seed_buf_t *out) {
    if (h->ashr) {
        seed_buf_puts(out,
            "def seed_ashr_i64 (ux sh : UInt64) : UInt64 :=\n"
            "  let s : UInt64 := sh &&& (63 : UInt64)\n"
            "  let neg : UInt64 := (0 : UInt64) - (ux >>> (63 : UInt64))\n"
            "  let fill : UInt64 := if s != 0 then neg <<< (((64 : UInt64) - s) &&& (63 : UInt64)) else (0 : UInt64)\n"
            "  (ux >>> s) ||| fill\n\n");
    }
    if (h->sym_shr) {
        seed_buf_puts(out,
            "def seed_sym_shr_i64 (ux sh : UInt64) : UInt64 :=\n"
            "  let s : UInt64 := sh &&& (63 : UInt64)\n"
            "  let is_neg : UInt64 := ux >>> (63 : UInt64)\n"
            "  let mag : UInt64 := if is_neg != 0 then (0 : UInt64) - ux else ux\n"
            "  let half : UInt64 := if s != 0 then (1 : UInt64) <<< ((s - (1 : UInt64)) &&& (63 : UInt64)) else (0 : UInt64)\n"
            "  let res : UInt64 := (mag + half) >>> s\n"
            "  if is_neg != 0 then (0 : UInt64) - res else res\n\n");
    }
    if (h->mul_shr) {
        seed_buf_puts(out,
            "def seed_mul_shr_i64 (ua ub sh : UInt64) : UInt64 :=\n"
            "  let na : UInt64 := ua >>> (63 : UInt64)\n"
            "  let nb : UInt64 := ub >>> (63 : UInt64)\n"
            "  let neg : UInt64 := na ^^^ nb\n"
            "  let ma : UInt64 := if na != 0 then (0 : UInt64) - ua else ua\n"
            "  let mb : UInt64 := if nb != 0 then (0 : UInt64) - ub else ub\n"
            "  let mask : UInt64 := (0xFFFFFFFF : UInt64)\n"
            "  let a0 : UInt64 := ma &&& mask\n"
            "  let a1 : UInt64 := ma >>> (32 : UInt64)\n"
            "  let b0 : UInt64 := mb &&& mask\n"
            "  let b1 : UInt64 := mb >>> (32 : UInt64)\n"
            "  let p00 : UInt64 := a0 * b0\n"
            "  let p01 : UInt64 := a0 * b1\n"
            "  let p10 : UInt64 := a1 * b0\n"
            "  let p11 : UInt64 := a1 * b1\n"
            "  let mid : UInt64 := (p00 >>> (32 : UInt64)) + (p01 &&& mask) + (p10 &&& mask)\n"
            "  let lo : UInt64 := (p00 &&& mask) ||| (mid <<< (32 : UInt64))\n"
            "  let hi : UInt64 := p11 + (p01 >>> (32 : UInt64)) + (p10 >>> (32 : UInt64)) + (mid >>> (32 : UInt64))\n"
            "  let s : UInt64 := sh &&& (127 : UInt64)\n"
            "  let s64 : UInt64 := s &&& (63 : UInt64)\n"
            "  let carry : UInt64 := if s64 != 0 then hi <<< (((64 : UInt64) - s64) &&& (63 : UInt64)) else (0 : UInt64)\n"
            "  let mag : UInt64 := if s >= (64 : UInt64) then hi >>> s64 else (lo >>> s64) ||| carry\n"
            "  if neg != 0 then (0 : UInt64) - mag else mag\n\n");
    }
    if (h->add_sat) {
        seed_buf_puts(out,
            "def seed_sat_add_i64 (ua ub : UInt64) : UInt64 :=\n"
            "  let us : UInt64 := ua + ub\n"
            "  let s : UInt64 := (0x8000000000000000 : UInt64)\n"
            "  let ovf : UInt64 := ((ua ^^^ ub ^^^ (0xFFFFFFFFFFFFFFFF : UInt64)) &&& (ua ^^^ us)) &&& s\n"
            "  if ovf != 0 then (if (ua &&& s) != 0 then s else (0x7FFFFFFFFFFFFFFF : UInt64)) else us\n\n");
    }
    if (h->sub_sat) {
        seed_buf_puts(out,
            "def seed_sat_sub_i64 (ua ub : UInt64) : UInt64 :=\n"
            "  let ud : UInt64 := ua - ub\n"
            "  let s : UInt64 := (0x8000000000000000 : UInt64)\n"
            "  let ovf : UInt64 := ((ua ^^^ ub) &&& (ua ^^^ ud)) &&& s\n"
            "  if ovf != 0 then (if (ua &&& s) != 0 then s else (0x7FFFFFFFFFFFFFFF : UInt64)) else ud\n\n");
    }
    if (h->clz) {
        seed_buf_puts(out,
            "def seed_clz64_go (x : UInt64) (acc fuel : Nat) : UInt64 :=\n"
            "  match fuel with\n"
            "  | 0 => UInt64.ofNat acc\n"
            "  | f + 1 => if (x &&& (0x8000000000000000 : UInt64)) != 0 then UInt64.ofNat acc\n"
            "             else seed_clz64_go (x <<< (1 : UInt64)) (acc + 1) f\n\n"
            "def seed_clz64 (x : UInt64) : UInt64 :=\n"
            "  seed_clz64_go x 0 64\n\n");
    }
    if (h->ctz) {
        seed_buf_puts(out,
            "def seed_ctz64_go (x : UInt64) (acc fuel : Nat) : UInt64 :=\n"
            "  match fuel with\n"
            "  | 0 => UInt64.ofNat acc\n"
            "  | f + 1 => if (x &&& (1 : UInt64)) != 0 then UInt64.ofNat acc\n"
            "             else seed_ctz64_go (x >>> (1 : UInt64)) (acc + 1) f\n\n"
            "def seed_ctz64 (x : UInt64) : UInt64 :=\n"
            "  seed_ctz64_go x 0 64\n\n");
    }
    if (h->popcnt) {
        seed_buf_puts(out,
            "def seed_popcnt64 (x : UInt64) : UInt64 :=\n"
            "  let x1 : UInt64 := x - ((x >>> (1 : UInt64)) &&& (0x5555555555555555 : UInt64))\n"
            "  let x2 : UInt64 := (x1 &&& (0x3333333333333333 : UInt64)) + ((x1 >>> (2 : UInt64)) &&& (0x3333333333333333 : UInt64))\n"
            "  let x3 : UInt64 := (x2 + (x2 >>> (4 : UInt64))) &&& (0x0F0F0F0F0F0F0F0F : UInt64)\n"
            "  (x3 * (0x0101010101010101 : UInt64)) >>> (56 : UInt64)\n\n");
    }
    if (h->rot) {
        seed_buf_puts(out,
            "def seed_rotl64 (x k : UInt64) : UInt64 :=\n"
            "  let s : UInt64 := k &&& (63 : UInt64)\n"
            "  (x <<< s) ||| (x >>> (((64 : UInt64) - s) &&& (63 : UInt64)))\n\n"
            "def seed_rotr64 (x k : UInt64) : UInt64 :=\n"
            "  let s : UInt64 := k &&& (63 : UInt64)\n"
            "  (x >>> s) ||| (x <<< (((64 : UInt64) - s) &&& (63 : UInt64)))\n\n");
    }
    if (h->select) {
        seed_buf_puts(out,
            "def seed_select64 (c t f : UInt64) : UInt64 :=\n"
            "  if c != (0 : UInt64) then t else f\n\n");
    }
    if (h->slice) {
        seed_buf_puts(out,
            "structure SeedSlice where\n"
            "  data : List UInt64\n"
            "  off : Nat\n"
            "  len : Nat\n\n"
            "def seed_slice_mk (cap n : UInt64) : SeedSlice :=\n"
            "  let sz : Nat := Nat.min n.toNat cap.toNat\n"
            "  { data := List.replicate sz (0 : UInt64), off := 0, len := sz }\n\n"
            "def seed_slice_len (s : SeedSlice) : UInt64 :=\n"
            "  UInt64.ofNat s.len\n\n"
            "def seed_subslice (s : SeedSlice) (off req : UInt64) : SeedSlice :=\n"
            "  let o : Nat := off.toNat\n"
            "  if o >= s.len then { data := s.data, off := s.off, len := 0 }\n"
            "  else { data := s.data, off := s.off + o, len := Nat.min req.toNat (s.len - o) }\n\n"
            "def seed_slice_get (s : SeedSlice) (idx : UInt64) : UInt64 :=\n"
            "  let i : Nat := idx.toNat\n"
            "  if i < s.len then s.data.getD (s.off + i) (0 : UInt64) else (0 : UInt64)\n\n"
            "def seed_slice_set (s : SeedSlice) (idx val mask : UInt64) : SeedSlice :=\n"
            "  let i : Nat := idx.toNat\n"
            "  if i < s.len then { s with data := s.data.set (s.off + i) (val &&& mask) } else s\n\n");
    }
    if (h->slice_copy) {
        seed_buf_puts(out,
            "def seed_slice_copy_len (dstLen dstOff srcLen srcOff req : Nat) : Nat :=\n"
            "  if dstOff >= dstLen || srcOff >= srcLen then 0\n"
            "  else Nat.min req (Nat.min (dstLen - dstOff) (srcLen - srcOff))\n\n"
            "def seed_slice_copy_go (dst : SeedSlice) (dOff : Nat) (src : SeedSlice) (sOff : Nat)\n"
            "    (i rem : Nat) : SeedSlice :=\n"
            "  match rem with\n"
            "  | 0 => dst\n"
            "  | k + 1 =>\n"
            "    let b := (src.data.getD (src.off + sOff + i) (0 : UInt64)) &&& (0xFF : UInt64)\n"
            "    let dst1 := { dst with data := dst.data.set (dst.off + dOff + i) b }\n"
            "    seed_slice_copy_go dst1 dOff src sOff (i + 1) k\n\n"
            "def seed_slice_copy (dst : SeedSlice) (dstOff : UInt64) (src : SeedSlice)\n"
            "    (srcOff req : UInt64) : SeedSlice × UInt64 :=\n"
            "  let n := seed_slice_copy_len dst.len dstOff.toNat src.len srcOff.toNat req.toNat\n"
            "  (seed_slice_copy_go dst dstOff.toNat src srcOff.toNat 0 n, UInt64.ofNat n)\n\n");
    }
    if (h->slice_load32) {
        seed_buf_puts(out,
            "def seed_slice_load_u32_le (s : SeedSlice) (off : UInt64) : UInt64 :=\n"
            "  let o : Nat := off.toNat\n"
            "  if o <= s.len && s.len - o >= 4 then\n"
            "    let p := s.off + o\n"
            "    let b0 := (s.data.getD p (0 : UInt64)) &&& (0xFF : UInt64)\n"
            "    let b1 := (s.data.getD (p + 1) (0 : UInt64)) &&& (0xFF : UInt64)\n"
            "    let b2 := (s.data.getD (p + 2) (0 : UInt64)) &&& (0xFF : UInt64)\n"
            "    let b3 := (s.data.getD (p + 3) (0 : UInt64)) &&& (0xFF : UInt64)\n"
            "    b0 ||| (b1 <<< (8 : UInt64)) ||| (b2 <<< (16 : UInt64)) ||| (b3 <<< (24 : UInt64))\n"
            "  else (0 : UInt64)\n\n");
    }
    if (h->slice_load64) {
        seed_buf_puts(out,
            "def seed_slice_load_u64_le (s : SeedSlice) (off : UInt64) : UInt64 :=\n"
            "  let o : Nat := off.toNat\n"
            "  if o <= s.len && s.len - o >= 8 then\n"
            "    let p := s.off + o\n"
            "    let b0 := (s.data.getD p (0 : UInt64)) &&& (0xFF : UInt64)\n"
            "    let b1 := (s.data.getD (p + 1) (0 : UInt64)) &&& (0xFF : UInt64)\n"
            "    let b2 := (s.data.getD (p + 2) (0 : UInt64)) &&& (0xFF : UInt64)\n"
            "    let b3 := (s.data.getD (p + 3) (0 : UInt64)) &&& (0xFF : UInt64)\n"
            "    let b4 := (s.data.getD (p + 4) (0 : UInt64)) &&& (0xFF : UInt64)\n"
            "    let b5 := (s.data.getD (p + 5) (0 : UInt64)) &&& (0xFF : UInt64)\n"
            "    let b6 := (s.data.getD (p + 6) (0 : UInt64)) &&& (0xFF : UInt64)\n"
            "    let b7 := (s.data.getD (p + 7) (0 : UInt64)) &&& (0xFF : UInt64)\n"
            "    let lo := b0 ||| (b1 <<< (8 : UInt64)) ||| (b2 <<< (16 : UInt64)) ||| (b3 <<< (24 : UInt64))\n"
            "    let hi := b4 ||| (b5 <<< (8 : UInt64)) ||| (b6 <<< (16 : UInt64)) ||| (b7 <<< (24 : UInt64))\n"
            "    lo ||| (hi <<< (32 : UInt64))\n"
            "  else (0 : UInt64)\n\n");
    }
    if (h->slice_store32) {
        seed_buf_puts(out,
            "def seed_slice_store_u32_le (dst : SeedSlice) (off val : UInt64) : SeedSlice × UInt64 :=\n"
            "  let o : Nat := off.toNat\n"
            "  if o <= dst.len && dst.len - o >= 4 then\n"
            "    let p := dst.off + o\n"
            "    let d0 := dst.data.set p (val &&& (0xFF : UInt64))\n"
            "    let d1 := d0.set (p + 1) ((val >>> (8 : UInt64)) &&& (0xFF : UInt64))\n"
            "    let d2 := d1.set (p + 2) ((val >>> (16 : UInt64)) &&& (0xFF : UInt64))\n"
            "    let d3 := d2.set (p + 3) ((val >>> (24 : UInt64)) &&& (0xFF : UInt64))\n"
            "    ({ dst with data := d3 }, (4 : UInt64))\n"
            "  else (dst, (0 : UInt64))\n\n");
    }
    if (h->slice_store64) {
        seed_buf_puts(out,
            "def seed_slice_store_u64_le (dst : SeedSlice) (off val : UInt64) : SeedSlice × UInt64 :=\n"
            "  let o : Nat := off.toNat\n"
            "  if o <= dst.len && dst.len - o >= 8 then\n"
            "    let p := dst.off + o\n"
            "    let d0 := dst.data.set p (val &&& (0xFF : UInt64))\n"
            "    let d1 := d0.set (p + 1) ((val >>> (8 : UInt64)) &&& (0xFF : UInt64))\n"
            "    let d2 := d1.set (p + 2) ((val >>> (16 : UInt64)) &&& (0xFF : UInt64))\n"
            "    let d3 := d2.set (p + 3) ((val >>> (24 : UInt64)) &&& (0xFF : UInt64))\n"
            "    let d4 := d3.set (p + 4) ((val >>> (32 : UInt64)) &&& (0xFF : UInt64))\n"
            "    let d5 := d4.set (p + 5) ((val >>> (40 : UInt64)) &&& (0xFF : UInt64))\n"
            "    let d6 := d5.set (p + 6) ((val >>> (48 : UInt64)) &&& (0xFF : UInt64))\n"
            "    let d7 := d6.set (p + 7) ((val >>> (56 : UInt64)) &&& (0xFF : UInt64))\n"
            "    ({ dst with data := d7 }, (8 : UInt64))\n"
            "  else (dst, (0 : UInt64))\n\n");
    }
}

#define LEAN_KAT_MAX_STEP_COST UINT32_C(16)

static uint32_t lean_node_step_cost(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 24U) {
        return (depth > 24U) ? UINT32_C(999999) : UINT32_C(0);
    }
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_SLICE_LEN || n->op == SEED_OP_SLICE_SUB ||
        n->op == SEED_OP_SLICE_FROM || n->op == SEED_OP_INDEX_GET ||
        n->op == SEED_OP_INDEX_SET || n->op == SEED_OP_SLICE_COPY ||
        n->op == SEED_OP_SLICE_LOAD_U32 || n->op == SEED_OP_SLICE_LOAD_U64 ||
        n->op == SEED_OP_SLICE_STORE_U32 || n->op == SEED_OP_SLICE_STORE_U64) {
        return UINT32_C(999999);
    }
    if (n->op == SEED_OP_STEP) {
        bool has_lim = false, has_where = false;
        uint32_t lim_expr = 0U, where_expr = 0U, body_node = 0U, loop_lidx = 0U;
        lean_step_unpack(u, n, &has_lim, &lim_expr, &has_where, &where_expr, &body_node,
                         &loop_lidx);
        uint32_t inner = lean_node_step_cost(u, body_node, depth + 1U);
        uint32_t iters = n->a;
        if (iters > LEAN_KAT_MAX_STEP_COST || inner > LEAN_KAT_MAX_STEP_COST) {
            return UINT32_C(999999);
        }
        uint32_t mult = (inner > 0U) ? inner : UINT32_C(1);
        uint32_t prod = iters * mult;
        return (prod > LEAN_KAT_MAX_STEP_COST) ? UINT32_C(999999) : prod;
    }
    if (n->op == SEED_OP_CALL) {
        int32_t cfi = lean_find_fn_idx(u, n->a);
        if (cfi < 0 || (uint32_t)cfi >= SEED_MAX_FNS || g_lean_skipped[(uint32_t)cfi] != 0U) {
            return UINT32_C(999999);
        }
        uint32_t ac = lean_node_step_cost(u, n->b, depth + 1U);
        uint32_t cc = lean_node_step_cost(u, u->fns[(uint32_t)cfi].body_root, depth + 1U);
        uint32_t sum = ac + cc;
        return (sum > LEAN_KAT_MAX_STEP_COST) ? UINT32_C(999999) : sum;
    }
    if (n->op == SEED_OP_CONST || n->op == SEED_OP_BOOL || n->op == SEED_OP_BVAR ||
        n->op == SEED_OP_FN_REF || n->op == SEED_OP_UNCOMPUTE) {
        return UINT32_C(0);
    }
    if (n->op == SEED_OP_STRUCT_LIT) {
        uint32_t st_idx = lean_struct_lit_idx(u, n);
        uint32_t sum = 0U;
        uint32_t cur = n->b;
        uint32_t g = 0U;
        while (cur > 0U && cur < u->skel_count && g < SEED_MAX_FIELDS) {
            const seed_skel_node_t *arg = &u->skel[cur];
            if (arg->op != SEED_OP_ARG) break;
            bool found = false, is_vec = false;
            (void)lean_field_mask(u, st_idx, arg->c, &found, &is_vec);
            if (!is_vec) sum += lean_node_step_cost(u, arg->a, depth + 1U);
            cur = arg->b;
            g++;
        }
        return (sum > LEAN_KAT_MAX_STEP_COST) ? UINT32_C(999999) : sum;
    }
    if (n->op == SEED_OP_FIELD_GET) {
        return lean_node_step_cost(u, n->a, depth + 1U);
    }
    if (n->op == SEED_OP_FIELD_SET) {
        uint32_t c0 = lean_node_step_cost(u, n->a, depth + 1U);
        uint32_t c1 = lean_node_step_cost(u, n->c, depth + 1U);
        uint32_t sum = c0 + c1;
        return (sum > LEAN_KAT_MAX_STEP_COST) ? UINT32_C(999999) : sum;
    }
    if (n->op == SEED_OP_LET) {
        if (n->slot_idx > 0U && n->slot_idx < u->slot_count) {
            uint8_t tk = u->slots[n->slot_idx].type_kind;
            if (tk == (uint8_t)SEED_TY_ARENA || tk == (uint8_t)SEED_TY_SLICE) {
                return UINT32_C(999999);
            }
        }
        return lean_node_step_cost(u, n->b, depth + 1U);
    }
    if (n->op == SEED_OP_IF) {
        uint32_t c0 = lean_node_step_cost(u, n->a, depth + 1U);
        uint32_t c1 = lean_node_step_cost(u, n->b, depth + 1U);
        uint32_t c2 = lean_node_step_cost(u, n->c & 0xFFFFU, depth + 1U);
        uint32_t mx = (c1 > c2) ? c1 : c2;
        uint32_t sum = c0 + mx;
        return (sum > LEAN_KAT_MAX_STEP_COST) ? UINT32_C(999999) : sum;
    }
    if (n->op == SEED_OP_MATCH) {
        uint32_t c0 = lean_node_step_cost(u, n->a, depth + 1U);
        uint32_t c1 = lean_node_step_cost(u, n->b, depth + 1U);
        uint32_t sum = c0 + c1;
        return (sum > LEAN_KAT_MAX_STEP_COST) ? UINT32_C(999999) : sum;
    }
    if (n->op == SEED_OP_MATCH_ARM) {
        uint32_t c0 = ((n->flags & 8U) != 0U) ? lean_node_step_cost(u, n->a, depth + 1U) : 0U;
        uint32_t c1 = lean_node_step_cost(u, n->b, depth + 1U);
        uint32_t c2 = lean_node_step_cost(u, n->c, depth + 1U);
        uint32_t mx = (c1 > c2) ? c1 : c2;
        uint32_t sum = c0 + mx;
        return (sum > LEAN_KAT_MAX_STEP_COST) ? UINT32_C(999999) : sum;
    }
    if (n->op == SEED_OP_PROVIDE_SCOPE) {
        uint32_t c0 = lean_node_step_cost(u, n->b, depth + 1U);
        uint32_t c1 = lean_node_step_cost(u, n->c, depth + 1U);
        uint32_t sum = c0 + c1;
        return (sum > LEAN_KAT_MAX_STEP_COST) ? UINT32_C(999999) : sum;
    }
    if (n->op == SEED_OP_MUL_SHR || n->op == SEED_OP_SELECT) {
        uint32_t c0 = lean_node_step_cost(u, n->a, depth + 1U);
        uint32_t c1 = lean_node_step_cost(u, n->b, depth + 1U);
        uint32_t c2 = lean_node_step_cost(u, n->c, depth + 1U);
        uint32_t sum = c0 + c1 + c2;
        return (sum > LEAN_KAT_MAX_STEP_COST) ? UINT32_C(999999) : sum;
    }
    if (n->op == SEED_OP_CLZ || n->op == SEED_OP_CTZ) {
        uint32_t c0 = lean_node_step_cost(u, n->a, depth + 1U);
        uint32_t sum = c0 + UINT32_C(8);
        return (sum > LEAN_KAT_MAX_STEP_COST) ? UINT32_C(999999) : sum;
    }
    if (n->op == SEED_OP_STRUCT_LIT) {
        uint32_t st_idx = lean_struct_lit_idx(u, n);
        uint32_t sum = 0U;
        uint32_t cur = n->b;
        uint32_t g = 0U;
        while (cur > 0U && cur < u->skel_count && g < SEED_MAX_FIELDS) {
            const seed_skel_node_t *arg = &u->skel[cur];
            if (arg->op != SEED_OP_ARG) break;
            bool found = false, is_vec = false;
            (void)lean_field_mask(u, st_idx, arg->c, &found, &is_vec);
            if (!is_vec) sum += lean_node_step_cost(u, arg->a, depth + 1U);
            cur = arg->b;
            g++;
        }
        return (sum > LEAN_KAT_MAX_STEP_COST) ? UINT32_C(999999) : sum;
    }
    if (n->op == SEED_OP_FIELD_GET) {
        return lean_node_step_cost(u, n->a, depth + 1U);
    }
    if (n->op == SEED_OP_FIELD_SET) {
        uint32_t c0 = lean_node_step_cost(u, n->a, depth + 1U);
        uint32_t c1 = lean_node_step_cost(u, n->c, depth + 1U);
        uint32_t sum = c0 + c1;
        return (sum > LEAN_KAT_MAX_STEP_COST) ? UINT32_C(999999) : sum;
    }
    if (n->op == SEED_OP_NOP || n->op == SEED_OP_NEG || n->op == SEED_OP_BNOT ||
        n->op == SEED_OP_LNOT || n->op == SEED_OP_POPCNT) {
        return lean_node_step_cost(u, n->a, depth + 1U);
    }
    if (n->op == SEED_OP_SUPERPOS_UNIFORM) {
        return lean_node_step_cost(u, n->b, depth + 1U);
    }
    uint32_t ca = lean_node_step_cost(u, n->a, depth + 1U);
    uint32_t cb = lean_node_step_cost(u, n->b, depth + 1U);
    uint32_t sum = ca + cb;
    return (sum > LEAN_KAT_MAX_STEP_COST) ? UINT32_C(999999) : sum;
}

static bool lean_kat_stmt_is_pure_let(const seed_unit_t *u, const seed_skel_node_t *sn) {
    if (!u || !sn || sn->op != SEED_OP_LET) return false;
    if (sn->slot_idx > 0U && sn->slot_idx < u->slot_count) {
        uint8_t tk = u->slots[sn->slot_idx].type_kind;
        if (tk == (uint8_t)SEED_TY_ARENA || tk == (uint8_t)SEED_TY_SLICE ||
            tk == (uint8_t)SEED_TY_VECTOR) {
            return false;
        }
    }
    if (lean_node_unsupported(u, sn->b, 0U, true)) return false;
    if (lean_collect_muts(u, sn->b, 0U) != UINT64_C(0)) return false;
    if (lean_node_step_cost(u, sn->b, 0U) > LEAN_KAT_MAX_STEP_COST) return false;
    return true;
}

static bool lean_kat_assert_eligible(const seed_unit_t *u, const uint32_t *stmts, uint32_t si,
                                     const uint8_t *pure_let, uint64_t bad_locals,
                                     uint8_t *keep_out) {
    const seed_skel_node_t *sn = &u->skel[stmts[si]];
    if (sn->op != SEED_OP_ASSERT_EQ) return false;
    if (lean_node_unsupported(u, sn->a, 0U, true) ||
        lean_node_unsupported(u, sn->b, 0U, true)) {
        return false;
    }
    if (lean_node_step_cost(u, sn->a, 0U) > LEAN_KAT_MAX_STEP_COST ||
        lean_node_step_cost(u, sn->b, 0U) > LEAN_KAT_MAX_STEP_COST) {
        return false;
    }
    for (uint32_t j = 0U; j < si; ++j) keep_out[j] = 0U;
    uint64_t need = lean_collect_refs(u, sn->a, 0U) | lean_collect_refs(u, sn->b, 0U);
    if ((need & bad_locals) != UINT64_C(0)) return false;
    for (uint32_t rj = si; rj > 0U; --rj) {
        uint32_t j = rj - 1U;
        const seed_skel_node_t *ln = &u->skel[stmts[j]];
        if (ln->op == SEED_OP_LET && (need & lean_bit(ln->a)) != UINT64_C(0)) {
            if (!pure_let[j]) return false;
            keep_out[j] = 1U;
            need = (need & ~lean_bit(ln->a)) | lean_collect_refs(u, ln->b, 0U);
            if ((need & bad_locals) != UINT64_C(0)) return false;
        }
    }
    return need == UINT64_C(0);
}

static uint32_t lean_test_process_kats(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                       lean_helpers_t *scan_helpers, uint32_t *kat_idx,
                                       seed_buf_t *emit_out) {
    if (!u || !fn || !fn->is_test || fn->is_prop || fn->param_count != 0U) return 0U;
    uint32_t stmts[256];
    uint32_t sc = lean_flatten_block(u, fn->body_root, stmts, 256U);
    if (sc == 0U) return 0U;
    uint8_t pure_let[256];
    uint8_t keep[256];
    uint64_t bad_locals = UINT64_C(0);
    uint32_t kats = 0U;
    if (emit_out) {
        for (uint32_t i = 0U; i < 64U; ++i) {
            g_lean_local_slice[i] = 0U;
            g_lean_local_elem[i] = 0U;
        }
    }
    for (uint32_t si = 0U; si < sc; ++si) {
        const seed_skel_node_t *sn = &u->skel[stmts[si]];
        pure_let[si] = 0U;
        if (sn->op == SEED_OP_LET) {
            if (lean_kat_stmt_is_pure_let(u, sn)) {
                pure_let[si] = 1U;
                bad_locals &= ~lean_bit(sn->a);
            } else {
                bad_locals |= lean_bit(sn->a) | lean_collect_muts(u, sn->b, 0U);
            }
        } else if (sn->op == SEED_OP_ASSERT_EQ) {
            if (!lean_kat_assert_eligible(u, stmts, si, pure_let, bad_locals, keep)) continue;
            kats++;
            if (scan_helpers) {
                for (uint32_t j = 0U; j < si; ++j) {
                    if (keep[j]) {
                        scan_helpers_needed(u, u->skel[stmts[j]].b, 0U, scan_helpers);
                    }
                }
                scan_helpers_needed(u, sn->a, 0U, scan_helpers);
                scan_helpers_needed(u, sn->b, 0U, scan_helpers);
            }
            if (emit_out && kat_idx) {
                seed_buf_puts(emit_out, "theorem seed_kat_");
                seed_buf_put_u64(emit_out, (uint64_t)(*kat_idx)++);
                seed_buf_puts(emit_out, " :\n");
                for (uint32_t j = 0U; j < si; ++j) {
                    if (!keep[j]) continue;
                    const seed_skel_node_t *ln = &u->skel[stmts[j]];
                    uint8_t psl = 0U, pel = 0U;
                    lean_track_let_type(u, fn, ln, &psl, &pel);
                    seed_buf_puts(emit_out, "  let v");
                    seed_buf_put_u64(emit_out, (uint64_t)ln->a);
                    seed_buf_puts(emit_out, " : ");
                    emit_lean_var_type(u, fn, ln->a, emit_out);
                    seed_buf_puts(emit_out, " := ");
                    emit_expr_lean(u, fn, ln->b, emit_out, 0U);
                    seed_buf_putc(emit_out, '\n');
                }
                seed_buf_puts(emit_out, "  (");
                emit_expr_lean(u, fn, sn->a, emit_out, 0U);
                seed_buf_puts(emit_out, ") = (");
                emit_expr_lean(u, fn, sn->b, emit_out, 0U);
                seed_buf_puts(emit_out, ") := rfl\n\n");
            }
        } else {
            bad_locals |= lean_collect_muts(u, stmts[si], 0U);
        }
    }
    return kats;
}

bool seed_emit_lean_spec_ex(const seed_unit_t *u, seed_buf_t *out, bool emit_eval_main) {
    if (!u || !out) return false;

    for (uint32_t fi = 0U; fi < u->fn_count && fi < SEED_MAX_FNS; ++fi) {
        g_lean_skipped[fi] = lean_fn_base_skip(u, &u->fns[fi]) ? 1U : 0U;
    }
    /* Fixed-point propagation: skip callers of skipped/mut-slice callees. */
    for (uint32_t pass = 0U; pass < 8U; ++pass) {
        bool changed = false;
        for (uint32_t fi = 0U; fi < u->fn_count && fi < SEED_MAX_FNS; ++fi) {
            if (g_lean_skipped[fi] != 0U) continue;
            if (lean_node_unsupported(u, u->fns[fi].body_root, 0U, true)) {
                g_lean_skipped[fi] = 1U;
                changed = true;
            }
        }
        if (!changed) break;
    }

    uint32_t total_fns = 0U;
    uint32_t emitted_fns = 0U;
    uint32_t skipped_fns = 0U;
    uint32_t kat_total = 0U;
    lean_helpers_t helpers;
    seed_memset_s(&helpers, 0U, sizeof(helpers));

    for (uint32_t fi = 0U; fi < u->fn_count && fi < SEED_MAX_FNS; ++fi) {
        const seed_fn_decl_t *fn = &u->fns[fi];
        if (fn->is_test) {
            kat_total += lean_test_process_kats(u, fn, &helpers, NULL, NULL);
            continue;
        }
        if (fn->is_prop) continue;
        total_fns++;
        if (g_lean_skipped[fi] != 0U) skipped_fns++;
        else emitted_fns++;
    }

    for (uint32_t fi = 0U; fi < u->fn_count && fi < SEED_MAX_FNS; ++fi) {
        const seed_fn_decl_t *fn = &u->fns[fi];
        if (fn->is_test || fn->is_prop || g_lean_skipped[fi] != 0U) continue;
        for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
            uint32_t sl = fn->params[pi].slot_idx;
            if (sl < u->slot_count && u->slots[sl].type_kind == (uint8_t)SEED_TY_SLICE) {
                helpers.slice = true;
            }
        }
        scan_helpers_needed(u, fn->body_root, 0U, &helpers);
    }

    seed_buf_puts(out,
        "-- SPDX-License-Identifier: MIT\n"
        "-- Auto-generated Pure-Init Lean 4 spec v2.1 (0 imports, 0 .olean).\n"
        "-- coverage: emitted=");
    seed_buf_put_u64(out, (uint64_t)emitted_fns);
    seed_buf_putc(out, '/');
    seed_buf_put_u64(out, (uint64_t)total_fns);
    seed_buf_puts(out, " skipped=");
    seed_buf_put_u64(out, (uint64_t)skipped_fns);
    seed_buf_puts(out, " theorems=");
    seed_buf_put_u64(out, (uint64_t)kat_total);
    seed_buf_puts(out, "\n\n");

    emit_lean_helpers(&helpers, out);

    /* Emit Pure-Init Lean structures for all non-alias struct / cell64 types. */
    for (uint32_t ti = 0U; ti < u->type_count; ++ti) {
        const seed_type_decl_t *td = &u->types[ti];
        if (td->is_alias) continue;
        seed_buf_puts(out, "structure ");
        emit_lean_struct_name(u, ti, out);
        seed_buf_puts(out, " where\n");
        uint32_t fc = 0U;
        for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
            if (td->fields[fi].type_kind == (uint8_t)SEED_TY_VECTOR) continue;
            char fn_n[SEED_MAX_IDENT];
            seed_sym_read(u, td->fields[fi].name_sym, fn_n, sizeof(fn_n));
            seed_buf_puts(out, "  ");
            seed_buf_puts(out, fn_n);
            seed_buf_puts(out, " : UInt64 := (0 : UInt64)\n");
            fc++;
        }
        if (fc == 0U) {
            seed_buf_puts(out, "  _empty : UInt64 := (0 : UInt64)\n");
        }
        seed_buf_putc(out, '\n');
    }

    for (uint32_t fi = 0U; fi < u->fn_count && fi < SEED_MAX_FNS; ++fi) {
        const seed_fn_decl_t *fn = &u->fns[fi];
        if (fn->is_test || fn->is_prop) continue;
        char fname[SEED_MAX_IDENT];
        seed_sym_read(u, fn->name_sym, fname, sizeof(fname));
        if (g_lean_skipped[fi] != 0U) {
            seed_buf_puts(out, "-- struct/hostio/gpu kernel seed_fn_");
            seed_buf_puts(out, fname);
            seed_buf_puts(out, " (verified via C17/WASM/auditor bug+asm)\n\n");
            continue;
        }
        for (uint32_t i = 0U; i < 64U; ++i) {
            g_lean_local_slice[i] = 0U;
            g_lean_local_elem[i] = 0U;
            g_lean_local_struct[i] = UINT32_C(0xFFFFFFFF);
        }
        g_lean_cur_fi = fi;
        emit_step_helpers_lean(u, fn, fi, fn->body_root, out, 0U);

        seed_buf_t bbuf;
        bbuf.buf = g_lean_fn_body;
        bbuf.cap = sizeof(g_lean_fn_body);
        bbuf.len = 0U;
        bbuf.overflow = false;
        g_lean_fn_body[0] = '\0';
        emit_stmt_seq_lean(u, fn, fi, fn->body_root, UINT64_C(0), NULL, 0U, true, true,
                           NULL, &bbuf, 1U, 0U);
        if (bbuf.overflow) out->overflow = true;

        seed_buf_puts(out, "def seed_fn_");
        seed_buf_puts(out, fname);
        for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
            char pn[SEED_MAX_IDENT];
            seed_sym_read(u, fn->params[pi].name_sym, pn, sizeof(pn));
            seed_buf_puts(out, " (");
            if (!lean_body_mentions_ident(g_lean_fn_body, pn)) seed_buf_putc(out, '_');
            seed_buf_puts(out, pn);
            seed_buf_puts(out, " : ");
            emit_lean_var_type(u, fn, pi, out);
            seed_buf_putc(out, ')');
        }
        seed_buf_puts(out, " : ");
        uint32_t ret_st = seed_fn_ret_struct_idx(u, fn);
        if (ret_st < u->type_count) {
            emit_lean_struct_name(u, ret_st, out);
        } else {
            seed_buf_puts(out, "UInt64");
        }
        seed_buf_puts(out, " :=\n");
        seed_buf_puts(out, g_lean_fn_body);
        seed_buf_puts(out, "\n\n");
    }

    if (kat_total > 0U) {
        uint32_t kat_idx = 0U;
        for (uint32_t fi = 0U; fi < u->fn_count && fi < SEED_MAX_FNS; ++fi) {
            const seed_fn_decl_t *fn = &u->fns[fi];
            if (fn->is_test) {
                (void)lean_test_process_kats(u, fn, NULL, &kat_idx, out);
            }
        }
    }

    if (emit_eval_main) {
        uint32_t printed = 0U;
        seed_buf_puts(out, "def main : IO Unit := do\n");
        for (uint32_t fi = 0U; fi < u->fn_count && fi < SEED_MAX_FNS; ++fi) {
            const seed_fn_decl_t *fn = &u->fns[fi];
            if (!fn->is_pub || fn->is_test || fn->is_prop || fn->param_count != 0U) continue;
            if (g_lean_skipped[fi] != 0U) continue;
            char fname[SEED_MAX_IDENT];
            seed_sym_read(u, fn->name_sym, fname, sizeof(fname));
            seed_buf_puts(out, "  IO.println s!\"");
            seed_buf_puts(out, fname);
            seed_buf_puts(out, "={seed_fn_");
            seed_buf_puts(out, fname);
            seed_buf_puts(out, "}\"\n");
            printed++;
        }
        if (printed == 0U) {
            seed_buf_puts(out, "  IO.println \"ok\"\n");
        }
    }
    return !out->overflow;
}

bool seed_emit_lean_spec(const seed_unit_t *u, seed_buf_t *out) {
    return seed_emit_lean_spec_ex(u, out, false);
}
