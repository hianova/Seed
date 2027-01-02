/* SPDX-License-Identifier: MIT */
#include "seed_common.h"

/* ============================================================================
 * SEED_EMIT_C17 — Ring-0 Pure-GPR C17 & Zero-Padding POD ABI Emitter (v0.2)
 * ============================================================================
 * Emits freestanding C17/C++20 with:
 *   - 0 heap, 0 libc, 0 FPU/SIMD, 0 hardware division, 0 indirect calls
 *   - 0 NSW UB (all integer arithmetic uses unsigned wrapping helpers)
 *   - Branchless ccmn-free boolean AND/OR for 100% IR+ASM refine
 *   - Exact pure-GPR ashr / sym_shr / mul_shr (zero __int128 dependency)
 *   - SymTable fiber NEVER emitted into code/data (zero /Users/ path leaks)
 * ============================================================================ */

static void emit_c_type(seed_buf_t *out, uint8_t ty, uint8_t bw) {
    if (ty == (uint8_t)SEED_TY_R4) {
        seed_buf_puts(out, "seed_r4_t");
    } else if (ty == (uint8_t)SEED_TY_BOOL) {
        seed_buf_puts(out, "uint8_t");
    } else if (ty == (uint8_t)SEED_TY_U8 || bw == 8U) {
        seed_buf_puts(out, (ty == SEED_TY_I8) ? "int8_t" : "uint8_t");
    } else if (bw == 16U) {
        seed_buf_puts(out, (ty == SEED_TY_I16 || ty == SEED_TY_SCALED) ? "int16_t" : "uint16_t");
    } else if (bw == 32U) {
        seed_buf_puts(out, (ty == SEED_TY_I32 || ty == SEED_TY_SCALED) ? "int32_t" : "uint32_t");
    } else {
        seed_buf_puts(out, (ty == SEED_TY_U64 || ty == SEED_TY_GROUPBITS || ty == SEED_TY_SECRET)
                               ? "uint64_t"
                               : "int64_t");
    }
}

static void emit_bvar_name(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t lidx,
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

static uint32_t g_c_local_struct[64];
static uint8_t g_c_local_slice_elem[64];
static uint32_t g_c_local_arena_cap[64];
static uint8_t g_c_local_is_r4[64];
static bool g_c_in_test = false;
static bool g_c_ring0_strict = false;
static bool g_c_fn_is_secret = false;
static uint32_t g_c_secret_locals[64];
static uint32_t g_c_secret_local_cnt = 0U;

static bool fn_ret_is_r4(const seed_unit_t *u, const seed_fn_decl_t *fn) {
    if (!u || !fn || fn->is_test || fn->is_prop || fn->ret_slot >= u->slot_count) {
        return false;
    }
    return u->slots[fn->ret_slot].type_kind == (uint8_t)SEED_TY_R4;
}

static bool param_is_r4(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t pi) {
    if (!u || !fn || pi >= fn->param_count) return false;
    uint32_t sl = fn->params[pi].slot_idx;
    return sl < u->slot_count && u->slots[sl].type_kind == (uint8_t)SEED_TY_R4;
}

static void c_secret_track_local(uint32_t lidx) {
    if (!g_c_fn_is_secret || g_c_in_test) return;
    for (uint32_t i = 0U; i < g_c_secret_local_cnt; ++i) {
        if (g_c_secret_locals[i] == lidx) return;
    }
    if (g_c_secret_local_cnt < 64U) {
        g_c_secret_locals[g_c_secret_local_cnt++] = lidx;
    }
}

static void emit_c_zeroize_range(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                 uint32_t from_idx, bool include_params, seed_buf_t *out) {
    if (!g_c_fn_is_secret || g_c_in_test) return;
    for (uint32_t i = from_idx; i < g_c_secret_local_cnt; ++i) {
        uint32_t lidx = g_c_secret_locals[i];
        if (lidx < 64U && g_c_local_is_r4[lidx] == 1U) {
            seed_buf_puts(out, "    seed_zeroize_r4(&v");
        } else {
            seed_buf_puts(out, "    seed_zeroize_u64(&v");
        }
        seed_buf_put_u64(out, (uint64_t)lidx);
        seed_buf_puts(out, ");\n");
    }
    if (include_params) {
        for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
            const seed_param_t *pr = &fn->params[pi];
            bool is_slice = (pr->slot_idx < u->slot_count &&
                             u->slots[pr->slot_idx].type_kind == (uint8_t)SEED_TY_SLICE);
            bool is_struct = (pr->type_idx < u->type_count && !u->types[pr->type_idx].is_alias);
            bool is_r4 = param_is_r4(u, fn, pi);
            if (!is_slice && !is_struct) {
                char pn[SEED_MAX_IDENT];
                seed_sym_read(u, pr->name_sym, pn, sizeof(pn));
                seed_buf_puts(out, is_r4 ? "    seed_zeroize_r4(&" : "    seed_zeroize_u64(&");
                seed_buf_puts(out, pn);
                seed_buf_puts(out, ");\n");
            }
        }
    }
}

static const char *slice_elem_suffix(uint8_t et) {
    if (et == (uint8_t)SEED_TY_U32) return "u32";
    if (et == (uint8_t)SEED_TY_U64) return "u64";
    if (et == (uint8_t)SEED_TY_I64) return "i64";
    return "u8";
}

static const char *slice_elem_c_type(uint8_t et) {
    if (et == (uint8_t)SEED_TY_U32) return "uint32_t";
    if (et == (uint8_t)SEED_TY_U64) return "uint64_t";
    if (et == (uint8_t)SEED_TY_I64) return "int64_t";
    return "uint8_t";
}

static uint8_t expr_slice_elem(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t node,
                               uint32_t depth) {
    if (!u || !fn || node == 0U || node >= u->skel_count || depth > 64U) return 0U;
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_NOP) return expr_slice_elem(u, fn, n->a, depth + 1U);
    if (n->op == SEED_OP_BVAR) {
        if (n->a < fn->param_count) {
            uint32_t sl = fn->params[n->a].slot_idx;
            if (sl < u->slot_count && u->slots[sl].type_kind == (uint8_t)SEED_TY_SLICE) {
                return u->slots[sl].pad0 > 0U ? u->slots[sl].pad0 : (uint8_t)SEED_TY_U8;
            }
            return 0U;
        }
        if (n->a < 64U) return g_c_local_slice_elem[n->a];
        return 0U;
    }
    if (n->op == SEED_OP_SLICE_SUB) return expr_slice_elem(u, fn, n->a, depth + 1U);
    if (n->op == SEED_OP_SLICE_FROM) {
        uint8_t et = expr_slice_elem(u, fn, n->a, depth + 1U);
        return et > 0U ? et : (uint8_t)SEED_TY_U8;
    }
    if (n->op == SEED_OP_CALL && n->flags == 1U) {
        char cn[SEED_MAX_IDENT];
        seed_sym_read(u, n->a, cn, sizeof(cn));
        if (seed_streq(cn, "host_workspace")) {
            return (uint8_t)SEED_TY_U8;
        }
    }
    return 0U;
}

static uint32_t expr_arena_cap(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t node) {
    if (!u || !fn || node == 0U || node >= u->skel_count) return 0U;
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_BVAR && n->a < 64U) return g_c_local_arena_cap[n->a];
    return 0U;
}

static uint32_t find_type_idx_by_sym(const seed_unit_t *u, uint32_t sym) {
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

static int32_t c_find_fn_idx(const seed_unit_t *u, uint32_t sym) {
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, sym, target, sizeof(target));
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        if (u->fns[fi].is_test || u->fns[fi].is_prop) continue;
        char fn[SEED_MAX_IDENT];
        seed_sym_read(u, u->fns[fi].name_sym, fn, sizeof(fn));
        if (seed_streq(fn, target)) {
            return (int32_t)fi;
        }
    }
    return -1;
}

static uint32_t expr_struct_idx(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 256U) {
        return UINT32_C(0xFFFFFFFF);
    }
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_STRUCT_LIT) {
        if ((n->flags & 1U) != 0U && n->slot_idx < u->type_count &&
            !u->types[n->slot_idx].is_alias) {
            return n->slot_idx;
        }
        return find_type_idx_by_sym(u, n->a);
    }
    if (n->op == SEED_OP_BVAR) {
        if (n->a >= fn->param_count && n->a < 64U) {
            return g_c_local_struct[n->a];
        }
        return UINT32_C(0xFFFFFFFF);
    }
    if (n->op == SEED_OP_CALL) {
        int32_t ci = c_find_fn_idx(u, n->a);
        if (ci >= 0) {
            return seed_fn_ret_struct_idx(u, &u->fns[ci]);
        }
        return UINT32_C(0xFFFFFFFF);
    }
    if (n->op == SEED_OP_IF) {
        uint32_t t = expr_struct_idx(u, fn, n->b, depth + 1U);
        if (t != UINT32_C(0xFFFFFFFF)) return t;
        return expr_struct_idx(u, fn, n->c & 0xFFFFU, depth + 1U);
    }
    if (n->op == SEED_OP_MATCH) {
        uint32_t cur = n->b;
        uint32_t guard = 0U;
        while (cur > 0U && cur < u->skel_count && guard < 64U) {
            const seed_skel_node_t *arm = &u->skel[cur];
            if (arm->op != SEED_OP_MATCH_ARM) break;
            uint32_t t = expr_struct_idx(u, fn, arm->b, depth + 1U);
            if (t != UINT32_C(0xFFFFFFFF)) return t;
            cur = arm->c;
            guard++;
        }
        return UINT32_C(0xFFFFFFFF);
    }
    if (n->op == SEED_OP_BLOCK) return expr_struct_idx(u, fn, n->b, depth + 1U);
    if (n->op == SEED_OP_NOP) return expr_struct_idx(u, fn, n->a, depth + 1U);
    if (n->op == SEED_OP_PROVIDE_SCOPE) return expr_struct_idx(u, fn, n->c, depth + 1U);
    return UINT32_C(0xFFFFFFFF);
}

static bool field_is_r4(const seed_unit_t *u, const seed_fn_decl_t *fn,
                        uint32_t obj_node, uint32_t field_sym) {
    if (!u || !fn || obj_node == 0U || obj_node >= u->skel_count) return false;
    uint32_t st_idx = UINT32_C(0xFFFFFFFF);
    const seed_skel_node_t *on = &u->skel[obj_node];
    if (on->op == SEED_OP_BVAR && on->a < fn->param_count &&
        fn->params[on->a].type_idx < u->type_count &&
        !u->types[fn->params[on->a].type_idx].is_alias) {
        st_idx = fn->params[on->a].type_idx;
    } else {
        st_idx = expr_struct_idx(u, fn, obj_node, 0U);
    }
    if (st_idx >= u->type_count) return false;
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, field_sym, target, sizeof(target));
    const seed_type_decl_t *td = &u->types[st_idx];
    for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
        char dfn[SEED_MAX_IDENT];
        seed_sym_read(u, td->fields[fi].name_sym, dfn, sizeof(dfn));
        if (seed_streq(dfn, target)) {
            return td->fields[fi].type_kind == (uint8_t)SEED_TY_R4;
        }
    }
    return false;
}

static bool expr_is_r4(const seed_unit_t *u, const seed_fn_decl_t *fn,
                       uint32_t node, uint32_t depth) {
    if (!u || !fn || node == 0U || node >= u->skel_count || depth > 256U) {
        return false;
    }
    const seed_skel_node_t *n = &u->skel[node];
    switch ((seed_op_t)n->op) {
    case SEED_OP_R4_PACK:
    case SEED_OP_R4_ADD:
    case SEED_OP_R4_XOR:
    case SEED_OP_R4_ROTL:
    case SEED_OP_R4_ROTR:
    case SEED_OP_R4_SHUF:
    case SEED_OP_R4_LOAD:
        return true;
    case SEED_OP_BVAR:
        if (n->a < fn->param_count) return param_is_r4(u, fn, n->a);
        return n->a < 64U && g_c_local_is_r4[n->a] == 1U;
    case SEED_OP_CALL: {
        int32_t ci = c_find_fn_idx(u, n->a);
        return ci >= 0 && fn_ret_is_r4(u, &u->fns[ci]);
    }
    case SEED_OP_FIELD_GET:
        return field_is_r4(u, fn, n->a, n->b);
    case SEED_OP_INDEX_GET:
        return n->a > 0U && n->a < u->skel_count && u->skel[n->a].op == SEED_OP_BVAR &&
               u->skel[n->a].a < 64U && g_c_local_is_r4[u->skel[n->a].a] == 2U;
    case SEED_OP_SELECT:
        return expr_is_r4(u, fn, n->b, depth + 1U);
    case SEED_OP_IF:
        return expr_is_r4(u, fn, n->b, depth + 1U) ||
               expr_is_r4(u, fn, n->c & 0xFFFFU, depth + 1U);
    case SEED_OP_MATCH: {
        uint32_t cur = n->b;
        uint32_t guard = 0U;
        while (cur > 0U && cur < u->skel_count && guard < 64U) {
            const seed_skel_node_t *arm = &u->skel[cur];
            if (arm->op != SEED_OP_MATCH_ARM) break;
            if (expr_is_r4(u, fn, arm->b, depth + 1U)) return true;
            cur = arm->c;
            guard++;
        }
        return false;
    }
    case SEED_OP_BLOCK:
        return expr_is_r4(u, fn, n->b, depth + 1U);
    case SEED_OP_NOP:
        return expr_is_r4(u, fn, n->a, depth + 1U);
    case SEED_OP_PROVIDE_SCOPE:
        return expr_is_r4(u, fn, n->c, depth + 1U);
    default:
        return false;
    }
}

static bool unit_uses_r4(const seed_unit_t *u) {
    if (!u) return false;
    for (uint32_t i = 0U; i < u->slot_count; ++i) {
        if (u->slots[i].type_kind == (uint8_t)SEED_TY_R4) return true;
    }
    for (uint32_t i = 0U; i < u->skel_count; ++i) {
        uint8_t op = u->skel[i].op;
        if (op >= (uint8_t)SEED_OP_R4_PACK && op <= (uint8_t)SEED_OP_R4_STORE) return true;
    }
    for (uint32_t ti = 0U; ti < u->type_count; ++ti) {
        const seed_type_decl_t *td = &u->types[ti];
        for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
            if (td->fields[fi].type_kind == (uint8_t)SEED_TY_R4 ||
                td->fields[fi].elem_kind == (uint8_t)SEED_TY_R4) {
                return true;
            }
        }
    }
    return false;
}

static bool slot_is_secret_c(const seed_unit_t *u, uint32_t slot_idx) {
    if (!u || slot_idx >= u->slot_count) return false;
    const seed_slot_rec_t *s = &u->slots[slot_idx];
    return s->type_kind == (uint8_t)SEED_TY_SECRET || (s->effect_mask & SEED_EFF_SECRET) != 0U;
}

static bool fn_uses_secret_c(const seed_unit_t *u, const seed_fn_decl_t *fn) {
    if (!u || !fn) return false;
    if ((fn->effect_mask & SEED_EFF_SECRET) != 0U) return true;
    for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
        if (fn->params[pi].is_secret || slot_is_secret_c(u, fn->params[pi].slot_idx)) return true;
    }
    if (slot_is_secret_c(u, fn->ret_slot)) return true;
    if (fn->body_root == 0U || fn->body_root >= u->skel_count) return false;
    uint32_t stk[256];
    uint32_t sp = 0U;
    uint32_t steps = 0U;
    stk[sp++] = fn->body_root;
    while (sp > 0U && steps < 4096U) {
        uint32_t id = stk[--sp];
        steps++;
        if (id == 0U || id >= u->skel_count) continue;
        const seed_skel_node_t *n = &u->skel[id];
        if ((n->op == SEED_OP_BVAR && (n->flags & 1U) != 0U) ||
            (n->op == SEED_OP_LET && slot_is_secret_c(u, n->slot_idx))) {
            return true;
        }
        if (n->op == SEED_OP_CALL) {
            int32_t cfi = c_find_fn_idx(u, n->a);
            if (cfi >= 0 && ((u->fns[cfi].effect_mask & SEED_EFF_SECRET) != 0U ||
                slot_is_secret_c(u, u->fns[cfi].ret_slot))) {
                return true;
            }
            if (n->b > 0U && sp < 256U) stk[sp++] = n->b;
            continue;
        }
        if (n->op == SEED_OP_ARG) {
            if (n->a > 0U && sp < 256U) stk[sp++] = n->a;
            if (n->b > 0U && sp < 256U) stk[sp++] = n->b;
            continue;
        }
        if (n->op == SEED_OP_MATCH_ARM) {
            if (n->b > 0U && sp < 256U) stk[sp++] = n->b;
            if (n->c > 0U && sp < 256U) stk[sp++] = n->c;
            continue;
        }
        if (n->op == SEED_OP_SELECT || n->op == SEED_OP_SLICE_STORE_U32 ||
            n->op == SEED_OP_SLICE_STORE_U64 || n->op == SEED_OP_SLICE_SUB ||
            n->op == SEED_OP_INDEX_SET || n->op == SEED_OP_FIELD_SET ||
            n->op == SEED_OP_MUL_SHR || n->op == SEED_OP_R4_STORE) {
            if (n->a > 0U && sp < 256U) stk[sp++] = n->a;
            if (n->b > 0U && sp < 256U) stk[sp++] = n->b;
            if (n->c > 0U && sp < 256U) stk[sp++] = n->c;
        } else if (n->op == SEED_OP_IF) {
            uint32_t el = n->c & 0xFFFFU;
            if (n->a > 0U && sp < 256U) stk[sp++] = n->a;
            if (n->b > 0U && sp < 256U) stk[sp++] = n->b;
            if (el > 0U && sp < 256U) stk[sp++] = el;
        } else if (n->op == SEED_OP_PROVIDE_SCOPE) {
            if (n->b > 0U && sp < 256U) stk[sp++] = n->b;
            if (n->c > 0U && sp < 256U) stk[sp++] = n->c;
        } else if (n->op == SEED_OP_STEP) {
            if ((n->flags & 1U) != 0U && n->slot_idx > 0U && sp < 256U) stk[sp++] = n->slot_idx;
            if (n->b > 0U && sp < 256U) stk[sp++] = n->b;
        } else if (n->op != SEED_OP_CONST && n->op != SEED_OP_BOOL &&
                   n->op != SEED_OP_BVAR && n->op != SEED_OP_PARAM &&
                   n->op != SEED_OP_FN_REF) {
            if (n->a > 0U && sp < 256U) stk[sp++] = n->a;
            if (n->b > 0U && sp < 256U) stk[sp++] = n->b;
        }
    }
    return false;
}

static bool expr_is_param_struct_ptr(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                     uint32_t node) {
    if (!u || !fn || node == 0U || node >= u->skel_count) return false;
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op != SEED_OP_BVAR) return false;
    return n->a < fn->param_count && fn->params[n->a].type_idx < u->type_count &&
           !u->types[fn->params[n->a].type_idx].is_alias;
}

static bool stmt_has_side_effect(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 256U) {
        return false;
    }
    uint32_t cur = node;
    while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK) {
        if (stmt_has_side_effect(u, u->skel[cur].b, depth + 1U)) return true;
        cur = u->skel[cur].a;
    }
    if (cur == 0U || cur >= u->skel_count) {
        return false;
    }
    const seed_skel_node_t *n = &u->skel[cur];
    if (n->op == SEED_OP_ASSIGN || n->op == SEED_OP_FIELD_SET || n->op == SEED_OP_INDEX_SET ||
        n->op == SEED_OP_LET || n->op == SEED_OP_STEP || n->op == SEED_OP_ASSERT_EQ ||
        n->op == SEED_OP_PROVIDE_SCOPE || n->op == SEED_OP_SLICE_COPY ||
        n->op == SEED_OP_SLICE_STORE_U32 || n->op == SEED_OP_SLICE_STORE_U64 ||
        n->op == SEED_OP_R4_STORE) {
        return true;
    }
    if (n->op == SEED_OP_IF) {
        uint32_t el = n->c & 0xFFFFU;
        return stmt_has_side_effect(u, n->b, depth + 1U) ||
               stmt_has_side_effect(u, el, depth + 1U);
    }
    if (n->op == SEED_OP_MATCH) {
        uint32_t cur = n->b;
        uint32_t guard = 0U;
        while (cur > 0U && cur < u->skel_count && guard < 64U) {
            const seed_skel_node_t *arm = &u->skel[cur];
            if (arm->op != SEED_OP_MATCH_ARM) break;
            if (stmt_has_side_effect(u, arm->b, depth + 1U)) return true;
            cur = arm->c;
            guard++;
        }
    }
    return false;
}

static void emit_stmt_c(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t node,
                        seed_buf_t *out, uint32_t depth, bool is_tail);
static void emit_expr_c(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t node,
                        seed_buf_t *out, uint32_t depth);

static void emit_slice_u8_expr_c(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                 uint32_t node, seed_buf_t *out, uint32_t depth) {
    uint32_t acap = expr_arena_cap(u, fn, node);
    if (acap > 0U && node > 0U && node < u->skel_count && u->skel[node].op == SEED_OP_BVAR) {
        seed_buf_puts(out, "seed_slice_from_u8(");
        emit_bvar_name(u, fn, u->skel[node].a, out);
        seed_buf_puts(out, ", UINT64_C(");
        seed_buf_put_u64(out, (uint64_t)acap);
        seed_buf_puts(out, "), UINT64_C(");
        seed_buf_put_u64(out, (uint64_t)acap);
        seed_buf_puts(out, "))");
        return;
    }
    emit_expr_c(u, fn, node, out, depth);
}

static void emit_match_pat_cond_c(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t scrut,
                                  const seed_skel_node_t *arm, seed_buf_t *out, uint32_t depth) {
    if ((arm->flags & 2U) != 0U) {
        seed_buf_puts(out, "((uint64_t)(");
        emit_expr_c(u, fn, scrut, out, depth + 1U);
        seed_buf_puts(out, arm->a ? ") != UINT64_C(0))" : ") == UINT64_C(0))");
        return;
    }
    seed_buf_puts(out, "((uint64_t)(");
    emit_expr_c(u, fn, scrut, out, depth + 1U);
    seed_buf_puts(out, ") == ");
    if ((arm->flags & 4U) != 0U) {
        seed_buf_puts(out, "(UINT64_C(0) - UINT64_C(");
        seed_buf_put_u64(out, (uint64_t)arm->a);
        seed_buf_puts(out, "))");
    } else if ((arm->flags & 8U) != 0U) {
        emit_expr_c(u, fn, arm->a, out, depth + 1U);
    } else {
        seed_buf_puts(out, "UINT64_C(");
        seed_buf_put_u64(out, (uint64_t)arm->a);
        seed_buf_putc(out, ')');
    }
    seed_buf_putc(out, ')');
}

static void emit_match_expr_c(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t scrut,
                              uint32_t arm_node, seed_buf_t *out, uint32_t depth) {
    if (!u || arm_node == 0U || arm_node >= u->skel_count || depth > 256U) {
        seed_buf_puts(out, "UINT64_C(0)");
        return;
    }
    const seed_skel_node_t *arm = &u->skel[arm_node];
    if (arm->op != SEED_OP_MATCH_ARM) {
        seed_buf_puts(out, "UINT64_C(0)");
        return;
    }
    if ((arm->flags & 1U) != 0U || arm->c == 0U) {
        seed_buf_putc(out, '(');
        emit_expr_c(u, fn, arm->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    }
    seed_buf_putc(out, '(');
    emit_match_pat_cond_c(u, fn, scrut, arm, out, depth + 1U);
    seed_buf_puts(out, " ? (");
    emit_expr_c(u, fn, arm->b, out, depth + 1U);
    seed_buf_puts(out, ") : ");
    emit_match_expr_c(u, fn, scrut, arm->c, out, depth + 1U);
    seed_buf_putc(out, ')');
}

static void emit_struct_lit_c(const seed_unit_t *u, const seed_fn_decl_t *fn,
                              const seed_skel_node_t *n, seed_buf_t *out, uint32_t depth) {
    uint32_t st_idx = ((n->flags & 1U) != 0U && n->slot_idx < u->type_count &&
                       !u->types[n->slot_idx].is_alias)
                          ? n->slot_idx
                          : find_type_idx_by_sym(u, n->a);
    if (st_idx >= u->type_count) {
        seed_buf_puts(out, "UINT64_C(0)");
        return;
    }
    const seed_type_decl_t *td = &u->types[st_idx];
    char tn[SEED_MAX_IDENT];
    seed_sym_read(u, td->name_sym, tn, sizeof(tn));
    seed_buf_puts(out, "((seed_pod_");
    seed_buf_puts(out, tn);
    seed_buf_puts(out, "){");
    if (n->b == 0U || n->c == 0U) {
        seed_buf_puts(out, "0})");
        return;
    }
    uint32_t cur = n->b;
    uint32_t idx = 0U;
    while (cur > 0U && cur < u->skel_count && idx < n->c && idx < 64U) {
        const seed_skel_node_t *arg = &u->skel[cur];
        if (arg->op != SEED_OP_ARG) break;
        if (idx > 0U) seed_buf_puts(out, ", ");
        char fname[SEED_MAX_IDENT];
        seed_sym_read(u, arg->c, fname, sizeof(fname));
        seed_buf_putc(out, '.');
        seed_buf_puts(out, fname);
        seed_buf_puts(out, " = ");
        bool f_found = false;
        bool f_is_vec = false;
        uint8_t f_tk = 0U;
        uint16_t f_bw = 0U;
        for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
            char dfn[SEED_MAX_IDENT];
            seed_sym_read(u, td->fields[fi].name_sym, dfn, sizeof(dfn));
            if (seed_streq(dfn, fname)) {
                f_tk = td->fields[fi].type_kind;
                f_bw = td->fields[fi].bit_width;
                f_is_vec = (f_tk == (uint8_t)SEED_TY_VECTOR);
                f_found = true;
                break;
            }
        }
        if (f_is_vec) {
            seed_buf_putc(out, '{');
            if (f_tk != (uint8_t)SEED_TY_R4) {
                seed_buf_putc(out, '(');
                emit_c_type(out, f_tk, f_bw);
                seed_buf_puts(out, ")(");
                emit_expr_c(u, fn, arg->a, out, depth + 1U);
                seed_buf_putc(out, ')');
            } else {
                emit_expr_c(u, fn, arg->a, out, depth + 1U);
            }
            seed_buf_putc(out, '}');
        } else if (f_found && f_tk == (uint8_t)SEED_TY_R4) {
            seed_buf_putc(out, '(');
            emit_expr_c(u, fn, arg->a, out, depth + 1U);
            seed_buf_putc(out, ')');
        } else {
            seed_buf_putc(out, '(');
            if (f_found) emit_c_type(out, f_tk, f_bw);
            else seed_buf_puts(out, "uint64_t");
            seed_buf_puts(out, ")(");
            emit_expr_c(u, fn, arg->a, out, depth + 1U);
            seed_buf_putc(out, ')');
        }
        cur = arg->b;
        idx++;
    }
    seed_buf_puts(out, "})");
}

static void emit_expr_c(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t node,
                        seed_buf_t *out, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 256U) {
        seed_buf_puts(out, "UINT64_C(0)");
        return;
    }
    const seed_skel_node_t *n = &u->skel[node];
    switch ((seed_op_t)n->op) {
    case SEED_OP_NOP:
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        return;
    case SEED_OP_CONST: {
        uint64_t v = (uint64_t)n->a | ((uint64_t)n->b << 32U);
        seed_buf_puts(out, "UINT64_C(");
        seed_buf_put_u64(out, v);
        seed_buf_putc(out, ')');
        return;
    }
    case SEED_OP_BOOL:
        seed_buf_puts(out, n->a ? "UINT64_C(1)" : "UINT64_C(0)");
        return;
    case SEED_OP_BVAR: {
        if (n->a >= fn->param_count && n->a < 64U &&
            g_c_local_struct[n->a] != UINT32_C(0xFFFFFFFF)) {
            emit_bvar_name(u, fn, n->a, out);
            return;
        }
        if (expr_slice_elem(u, fn, node, 0U) != 0U || expr_is_r4(u, fn, node, 0U)) {
            emit_bvar_name(u, fn, n->a, out);
            return;
        }
        seed_buf_puts(out, "((uint64_t)");
        emit_bvar_name(u, fn, n->a, out);
        seed_buf_putc(out, ')');
        return;
    }
    case SEED_OP_ADD:
    case SEED_OP_ADD_WRAP:
        seed_buf_puts(out, "seed_wrap_add64(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_ADD_SAT:
        seed_buf_puts(out, "seed_sat_add_i64(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SUB:
    case SEED_OP_SUB_WRAP:
        seed_buf_puts(out, "seed_wrap_sub64(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SUB_SAT:
        seed_buf_puts(out, "seed_sat_sub_i64(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_MUL:
    case SEED_OP_MUL_WRAP:
        seed_buf_puts(out, "seed_wrap_mul64(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_BAND:
        seed_buf_putc(out, '(');
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " & ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_BOR:
        seed_buf_putc(out, '(');
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " | ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_BXOR:
        seed_buf_putc(out, '(');
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " ^ ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SHL:
        seed_buf_puts(out, "(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " << ((");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ") & UINT64_C(63)))");
        return;
    case SEED_OP_SHR:
        seed_buf_puts(out, "(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " >> ((");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ") & UINT64_C(63)))");
        return;
    case SEED_OP_ASHR:
        seed_buf_puts(out, "seed_ashr_i64(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SYM_SHR:
        seed_buf_puts(out, "seed_sym_shr_i64(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_MUL_SHR:
        seed_buf_puts(out, "seed_mul_shr_i64(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_CLZ:
        seed_buf_puts(out, "((uint64_t)seed_clz64(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, "))");
        return;
    case SEED_OP_CTZ:
        seed_buf_puts(out, "((uint64_t)seed_ctz64(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, "))");
        return;
    case SEED_OP_POPCNT:
        seed_buf_puts(out, "((uint64_t)seed_popcnt64(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, "))");
        return;
    case SEED_OP_ROTL:
        seed_buf_puts(out, "seed_rotl64(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_ROTR:
        seed_buf_puts(out, "seed_rotr64(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SELECT:
        if (expr_is_r4(u, fn, n->b, 0U)) {
            seed_buf_puts(out, "seed_r4_select(");
        } else {
            seed_buf_puts(out, fn_uses_secret_c(u, fn) ? "seed_secret_mux_u64(" : "seed_mux_u64(");
        }
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_NEG:
        seed_buf_puts(out, "(UINT64_C(0) - ");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_BNOT:
        seed_buf_puts(out, "(~(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, "))");
        return;
    case SEED_OP_LNOT:
        seed_buf_puts(out, "(uint64_t)((");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ") == UINT64_C(0))");
        return;
    case SEED_OP_CMP_EQ:
    case SEED_OP_CMP_NE:
    case SEED_OP_CMP_LT:
    case SEED_OP_CMP_LE:
    case SEED_OP_CMP_GT:
    case SEED_OP_CMP_GE: {
        if ((n->op == SEED_OP_CMP_EQ || n->op == SEED_OP_CMP_NE) &&
            expr_is_r4(u, fn, n->a, 0U)) {
            if (n->op == SEED_OP_CMP_NE) seed_buf_puts(out, "(uint64_t)(seed_r4_eq(");
            else seed_buf_puts(out, "seed_r4_eq(");
            emit_expr_c(u, fn, n->a, out, depth + 1U);
            seed_buf_puts(out, ", ");
            emit_expr_c(u, fn, n->b, out, depth + 1U);
            seed_buf_puts(out, n->op == SEED_OP_CMP_NE ? ") == UINT64_C(0))" : ")");
            return;
        }
        const char *op = "==";
        if (n->op == SEED_OP_CMP_NE) op = "!=";
        else if (n->op == SEED_OP_CMP_LT) op = "<";
        else if (n->op == SEED_OP_CMP_LE) op = "<=";
        else if (n->op == SEED_OP_CMP_GT) op = ">";
        else if (n->op == SEED_OP_CMP_GE) op = ">=";
        bool is_uns = (n->flags & SEED_CMP_UNSIGNED) != 0U;
        seed_buf_puts(out, is_uns ? "(uint64_t)((uint64_t)(" : "(uint64_t)((int64_t)(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ") ");
        seed_buf_puts(out, op);
        seed_buf_puts(out, is_uns ? " (uint64_t)(" : " (int64_t)(");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, "))");
        return;
    }
    case SEED_OP_LAND:
        if (fn_uses_secret_c(u, fn)) {
            seed_buf_puts(out, "seed_bool_and64(");
            emit_expr_c(u, fn, n->a, out, depth + 1U);
            seed_buf_puts(out, ", ");
            emit_expr_c(u, fn, n->b, out, depth + 1U);
            seed_buf_putc(out, ')');
        } else {
            seed_buf_puts(out, "(uint64_t)(((");
            emit_expr_c(u, fn, n->a, out, depth + 1U);
            seed_buf_puts(out, ") != UINT64_C(0)) && ((");
            emit_expr_c(u, fn, n->b, out, depth + 1U);
            seed_buf_puts(out, ") != UINT64_C(0)))");
        }
        return;
    case SEED_OP_LOR:
        if (fn_uses_secret_c(u, fn)) {
            seed_buf_puts(out, "seed_bool_or64(");
            emit_expr_c(u, fn, n->a, out, depth + 1U);
            seed_buf_puts(out, ", ");
            emit_expr_c(u, fn, n->b, out, depth + 1U);
            seed_buf_putc(out, ')');
        } else {
            seed_buf_puts(out, "(uint64_t)(((");
            emit_expr_c(u, fn, n->a, out, depth + 1U);
            seed_buf_puts(out, ") != UINT64_C(0)) || ((");
            emit_expr_c(u, fn, n->b, out, depth + 1U);
            seed_buf_puts(out, ") != UINT64_C(0)))");
        }
        return;
    case SEED_OP_MUX:
        seed_buf_puts(out, fn_uses_secret_c(u, fn) ? "seed_secret_mux_u64(" : "seed_mux_u64(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ", UINT64_C(0))");
        return;
    case SEED_OP_IF: {
        uint32_t el = n->c & 0xFFFFU;
        seed_buf_puts(out, "((");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ") != UINT64_C(0) ? (");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ") : (");
        emit_expr_c(u, fn, el, out, depth + 1U);
        seed_buf_puts(out, "))");
        return;
    }
    case SEED_OP_BLOCK:
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        return;
    case SEED_OP_MATCH:
        emit_match_expr_c(u, fn, n->a, n->b, out, depth + 1U);
        return;
    case SEED_OP_STRUCT_LIT:
        emit_struct_lit_c(u, fn, n, out, depth + 1U);
        return;
    case SEED_OP_ASSERT_EQ:
        if (expr_is_r4(u, fn, n->a, 0U)) {
            seed_buf_puts(out, "seed_r4_eq(");
            emit_expr_c(u, fn, n->a, out, depth + 1U);
            seed_buf_puts(out, ", ");
            emit_expr_c(u, fn, n->b, out, depth + 1U);
            seed_buf_putc(out, ')');
            return;
        }
        seed_buf_puts(out, "(uint64_t)((uint64_t)(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ") == (uint64_t)(");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, "))");
        return;
    case SEED_OP_PROVIDE_SCOPE:
        emit_expr_c(u, fn, n->c, out, depth + 1U);
        return;
    case SEED_OP_SLICE_LEN:
        seed_buf_putc(out, '(');
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ").len");
        return;
    case SEED_OP_SLICE_SUB: {
        uint8_t et = expr_slice_elem(u, fn, n->a, 0U);
        seed_buf_puts(out, "seed_subslice_");
        seed_buf_puts(out, slice_elem_suffix(et));
        seed_buf_putc(out, '(');
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    }
    case SEED_OP_SLICE_FROM: {
        uint32_t acap = expr_arena_cap(u, fn, n->a);
        if (acap > 0U) {
            seed_buf_puts(out, "seed_slice_from_u8(");
            emit_bvar_name(u, fn, u->skel[n->a].a, out);
            seed_buf_puts(out, ", UINT64_C(");
            seed_buf_put_u64(out, (uint64_t)acap);
            seed_buf_puts(out, "), ");
            emit_expr_c(u, fn, n->b, out, depth + 1U);
            seed_buf_putc(out, ')');
            return;
        }
        uint8_t et = expr_slice_elem(u, fn, n->a, 0U);
        seed_buf_puts(out, "seed_subslice_");
        seed_buf_puts(out, slice_elem_suffix(et));
        seed_buf_putc(out, '(');
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", UINT64_C(0), ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    }
    case SEED_OP_SLICE_COPY: {
        uint32_t a_nodes[4] = {0U, 0U, 0U, 0U};
        uint32_t cur = n->b;
        for (uint32_t ai = 0U; ai < 4U && cur > 0U && cur < u->skel_count; ++ai) {
            if (u->skel[cur].op == SEED_OP_ARG) {
                a_nodes[ai] = u->skel[cur].a;
                cur = u->skel[cur].b;
            } else {
                a_nodes[ai] = cur;
                cur = 0U;
            }
        }
        seed_buf_puts(out, "seed_slice_copy_u8(");
        emit_slice_u8_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, a_nodes[0], out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_slice_u8_expr_c(u, fn, a_nodes[1], out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, a_nodes[2], out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, a_nodes[3], out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    }
    case SEED_OP_SLICE_LOAD_U32:
        seed_buf_puts(out, (n->flags & SEED_NODE_BOUNDS_PROVED) != 0U
                               ? "seed_slice_load_u32_le_unchecked("
                               : "seed_slice_load_u32_le(");
        emit_slice_u8_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SLICE_LOAD_U64:
        seed_buf_puts(out, (n->flags & SEED_NODE_BOUNDS_PROVED) != 0U
                               ? "seed_slice_load_u64_le_unchecked("
                               : "seed_slice_load_u64_le(");
        emit_slice_u8_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SLICE_STORE_U32:
        seed_buf_puts(out, (n->flags & SEED_NODE_BOUNDS_PROVED) != 0U
                               ? "seed_slice_store_u32_le_unchecked("
                               : "seed_slice_store_u32_le(");
        emit_slice_u8_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SLICE_STORE_U64:
        seed_buf_puts(out, (n->flags & SEED_NODE_BOUNDS_PROVED) != 0U
                               ? "seed_slice_store_u64_le_unchecked("
                               : "seed_slice_store_u64_le(");
        emit_slice_u8_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_R4_PACK: {
        seed_buf_puts(out, "seed_r4_pack(");
        uint32_t cur = n->a;
        for (uint32_t ai = 0U; ai < 4U; ++ai) {
            if (ai > 0U) seed_buf_puts(out, ", ");
            uint32_t elem = 0U;
            if (cur > 0U && cur < u->skel_count) {
                elem = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
                cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
            }
            emit_expr_c(u, fn, elem, out, depth + 1U);
        }
        seed_buf_putc(out, ')');
        return;
    }
    case SEED_OP_R4_LANE:
        seed_buf_puts(out, "seed_r4_lane(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_R4_ADD:
        seed_buf_puts(out, "seed_r4_add(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_R4_XOR:
        seed_buf_puts(out, "seed_r4_xor(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_R4_ROTL:
        seed_buf_puts(out, "seed_r4_rotl(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_R4_ROTR:
        seed_buf_puts(out, "seed_r4_rotr(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_R4_SHUF:
        if (n->b > 0U && n->b < u->skel_count && u->skel[n->b].op == SEED_OP_CONST) {
            uint32_t r = u->skel[n->b].a & UINT32_C(3);
            if (r == 0U) {
                emit_expr_c(u, fn, n->a, out, depth + 1U);
                return;
            }
            if (n->a > 0U && n->a < u->skel_count && u->skel[n->a].op == SEED_OP_BVAR) {
                seed_buf_puts(out, "((seed_r4_t){{");
                for (uint32_t li = 0U; li < 4U; ++li) {
                    if (li > 0U) seed_buf_puts(out, ", ");
                    emit_bvar_name(u, fn, u->skel[n->a].a, out);
                    seed_buf_puts(out, ".v[");
                    seed_buf_put_u64(out, (uint64_t)((li + r) & UINT32_C(3)));
                    seed_buf_putc(out, ']');
                }
                seed_buf_puts(out, "}})");
                return;
            }
            seed_buf_puts(out, r == 1U ? "seed_r4_shuf1("
                                       : (r == 2U ? "seed_r4_shuf2(" : "seed_r4_shuf3("));
            emit_expr_c(u, fn, n->a, out, depth + 1U);
            seed_buf_putc(out, ')');
            return;
        }
        seed_buf_puts(out, "seed_r4_shuf(");
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_R4_LOAD:
        seed_buf_puts(out, (n->flags & SEED_NODE_BOUNDS_PROVED) != 0U
                               ? "seed_r4_load_unchecked("
                               : "seed_r4_load(");
        emit_slice_u8_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_R4_STORE:
        seed_buf_puts(out, (n->flags & SEED_NODE_BOUNDS_PROVED) != 0U
                               ? "seed_r4_store_unchecked("
                               : "seed_r4_store(");
        emit_slice_u8_expr_c(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_c(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_FIELD_GET: {
        char fname[SEED_MAX_IDENT];
        seed_sym_read(u, n->b, fname, sizeof(fname));
        bool is_r4f = field_is_r4(u, fn, n->a, n->b);
        seed_buf_puts(out, is_r4f ? "((" : "((uint64_t)(");
        if (expr_is_param_struct_ptr(u, fn, n->a)) {
            emit_bvar_name(u, fn, u->skel[n->a].a, out);
            seed_buf_puts(out, "->");
        } else {
            emit_expr_c(u, fn, n->a, out, depth + 1U);
            seed_buf_putc(out, '.');
        }
        seed_buf_puts(out, fname);
        seed_buf_puts(out, "))");
        return;
    }
    case SEED_OP_INDEX_GET: {
        uint8_t se = expr_slice_elem(u, fn, n->a, 0U);
        if (se != 0U) {
            if ((n->flags & SEED_NODE_BOUNDS_PROVED) != 0U) {
                seed_buf_puts(out, "((uint64_t)((");
                emit_expr_c(u, fn, n->a, out, depth + 1U);
                seed_buf_puts(out, ").ptr[(size_t)(");
                emit_expr_c(u, fn, n->b, out, depth + 1U);
                seed_buf_puts(out, ")]))");
                return;
            }
            seed_buf_puts(out, "seed_slice_get_");
            seed_buf_puts(out, slice_elem_suffix(se));
            seed_buf_putc(out, '(');
            emit_expr_c(u, fn, n->a, out, depth + 1U);
            seed_buf_puts(out, ", ");
            emit_expr_c(u, fn, n->b, out, depth + 1U);
            seed_buf_putc(out, ')');
            return;
        }
        uint32_t acap = expr_arena_cap(u, fn, n->a);
        if (acap > 0U) {
            if ((n->flags & SEED_NODE_BOUNDS_PROVED) != 0U) {
                seed_buf_puts(out, "((uint64_t)(");
                emit_bvar_name(u, fn, u->skel[n->a].a, out);
                seed_buf_puts(out, "[(size_t)(");
                emit_expr_c(u, fn, n->b, out, depth + 1U);
                seed_buf_puts(out, ")]))");
                return;
            }
            seed_buf_puts(out, "((uint64_t)(");
            emit_expr_c(u, fn, n->b, out, depth + 1U);
            seed_buf_puts(out, " < UINT64_C(");
            seed_buf_put_u64(out, (uint64_t)acap);
            seed_buf_puts(out, ") ? ");
            emit_bvar_name(u, fn, u->skel[n->a].a, out);
            seed_buf_putc(out, '[');
            emit_expr_c(u, fn, n->b, out, depth + 1U);
            seed_buf_puts(out, "] : 0U))");
            return;
        }
        bool is_r4_arr = (n->a > 0U && n->a < u->skel_count &&
                          u->skel[n->a].op == SEED_OP_BVAR && u->skel[n->a].a < 64U &&
                          g_c_local_is_r4[u->skel[n->a].a] == 2U);
        seed_buf_puts(out, is_r4_arr ? "(" : "((uint64_t)(");
        if (n->a > 0U && n->a < u->skel_count && u->skel[n->a].op == SEED_OP_BVAR) {
            emit_bvar_name(u, fn, u->skel[n->a].a, out);
        } else {
            emit_expr_c(u, fn, n->a, out, depth + 1U);
        }
        seed_buf_putc(out, '[');
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, is_r4_arr ? "])" : "]))");
        return;
    }
    case SEED_OP_CALL: {
        char callee[SEED_MAX_IDENT];
        seed_sym_read(u, n->a, callee, sizeof(callee));
        int32_t cfi = c_find_fn_idx(u, n->a);
        seed_buf_puts(out, "seed_fn_");
        seed_buf_puts(out, callee);
        seed_buf_putc(out, '(');
        uint32_t cur = n->b;
        uint32_t idx = 0U;
        while (cur > 0U && cur < u->skel_count && idx < 16U) {
            if (idx > 0U) {
                seed_buf_puts(out, ", ");
            }
            uint32_t arg_node = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
            bool need_ptr = (cfi >= 0 && idx < u->fns[cfi].param_count &&
                             u->fns[cfi].params[idx].type_idx < u->type_count &&
                             !u->types[u->fns[cfi].params[idx].type_idx].is_alias);
            if (need_ptr) {
                if (expr_is_param_struct_ptr(u, fn, arg_node)) {
                    emit_bvar_name(u, fn, u->skel[arg_node].a, out);
                } else if (arg_node > 0U && arg_node < u->skel_count &&
                           u->skel[arg_node].op == SEED_OP_BVAR) {
                    seed_buf_puts(out, "&(");
                    emit_expr_c(u, fn, arg_node, out, depth + 1U);
                    seed_buf_putc(out, ')');
                } else {
                    uint32_t sti = u->fns[cfi].params[idx].type_idx;
                    char stn[SEED_MAX_IDENT];
                    seed_sym_read(u, u->types[sti].name_sym, stn, sizeof(stn));
                    seed_buf_puts(out, "&((seed_pod_");
                    seed_buf_puts(out, stn);
                    seed_buf_puts(out, "[1]){ ");
                    emit_expr_c(u, fn, arg_node, out, depth + 1U);
                    seed_buf_puts(out, " })[0]");
                }
            } else {
                emit_expr_c(u, fn, arg_node, out, depth + 1U);
            }
            cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
            idx++;
        }
        seed_buf_putc(out, ')');
        return;
    }
    case SEED_OP_SUPERPOS_UNIFORM:
        emit_expr_c(u, fn, n->b, out, depth + 1U);
        return;
    case SEED_OP_LIFT3_FWD:
    case SEED_OP_LIFT3_INV:
        emit_expr_c(u, fn, n->a, out, depth + 1U);
        return;
    case SEED_OP_FWHT_STEP: {
        uint32_t hs = seed_fwht_half_shift(u, n->b);
        if (hs > 0U) {
            seed_buf_puts(out, "((uint64_t)(");
            emit_expr_c(u, fn, n->a, out, depth + 1U);
            seed_buf_puts(out, ") << UINT64_C(");
            seed_buf_put_u64(out, (uint64_t)hs);
            seed_buf_puts(out, "))");
        } else {
            emit_expr_c(u, fn, n->a, out, depth + 1U);
        }
        return;
    }
    default:
        seed_buf_puts(out, "UINT64_C(0)");
        return;
    }
}

static void emit_ret_zero_c(const seed_unit_t *u, const seed_fn_decl_t *fn, seed_buf_t *out) {
    emit_c_zeroize_range(u, fn, 0U, true, out);
    uint32_t ret_st = seed_fn_ret_struct_idx(u, fn);
    if (ret_st < u->type_count) {
        char tn[SEED_MAX_IDENT];
        seed_sym_read(u, u->types[ret_st].name_sym, tn, sizeof(tn));
        seed_buf_puts(out, "    return (seed_pod_");
        seed_buf_puts(out, tn);
        seed_buf_puts(out, "){0};\n");
    } else if (fn_ret_is_r4(u, fn)) {
        seed_buf_puts(out, "    return (seed_r4_t){{UINT32_C(0), UINT32_C(0), UINT32_C(0), UINT32_C(0)}};\n");
    } else {
        seed_buf_puts(out, "    return UINT64_C(0);\n");
    }
}

static void emit_ret_expr_c(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t node,
                            seed_buf_t *out, uint32_t depth) {
    if (g_c_fn_is_secret && !g_c_in_test) {
        uint32_t ret_st = seed_fn_ret_struct_idx(u, fn);
        if (ret_st < u->type_count) {
            char tn[SEED_MAX_IDENT];
            seed_sym_read(u, u->types[ret_st].name_sym, tn, sizeof(tn));
            seed_buf_puts(out, "    { seed_pod_");
            seed_buf_puts(out, tn);
            seed_buf_puts(out, " seed_ret = ");
        } else if (fn_ret_is_r4(u, fn)) {
            seed_buf_puts(out, "    { seed_r4_t seed_ret = ");
        } else {
            seed_buf_puts(out, "    { uint64_t seed_ret = ");
        }
        emit_expr_c(u, fn, node, out, depth);
        seed_buf_puts(out, ";\n");
        emit_c_zeroize_range(u, fn, 0U, true, out);
        seed_buf_puts(out, "    return seed_ret; }\n");
        return;
    }
    seed_buf_puts(out, "    return ");
    emit_expr_c(u, fn, node, out, depth);
    seed_buf_puts(out, ";\n");
}

static void emit_assign_target_stmt_c(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t node,
                                      uint32_t target_node, seed_buf_t *out, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 256U) {
        seed_buf_puts(out, "    seed_let_");
        seed_buf_put_u64(out, (uint64_t)target_node);
        seed_buf_puts(out, " = UINT64_C(0);\n");
        return;
    }
    uint32_t nd = (depth & UINT32_C(0x1FF)) + 1U;
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_BLOCK) {
        uint32_t stmts[256];
        uint32_t sc = 0U;
        uint32_t cur = node;
        while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK && sc < 255U) {
            stmts[sc++] = u->skel[cur].b;
            cur = u->skel[cur].a;
        }
        stmts[sc++] = cur;
        seed_buf_puts(out, "    {\n");
        for (uint32_t si = sc; si > 1U; --si) {
            emit_stmt_c(u, fn, stmts[si - 1U], out, nd, false);
        }
        emit_assign_target_stmt_c(u, fn, stmts[0], target_node, out, nd);
        seed_buf_puts(out, "    }\n");
        return;
    }
    if (n->op == SEED_OP_IF) {
        uint32_t el = n->c & 0xFFFFU;
        seed_buf_puts(out, "    if ((");
        emit_expr_c(u, fn, n->a, out, nd);
        seed_buf_puts(out, ") != UINT64_C(0)) {\n");
        emit_assign_target_stmt_c(u, fn, n->b, target_node, out, nd);
        if (el != 0U) {
            seed_buf_puts(out, "    } else {\n");
            emit_assign_target_stmt_c(u, fn, el, target_node, out, nd);
        }
        seed_buf_puts(out, "    }\n");
        return;
    }
    if (n->op == SEED_OP_MATCH) {
        uint32_t cur = n->b;
        uint32_t guard = 0U;
        while (cur > 0U && cur < u->skel_count && guard < 64U) {
            const seed_skel_node_t *arm = &u->skel[cur];
            if (arm->op != SEED_OP_MATCH_ARM) break;
            if ((arm->flags & 1U) != 0U || arm->c == 0U) {
                seed_buf_puts(out, guard == 0U ? "    {\n" : "    } else {\n");
                emit_assign_target_stmt_c(u, fn, arm->b, target_node, out, nd);
                seed_buf_puts(out, "    }\n");
                break;
            }
            seed_buf_puts(out, guard == 0U ? "    if (" : "    } else if (");
            emit_match_pat_cond_c(u, fn, n->a, arm, out, nd);
            seed_buf_puts(out, ") {\n");
            emit_assign_target_stmt_c(u, fn, arm->b, target_node, out, nd);
            cur = arm->c;
            guard++;
        }
        return;
    }
    if (n->op == SEED_OP_PROVIDE_SCOPE) {
        char cname[SEED_MAX_IDENT];
        seed_sym_read(u, n->a, cname, sizeof(cname));
        seed_buf_puts(out, "    {\n    uint64_t seed_cap_");
        seed_buf_puts(out, cname[0] ? cname : "cap");
        seed_buf_puts(out, " = ");
        emit_expr_c(u, fn, n->b, out, nd);
        seed_buf_puts(out, ";\n    (void)seed_cap_");
        seed_buf_puts(out, cname[0] ? cname : "cap");
        seed_buf_puts(out, ";\n");
        emit_assign_target_stmt_c(u, fn, n->c, target_node, out, nd);
        seed_buf_puts(out, "    }\n");
        return;
    }
    seed_buf_puts(out, "    seed_let_");
    seed_buf_put_u64(out, (uint64_t)target_node);
    seed_buf_puts(out, " = ");
    emit_expr_c(u, fn, node, out, nd);
    seed_buf_puts(out, ";\n");
}

static void emit_stmt_c(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t node,
                        seed_buf_t *out, uint32_t depth, bool is_tail) {
    if (!u || node == 0U || node >= u->skel_count || depth > 256U) {
        if (is_tail) {
            emit_ret_zero_c(u, fn, out);
        }
        return;
    }
    uint32_t nd = (depth & UINT32_C(0x1FF)) + 1U;
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_BLOCK) {
        uint32_t stmts[256];
        uint32_t sc = 0U;
        uint32_t cur = node;
        while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK && sc < 255U) {
            stmts[sc++] = u->skel[cur].b;
            cur = u->skel[cur].a;
        }
        stmts[sc++] = cur;
        for (uint32_t si = sc; si > 0U; --si) {
            emit_stmt_c(u, fn, stmts[si - 1U], out, nd, is_tail && (si == 1U));
        }
        return;
    }
    if (n->op == SEED_OP_LET) {
        if (n->slot_idx > 0U && n->slot_idx < u->slot_count &&
            u->slots[n->slot_idx].type_kind == (uint8_t)SEED_TY_ARENA) {
            uint32_t acap = u->slots[n->slot_idx].aux > 0U ? u->slots[n->slot_idx].aux : 64U;
            if (n->a < 64U) {
                g_c_local_arena_cap[n->a] = acap;
                g_c_local_slice_elem[n->a] = 0U;
                g_c_local_struct[n->a] = UINT32_C(0xFFFFFFFF);
                g_c_local_is_r4[n->a] = 0U;
            }
            seed_buf_puts(out, "    uint8_t v");
            seed_buf_put_u64(out, (uint64_t)n->a);
            seed_buf_putc(out, '[');
            seed_buf_put_u64(out, (uint64_t)acap);
            seed_buf_puts(out, "] = {0};\n");
            if (is_tail) emit_ret_zero_c(u, fn, out);
            return;
        }
        uint8_t let_se = 0U;
        if (n->slot_idx > 0U && n->slot_idx < u->slot_count &&
            u->slots[n->slot_idx].type_kind == (uint8_t)SEED_TY_SLICE) {
            let_se = u->slots[n->slot_idx].pad0 > 0U ? u->slots[n->slot_idx].pad0 : (uint8_t)SEED_TY_U8;
        } else {
            let_se = expr_slice_elem(u, fn, n->b, 0U);
        }
        if (let_se != 0U) {
            if (n->a < 64U) {
                g_c_local_slice_elem[n->a] = let_se;
                g_c_local_arena_cap[n->a] = 0U;
                g_c_local_struct[n->a] = UINT32_C(0xFFFFFFFF);
                g_c_local_is_r4[n->a] = 0U;
            }
            seed_buf_puts(out, "    seed_slice_");
            seed_buf_puts(out, slice_elem_suffix(let_se));
            seed_buf_puts(out, "_t v");
            seed_buf_put_u64(out, (uint64_t)n->a);
            seed_buf_puts(out, " = ");
            emit_expr_c(u, fn, n->b, out, nd);
            seed_buf_puts(out, ";\n");
            if (is_tail) emit_ret_zero_c(u, fn, out);
            return;
        }
        bool is_vec = (n->slot_idx < u->slot_count &&
                       u->slots[n->slot_idx].type_kind == (uint8_t)SEED_TY_VECTOR) ||
                      (n->b > 0U && n->b < u->skel_count &&
                       u->skel[n->b].op == SEED_OP_ARRAY_LIT);
        if (is_vec && n->b > 0U && n->b < u->skel_count &&
            u->skel[n->b].op == SEED_OP_ARRAY_LIT) {
            const seed_skel_node_t *arr = &u->skel[n->b];
            uint32_t alen = arr->b > 0U ? arr->b : 1U;
            bool is_mut = (n->flags & 1U) != 0U;
            uint32_t first_elem = (arr->c == 1U) ? arr->a
                                                 : ((arr->a > 0U && arr->a < u->skel_count &&
                                                     u->skel[arr->a].op == SEED_OP_ARG)
                                                        ? u->skel[arr->a].a
                                                        : arr->a);
            bool arr_is_r4 = expr_is_r4(u, fn, first_elem, 0U);
            if (n->a < 64U) {
                g_c_local_struct[n->a] = UINT32_C(0xFFFFFFFF);
                g_c_local_slice_elem[n->a] = 0U;
                g_c_local_arena_cap[n->a] = 0U;
                g_c_local_is_r4[n->a] = arr_is_r4 ? 2U : 0U;
            }
            if (arr_is_r4) {
                seed_buf_puts(out, is_mut ? "    seed_r4_t v" : "    const seed_r4_t v");
            } else {
                seed_buf_puts(out, is_mut ? "    uint64_t v" : "    static const uint64_t v");
            }
            seed_buf_put_u64(out, (uint64_t)n->a);
            seed_buf_putc(out, '[');
            seed_buf_put_u64(out, (uint64_t)alen);
            seed_buf_puts(out, "] = {");
            if (arr->c == 1U) {
                for (uint32_t i = 0U; i < alen; ++i) {
                    if (i > 0U) seed_buf_puts(out, ", ");
                    emit_expr_c(u, fn, arr->a, out, nd);
                }
            } else {
                uint32_t cur = arr->a;
                uint32_t idx = 0U;
                while (cur > 0U && cur < u->skel_count && idx < alen) {
                    if (idx > 0U) seed_buf_puts(out, ", ");
                    emit_expr_c(u, fn, u->skel[cur].a, out, nd);
                    cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
                    idx++;
                }
            }
            seed_buf_puts(out, "};\n");
            if (is_tail) {
                emit_ret_zero_c(u, fn, out);
            }
            return;
        }
        bool is_r4_let = (n->slot_idx > 0U && n->slot_idx < u->slot_count &&
                          u->slots[n->slot_idx].type_kind == (uint8_t)SEED_TY_R4) ||
                         expr_is_r4(u, fn, n->b, 0U);
        if (is_r4_let) {
            if (n->a < 64U) {
                g_c_local_struct[n->a] = UINT32_C(0xFFFFFFFF);
                g_c_local_slice_elem[n->a] = 0U;
                g_c_local_arena_cap[n->a] = 0U;
                g_c_local_is_r4[n->a] = 1U;
            }
            if (stmt_has_side_effect(u, n->b, 0U) ||
                (g_c_ring0_strict && n->b > 0U && n->b < u->skel_count &&
                 u->skel[n->b].op == SEED_OP_MATCH)) {
                seed_buf_puts(out, "    seed_r4_t seed_let_");
                seed_buf_put_u64(out, (uint64_t)node);
                seed_buf_puts(out, " = {{UINT32_C(0), UINT32_C(0), UINT32_C(0), UINT32_C(0)}};\n");
                emit_assign_target_stmt_c(u, fn, n->b, node, out, nd);
                seed_buf_puts(out, "    seed_r4_t v");
                seed_buf_put_u64(out, (uint64_t)n->a);
                seed_buf_puts(out, " = seed_let_");
                seed_buf_put_u64(out, (uint64_t)node);
                seed_buf_puts(out, ";\n    (void)v");
                seed_buf_put_u64(out, (uint64_t)n->a);
                seed_buf_puts(out, ";\n");
                if (g_c_fn_is_secret && !g_c_in_test) {
                    seed_buf_puts(out, "    seed_zeroize_r4(&seed_let_");
                    seed_buf_put_u64(out, (uint64_t)node);
                    seed_buf_puts(out, ");\n");
                }
            } else {
                seed_buf_puts(out, "    seed_r4_t v");
                seed_buf_put_u64(out, (uint64_t)n->a);
                seed_buf_puts(out, " = ");
                emit_expr_c(u, fn, n->b, out, nd);
                seed_buf_puts(out, ";\n    (void)v");
                seed_buf_put_u64(out, (uint64_t)n->a);
                seed_buf_puts(out, ";\n");
            }
            c_secret_track_local(n->a);
            if (is_tail) {
                if (g_c_fn_is_secret && !g_c_in_test) {
                    seed_buf_puts(out, "    { seed_r4_t seed_ret = v");
                    seed_buf_put_u64(out, (uint64_t)n->a);
                    seed_buf_puts(out, ";\n");
                    emit_c_zeroize_range(u, fn, 0U, true, out);
                    seed_buf_puts(out, "    return seed_ret; }\n");
                } else {
                    seed_buf_puts(out, "    return v");
                    seed_buf_put_u64(out, (uint64_t)n->a);
                    seed_buf_puts(out, ";\n");
                }
            }
            return;
        }
        uint32_t st_idx = UINT32_C(0xFFFFFFFF);
        if (n->slot_idx > 0U && n->slot_idx < u->slot_count &&
            (u->slots[n->slot_idx].type_kind == (uint8_t)SEED_TY_STRUCT ||
             u->slots[n->slot_idx].type_kind == (uint8_t)SEED_TY_CELL64) &&
            u->slots[n->slot_idx].aux < u->type_count &&
            !u->types[u->slots[n->slot_idx].aux].is_alias) {
            st_idx = u->slots[n->slot_idx].aux;
        } else {
            st_idx = expr_struct_idx(u, fn, n->b, 0U);
        }
        if (st_idx < u->type_count) {
            if (n->a < 64U) {
                g_c_local_struct[n->a] = st_idx;
                g_c_local_slice_elem[n->a] = 0U;
                g_c_local_arena_cap[n->a] = 0U;
                g_c_local_is_r4[n->a] = 0U;
            }
            char tn[SEED_MAX_IDENT];
            seed_sym_read(u, u->types[st_idx].name_sym, tn, sizeof(tn));
            if (stmt_has_side_effect(u, n->b, 0U)) {
                seed_buf_puts(out, "    seed_pod_");
                seed_buf_puts(out, tn);
                seed_buf_puts(out, " seed_let_");
                seed_buf_put_u64(out, (uint64_t)node);
                seed_buf_puts(out, " = {0};\n");
                emit_assign_target_stmt_c(u, fn, n->b, node, out, nd);
                seed_buf_puts(out, "    seed_pod_");
                seed_buf_puts(out, tn);
                seed_buf_puts(out, " v");
                seed_buf_put_u64(out, (uint64_t)n->a);
                seed_buf_puts(out, " = seed_let_");
                seed_buf_put_u64(out, (uint64_t)node);
                seed_buf_puts(out, ";\n    (void)v");
                seed_buf_put_u64(out, (uint64_t)n->a);
                seed_buf_puts(out, ";\n");
            } else {
                seed_buf_puts(out, "    seed_pod_");
                seed_buf_puts(out, tn);
                seed_buf_puts(out, " v");
                seed_buf_put_u64(out, (uint64_t)n->a);
                seed_buf_puts(out, " = ");
                emit_expr_c(u, fn, n->b, out, nd);
                seed_buf_puts(out, ";\n    (void)v");
                seed_buf_put_u64(out, (uint64_t)n->a);
                seed_buf_puts(out, ";\n");
            }
            if (is_tail) {
                if (g_c_fn_is_secret && !g_c_in_test) {
                    seed_buf_puts(out, "    { seed_pod_");
                    seed_buf_puts(out, tn);
                    seed_buf_puts(out, " seed_ret = v");
                    seed_buf_put_u64(out, (uint64_t)n->a);
                    seed_buf_puts(out, ";\n");
                    emit_c_zeroize_range(u, fn, 0U, true, out);
                    seed_buf_puts(out, "    return seed_ret; }\n");
                } else {
                    seed_buf_puts(out, "    return v");
                    seed_buf_put_u64(out, (uint64_t)n->a);
                    seed_buf_puts(out, ";\n");
                }
            }
            return;
        }
        if (n->a < 64U) {
            g_c_local_struct[n->a] = UINT32_C(0xFFFFFFFF);
            g_c_local_slice_elem[n->a] = 0U;
            g_c_local_arena_cap[n->a] = 0U;
            g_c_local_is_r4[n->a] = 0U;
        }
        if (stmt_has_side_effect(u, n->b, 0U) ||
            (g_c_ring0_strict && n->b > 0U && n->b < u->skel_count &&
             u->skel[n->b].op == SEED_OP_MATCH)) {
            seed_buf_puts(out, "    uint64_t seed_let_");
            seed_buf_put_u64(out, (uint64_t)node);
            seed_buf_puts(out, " = UINT64_C(0);\n");
            emit_assign_target_stmt_c(u, fn, n->b, node, out, nd);
            seed_buf_puts(out, "    uint64_t v");
            seed_buf_put_u64(out, (uint64_t)n->a);
            seed_buf_puts(out, " = seed_let_");
            seed_buf_put_u64(out, (uint64_t)node);
            seed_buf_puts(out, ";\n    (void)v");
            seed_buf_put_u64(out, (uint64_t)n->a);
            seed_buf_puts(out, ";\n");
            if (g_c_fn_is_secret && !g_c_in_test) {
                seed_buf_puts(out, "    seed_zeroize_u64(&seed_let_");
                seed_buf_put_u64(out, (uint64_t)node);
                seed_buf_puts(out, ");\n");
            }
        } else {
            seed_buf_puts(out, "    uint64_t v");
            seed_buf_put_u64(out, (uint64_t)n->a);
            seed_buf_puts(out, " = ");
            emit_expr_c(u, fn, n->b, out, nd);
            seed_buf_puts(out, ";\n    (void)v");
            seed_buf_put_u64(out, (uint64_t)n->a);
            seed_buf_puts(out, ";\n");
        }
        c_secret_track_local(n->a);
        if (is_tail) {
            if (g_c_fn_is_secret && !g_c_in_test) {
                seed_buf_puts(out, "    { uint64_t seed_ret = v");
                seed_buf_put_u64(out, (uint64_t)n->a);
                seed_buf_puts(out, ";\n");
                emit_c_zeroize_range(u, fn, 0U, true, out);
                seed_buf_puts(out, "    return seed_ret; }\n");
            } else {
                seed_buf_puts(out, "    return v");
                seed_buf_put_u64(out, (uint64_t)n->a);
                seed_buf_puts(out, ";\n");
            }
        }
        return;
    }
    if (n->op == SEED_OP_ASSIGN) {
        seed_buf_puts(out, "    ");
        if (n->a > 0U && n->a < u->skel_count && u->skel[n->a].op == SEED_OP_BVAR) {
            emit_bvar_name(u, fn, u->skel[n->a].a, out);
        } else {
            seed_buf_puts(out, "seed_sink");
        }
        seed_buf_puts(out, " = ");
        emit_expr_c(u, fn, n->b, out, nd);
        seed_buf_puts(out, ";\n");
        if (is_tail) {
            emit_ret_zero_c(u, fn, out);
        }
        return;
    }
    if (n->op == SEED_OP_FIELD_SET) {
        char fname[SEED_MAX_IDENT];
        seed_sym_read(u, n->b, fname, sizeof(fname));
        seed_buf_puts(out, "    ");
        if (expr_is_param_struct_ptr(u, fn, n->a)) {
            emit_bvar_name(u, fn, u->skel[n->a].a, out);
            seed_buf_puts(out, "->");
        } else if (n->a > 0U && n->a < u->skel_count && u->skel[n->a].op == SEED_OP_BVAR) {
            emit_bvar_name(u, fn, u->skel[n->a].a, out);
            seed_buf_putc(out, '.');
        }
        seed_buf_puts(out, fname);
        seed_buf_puts(out, " = ");
        emit_expr_c(u, fn, n->c, out, nd);
        seed_buf_puts(out, ";\n");
        if (is_tail) {
            emit_ret_zero_c(u, fn, out);
        }
        return;
    }
    if (n->op == SEED_OP_INDEX_SET) {
        uint8_t se = expr_slice_elem(u, fn, n->a, 0U);
        if (se != 0U) {
            if ((n->flags & SEED_NODE_BOUNDS_PROVED) != 0U) {
                seed_buf_puts(out, "    (");
                emit_expr_c(u, fn, n->a, out, nd);
                seed_buf_puts(out, ").ptr[(size_t)(");
                emit_expr_c(u, fn, n->b, out, nd);
                seed_buf_puts(out, ")] = (");
                seed_buf_puts(out, slice_elem_c_type(se));
                seed_buf_puts(out, ")(");
                emit_expr_c(u, fn, n->c, out, nd);
                seed_buf_puts(out, ");\n");
            } else {
                seed_buf_puts(out, "    seed_slice_set_");
                seed_buf_puts(out, slice_elem_suffix(se));
                seed_buf_putc(out, '(');
                emit_expr_c(u, fn, n->a, out, nd);
                seed_buf_puts(out, ", ");
                emit_expr_c(u, fn, n->b, out, nd);
                seed_buf_puts(out, ", ");
                emit_expr_c(u, fn, n->c, out, nd);
                seed_buf_puts(out, ");\n");
            }
            if (is_tail) emit_ret_zero_c(u, fn, out);
            return;
        }
        uint32_t acap = expr_arena_cap(u, fn, n->a);
        if (acap > 0U) {
            if ((n->flags & SEED_NODE_BOUNDS_PROVED) != 0U) {
                seed_buf_puts(out, "    ");
                emit_bvar_name(u, fn, u->skel[n->a].a, out);
                seed_buf_puts(out, "[(size_t)(");
                emit_expr_c(u, fn, n->b, out, nd);
                seed_buf_puts(out, ")] = (uint8_t)(");
                emit_expr_c(u, fn, n->c, out, nd);
                seed_buf_puts(out, ");\n");
            } else {
                seed_buf_puts(out, "    if ((");
                emit_expr_c(u, fn, n->b, out, nd);
                seed_buf_puts(out, ") < UINT64_C(");
                seed_buf_put_u64(out, (uint64_t)acap);
                seed_buf_puts(out, ")) { ");
                emit_bvar_name(u, fn, u->skel[n->a].a, out);
                seed_buf_putc(out, '[');
                emit_expr_c(u, fn, n->b, out, nd);
                seed_buf_puts(out, "] = (uint8_t)(");
                emit_expr_c(u, fn, n->c, out, nd);
                seed_buf_puts(out, "); }\n");
            }
            if (is_tail) emit_ret_zero_c(u, fn, out);
            return;
        }
        seed_buf_puts(out, "    ");
        if (n->a > 0U && n->a < u->skel_count && u->skel[n->a].op == SEED_OP_BVAR) {
            emit_bvar_name(u, fn, u->skel[n->a].a, out);
        }
        seed_buf_putc(out, '[');
        emit_expr_c(u, fn, n->b, out, nd);
        seed_buf_puts(out, "] = ");
        emit_expr_c(u, fn, n->c, out, nd);
        seed_buf_puts(out, ";\n");
        if (is_tail) {
            seed_buf_puts(out, "    return UINT64_C(0);\n");
        }
        return;
    }
    if (n->op == SEED_OP_STEP) {
        uint32_t loop_lidx = n->c & 0xFFFFU;
        uint32_t where_expr = 0U;
        uint32_t body_node = n->b;
        if ((n->flags & 2U) != 0U && n->b > 0U && n->b < u->skel_count &&
            u->skel[n->b].op == SEED_OP_ARG) {
            where_expr = u->skel[n->b].a;
            body_node = u->skel[n->b].b;
        }
        if ((n->flags & 1U) != 0U && n->slot_idx > 0U) {
            seed_buf_puts(out, "    { uint64_t seed_lim_");
            seed_buf_put_u64(out, (uint64_t)node);
            seed_buf_puts(out, " = ");
            emit_expr_c(u, fn, n->slot_idx, out, nd);
            seed_buf_puts(out, ";\n    for (uint64_t v");
            seed_buf_put_u64(out, (uint64_t)loop_lidx);
            seed_buf_puts(out, " = UINT64_C(0); v");
            seed_buf_put_u64(out, (uint64_t)loop_lidx);
            seed_buf_puts(out, " < UINT64_C(");
            seed_buf_put_u64(out, (uint64_t)n->a);
            seed_buf_puts(out, ") && v");
            seed_buf_put_u64(out, (uint64_t)loop_lidx);
            seed_buf_puts(out, " < seed_lim_");
            seed_buf_put_u64(out, (uint64_t)node);
            if (where_expr > 0U) {
                seed_buf_puts(out, " && ((");
                emit_expr_c(u, fn, where_expr, out, nd);
                seed_buf_puts(out, ") != UINT64_C(0))");
            }
            seed_buf_puts(out, "; ++v");
            seed_buf_put_u64(out, (uint64_t)loop_lidx);
            seed_buf_puts(out, ") {\n");
            uint32_t saved_sc = g_c_secret_local_cnt;
            emit_stmt_c(u, fn, body_node, out, nd, false);
            emit_c_zeroize_range(u, fn, saved_sc, false, out);
            g_c_secret_local_cnt = saved_sc;
            seed_buf_puts(out, "    } }\n");
        } else {
            seed_buf_puts(out, "    for (uint64_t v");
            seed_buf_put_u64(out, (uint64_t)loop_lidx);
            seed_buf_puts(out, " = UINT64_C(0); v");
            seed_buf_put_u64(out, (uint64_t)loop_lidx);
            seed_buf_puts(out, " < UINT64_C(");
            seed_buf_put_u64(out, (uint64_t)n->a);
            seed_buf_putc(out, ')');
            if (where_expr > 0U) {
                seed_buf_puts(out, " && ((");
                emit_expr_c(u, fn, where_expr, out, nd);
                seed_buf_puts(out, ") != UINT64_C(0))");
            }
            seed_buf_puts(out, "; ++v");
            seed_buf_put_u64(out, (uint64_t)loop_lidx);
            seed_buf_puts(out, ") {\n");
            uint32_t saved_sc = g_c_secret_local_cnt;
            emit_stmt_c(u, fn, body_node, out, nd, false);
            emit_c_zeroize_range(u, fn, saved_sc, false, out);
            g_c_secret_local_cnt = saved_sc;
            seed_buf_puts(out, "    }\n");
        }
        if (is_tail) {
            emit_ret_zero_c(u, fn, out);
        }
        return;
    }
    if (n->op == SEED_OP_UNCOMPUTE) {
        if (is_tail) {
            emit_ret_zero_c(u, fn, out);
        } else {
            seed_buf_puts(out, "    (void)0;\n");
        }
        return;
    }
    if (n->op == SEED_OP_IF && (!is_tail || stmt_has_side_effect(u, node, 0U))) {
        uint32_t el = n->c & 0xFFFFU;
        uint32_t saved_sc = g_c_secret_local_cnt;
        seed_buf_puts(out, "    if ((");
        emit_expr_c(u, fn, n->a, out, nd);
        seed_buf_puts(out, ") != UINT64_C(0)) {\n");
        emit_stmt_c(u, fn, n->b, out, nd, is_tail);
        if (!is_tail) emit_c_zeroize_range(u, fn, saved_sc, false, out);
        g_c_secret_local_cnt = saved_sc;
        if (el != 0U) {
            seed_buf_puts(out, "    } else {\n");
            emit_stmt_c(u, fn, el, out, nd, is_tail);
            if (!is_tail) emit_c_zeroize_range(u, fn, saved_sc, false, out);
            g_c_secret_local_cnt = saved_sc;
        }
        seed_buf_puts(out, "    }\n");
        return;
    }
    if (n->op == SEED_OP_RET) {
        emit_ret_expr_c(u, fn, n->a, out, nd);
        return;
    }
    if (n->op == SEED_OP_ASSERT_EQ) {
        if (g_c_in_test) {
            if (expr_is_r4(u, fn, n->a, 0U)) {
                seed_buf_puts(out, "    seed_assert_eq64(seed_r4_eq(");
                emit_expr_c(u, fn, n->a, out, nd);
                seed_buf_puts(out, ", ");
                emit_expr_c(u, fn, n->b, out, nd);
                seed_buf_puts(out, "), UINT64_C(1), UINT64_C(");
                seed_buf_put_u64(out, (uint64_t)n->c);
                seed_buf_puts(out, "));\n");
                if (is_tail) emit_ret_zero_c(u, fn, out);
                return;
            }
            seed_buf_puts(out, "    seed_assert_eq64((uint64_t)(");
            emit_expr_c(u, fn, n->a, out, nd);
            seed_buf_puts(out, "), (uint64_t)(");
            emit_expr_c(u, fn, n->b, out, nd);
            seed_buf_puts(out, "), UINT64_C(");
            seed_buf_put_u64(out, (uint64_t)n->c);
            seed_buf_puts(out, "));\n");
            if (is_tail) emit_ret_zero_c(u, fn, out);
            return;
        }
        if (is_tail) {
            emit_ret_expr_c(u, fn, node, out, nd);
        } else {
            seed_buf_puts(out, "    (void)(");
            emit_expr_c(u, fn, node, out, nd);
            seed_buf_puts(out, ");\n");
        }
        return;
    }
    if (n->op == SEED_OP_PROVIDE_SCOPE) {
        char cname[SEED_MAX_IDENT];
        seed_sym_read(u, n->a, cname, sizeof(cname));
        uint32_t saved_sc = g_c_secret_local_cnt;
        seed_buf_puts(out, "    {\n    uint64_t seed_cap_");
        seed_buf_puts(out, cname[0] ? cname : "cap");
        seed_buf_puts(out, " = ");
        emit_expr_c(u, fn, n->b, out, nd);
        seed_buf_puts(out, ";\n    (void)seed_cap_");
        seed_buf_puts(out, cname[0] ? cname : "cap");
        seed_buf_puts(out, ";\n");
        emit_stmt_c(u, fn, n->c, out, nd, is_tail);
        if (!is_tail) emit_c_zeroize_range(u, fn, saved_sc, false, out);
        g_c_secret_local_cnt = saved_sc;
        seed_buf_puts(out, "    }\n");
        return;
    }
    if (n->op == SEED_OP_MATCH &&
        (g_c_ring0_strict || !is_tail || stmt_has_side_effect(u, node, 0U))) {
        uint32_t cur = n->b;
        uint32_t guard = 0U;
        uint32_t saved_sc = g_c_secret_local_cnt;
        while (cur > 0U && cur < u->skel_count && guard < 64U) {
            const seed_skel_node_t *arm = &u->skel[cur];
            if (arm->op != SEED_OP_MATCH_ARM) break;
            if ((arm->flags & 1U) != 0U || arm->c == 0U) {
                seed_buf_puts(out, guard == 0U ? "    {\n" : "    } else {\n");
                emit_stmt_c(u, fn, arm->b, out, nd, is_tail);
                if (!is_tail) emit_c_zeroize_range(u, fn, saved_sc, false, out);
                g_c_secret_local_cnt = saved_sc;
                seed_buf_puts(out, "    }\n");
                break;
            }
            seed_buf_puts(out, guard == 0U ? "    if (" : "    } else if (");
            emit_match_pat_cond_c(u, fn, n->a, arm, out, nd);
            seed_buf_puts(out, ") {\n");
            emit_stmt_c(u, fn, arm->b, out, nd, is_tail);
            if (!is_tail) emit_c_zeroize_range(u, fn, saved_sc, false, out);
            g_c_secret_local_cnt = saved_sc;
            cur = arm->c;
            guard++;
        }
        return;
    }
    if (is_tail) {
        emit_ret_expr_c(u, fn, node, out, nd);
    } else {
        seed_buf_puts(out, "    (void)(");
        emit_expr_c(u, fn, node, out, nd);
        seed_buf_puts(out, ");\n");
    }
}

static void emit_fn_sig_c(const seed_unit_t *u, const seed_fn_decl_t *fn, seed_buf_t *out) {
    char fname[SEED_MAX_IDENT];
    seed_sym_read(u, fn->name_sym, fname, sizeof(fname));
    uint32_t ret_st = seed_fn_ret_struct_idx(u, fn);
    if (ret_st < u->type_count) {
        char rtn[SEED_MAX_IDENT];
        seed_sym_read(u, u->types[ret_st].name_sym, rtn, sizeof(rtn));
        seed_buf_puts(out, "static inline seed_pod_");
        seed_buf_puts(out, rtn);
        seed_buf_puts(out, " seed_fn_");
    } else if (fn_ret_is_r4(u, fn)) {
        seed_buf_puts(out, "static inline seed_r4_t seed_fn_");
    } else {
        seed_buf_puts(out, "static inline uint64_t seed_fn_");
    }
    seed_buf_puts(out, fname);
    seed_buf_putc(out, '(');
    if (fn->param_count == 0U) {
        seed_buf_puts(out, "void");
    } else {
        for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
            if (pi > 0U) seed_buf_puts(out, ", ");
            const seed_param_t *pr = &fn->params[pi];
            char pn[SEED_MAX_IDENT];
            seed_sym_read(u, pr->name_sym, pn, sizeof(pn));
            if (pr->slot_idx < u->slot_count &&
                u->slots[pr->slot_idx].type_kind == (uint8_t)SEED_TY_SLICE) {
                uint8_t se = u->slots[pr->slot_idx].pad0 > 0U
                                 ? u->slots[pr->slot_idx].pad0
                                 : (uint8_t)SEED_TY_U8;
                seed_buf_puts(out, "seed_slice_");
                seed_buf_puts(out, slice_elem_suffix(se));
                seed_buf_puts(out, "_t ");
                seed_buf_puts(out, pn);
            } else if (param_is_r4(u, fn, pi)) {
                seed_buf_puts(out, "seed_r4_t ");
                seed_buf_puts(out, pn);
            } else if (pr->type_idx < u->type_count && !u->types[pr->type_idx].is_alias) {
                char tn[SEED_MAX_IDENT];
                seed_sym_read(u, u->types[pr->type_idx].name_sym, tn, sizeof(tn));
                seed_buf_puts(out, pr->is_mut ? "seed_pod_" : "const seed_pod_");
                seed_buf_puts(out, tn);
                seed_buf_puts(out, " *");
                seed_buf_puts(out, pn);
            } else {
                seed_buf_puts(out, "uint64_t ");
                seed_buf_puts(out, pn);
            }
        }
    }
    seed_buf_putc(out, ')');
}

static void emit_r4_helpers_c(seed_buf_t *out, bool ring0_strict) {
    seed_buf_puts(out,
        "#ifndef SEED_GEN_R4_HELPERS_H\n"
        "#define SEED_GEN_R4_HELPERS_H\n\n");
    if (ring0_strict) {
        seed_buf_puts(out,
            "#ifndef SEED_RING0_STRICT\n"
            "#define SEED_RING0_STRICT 1\n"
            "#endif\n");
    }
    seed_buf_puts(out,
        "#if !defined(SEED_RING0_STRICT) && (defined(__ARM_NEON) || defined(__SSE2__)) && \\\n"
        "    (defined(__clang__) || defined(__GNUC__))\n"
        "typedef uint32_t seed_r4_vec_t __attribute__((__vector_size__(16)));\n"
        "typedef struct { seed_r4_vec_t v; } seed_r4_t;\n"
        "#define SEED_R4_USE_VEC 1\n"
        "#else\n"
        "typedef struct { uint32_t v[4]; } seed_r4_t;\n"
        "#define SEED_R4_USE_VEC 0\n"
        "#endif\n\n"
        "static inline seed_r4_t seed_r4_pack(uint64_t a, uint64_t b, uint64_t c, uint64_t d) {\n"
        "    seed_r4_t r = {{(uint32_t)a, (uint32_t)b, (uint32_t)c, (uint32_t)d}};\n"
        "    return r;\n"
        "}\n"
        "static inline uint64_t seed_r4_lane(seed_r4_t x, uint64_t idx) {\n"
        "    return (uint64_t)x.v[idx & UINT64_C(3)];\n"
        "}\n"
        "static inline seed_r4_t seed_r4_add(seed_r4_t a, seed_r4_t b) {\n"
        "    seed_r4_t r;\n"
        "#if SEED_R4_USE_VEC\n"
        "    r.v = a.v + b.v;\n"
        "#else\n"
        "    r.v[0] = (uint32_t)(a.v[0] + b.v[0]);\n"
        "    r.v[1] = (uint32_t)(a.v[1] + b.v[1]);\n"
        "    r.v[2] = (uint32_t)(a.v[2] + b.v[2]);\n"
        "    r.v[3] = (uint32_t)(a.v[3] + b.v[3]);\n"
        "#endif\n"
        "    return r;\n"
        "}\n"
        "static inline seed_r4_t seed_r4_xor(seed_r4_t a, seed_r4_t b) {\n"
        "    seed_r4_t r;\n"
        "#if SEED_R4_USE_VEC\n"
        "    r.v = a.v ^ b.v;\n"
        "#else\n"
        "    r.v[0] = a.v[0] ^ b.v[0];\n"
        "    r.v[1] = a.v[1] ^ b.v[1];\n"
        "    r.v[2] = a.v[2] ^ b.v[2];\n"
        "    r.v[3] = a.v[3] ^ b.v[3];\n"
        "#endif\n"
        "    return r;\n"
        "}\n"
        "static inline seed_r4_t seed_r4_rotl(seed_r4_t a, uint64_t k) {\n"
        "    uint32_t s = (uint32_t)(k & UINT64_C(31));\n"
        "    if (s == UINT32_C(0)) { return a; }\n"
        "    uint32_t rs = UINT32_C(32) - s;\n"
        "    seed_r4_t r;\n"
        "#if SEED_R4_USE_VEC\n"
        "    r.v = (a.v << s) | (a.v >> rs);\n"
        "#else\n"
        "    r.v[0] = (a.v[0] << s) | (a.v[0] >> rs);\n"
        "    r.v[1] = (a.v[1] << s) | (a.v[1] >> rs);\n"
        "    r.v[2] = (a.v[2] << s) | (a.v[2] >> rs);\n"
        "    r.v[3] = (a.v[3] << s) | (a.v[3] >> rs);\n"
        "#endif\n"
        "    return r;\n"
        "}\n"
        "static inline seed_r4_t seed_r4_rotr(seed_r4_t a, uint64_t k) {\n"
        "    uint32_t s = (uint32_t)(k & UINT64_C(31));\n"
        "    if (s == UINT32_C(0)) { return a; }\n"
        "    uint32_t ls = UINT32_C(32) - s;\n"
        "    seed_r4_t r;\n"
        "#if SEED_R4_USE_VEC\n"
        "    r.v = (a.v >> s) | (a.v << ls);\n"
        "#else\n"
        "    r.v[0] = (a.v[0] >> s) | (a.v[0] << ls);\n"
        "    r.v[1] = (a.v[1] >> s) | (a.v[1] << ls);\n"
        "    r.v[2] = (a.v[2] >> s) | (a.v[2] << ls);\n"
        "    r.v[3] = (a.v[3] >> s) | (a.v[3] << ls);\n"
        "#endif\n"
        "    return r;\n"
        "}\n"
        "static inline seed_r4_t seed_r4_shuf1(seed_r4_t a) {\n"
        "    seed_r4_t r = {{a.v[1], a.v[2], a.v[3], a.v[0]}};\n"
        "    return r;\n"
        "}\n"
        "static inline seed_r4_t seed_r4_shuf2(seed_r4_t a) {\n"
        "    seed_r4_t r = {{a.v[2], a.v[3], a.v[0], a.v[1]}};\n"
        "    return r;\n"
        "}\n"
        "static inline seed_r4_t seed_r4_shuf3(seed_r4_t a) {\n"
        "    seed_r4_t r = {{a.v[3], a.v[0], a.v[1], a.v[2]}};\n"
        "    return r;\n"
        "}\n"
        "static inline seed_r4_t seed_r4_shuf(seed_r4_t a, uint64_t rot) {\n"
        "    uint32_t k = (uint32_t)(rot & UINT64_C(3));\n"
        "    seed_r4_t r = {{\n"
        "        a.v[k],\n"
        "        a.v[(k + UINT32_C(1)) & UINT32_C(3)],\n"
        "        a.v[(k + UINT32_C(2)) & UINT32_C(3)],\n"
        "        a.v[(k + UINT32_C(3)) & UINT32_C(3)]\n"
        "    }};\n"
        "    return r;\n"
        "}\n"
        "static inline seed_r4_t seed_r4_load_unchecked(seed_slice_u8_t s, uint64_t off) {\n"
        "    const uint8_t *p = s.ptr + off;\n"
        "    seed_r4_t r = {{\n"
        "        (uint32_t)p[0]  | ((uint32_t)p[1]  << 8U) | ((uint32_t)p[2]  << 16U) | ((uint32_t)p[3]  << 24U),\n"
        "        (uint32_t)p[4]  | ((uint32_t)p[5]  << 8U) | ((uint32_t)p[6]  << 16U) | ((uint32_t)p[7]  << 24U),\n"
        "        (uint32_t)p[8]  | ((uint32_t)p[9]  << 8U) | ((uint32_t)p[10] << 16U) | ((uint32_t)p[11] << 24U),\n"
        "        (uint32_t)p[12] | ((uint32_t)p[13] << 8U) | ((uint32_t)p[14] << 16U) | ((uint32_t)p[15] << 24U)\n"
        "    }};\n"
        "    return r;\n"
        "}\n"
        "static inline seed_r4_t seed_r4_load(seed_slice_u8_t s, uint64_t off) {\n"
        "    if (off > s.len || (s.len - off) < UINT64_C(16)) {\n"
        "        seed_r4_t z = {{UINT32_C(0), UINT32_C(0), UINT32_C(0), UINT32_C(0)}};\n"
        "        return z;\n"
        "    }\n"
        "    return seed_r4_load_unchecked(s, off);\n"
        "}\n"
        "static inline uint64_t seed_r4_store_unchecked(seed_slice_u8_t s, uint64_t off, seed_r4_t x) {\n"
        "    uint8_t *p = s.ptr + off;\n"
        "    uint32_t w0 = x.v[0], w1 = x.v[1], w2 = x.v[2], w3 = x.v[3];\n"
        "    p[0]  = (uint8_t)(w0 & UINT32_C(0xFF));\n"
        "    p[1]  = (uint8_t)((w0 >> 8U) & UINT32_C(0xFF));\n"
        "    p[2]  = (uint8_t)((w0 >> 16U) & UINT32_C(0xFF));\n"
        "    p[3]  = (uint8_t)((w0 >> 24U) & UINT32_C(0xFF));\n"
        "    p[4]  = (uint8_t)(w1 & UINT32_C(0xFF));\n"
        "    p[5]  = (uint8_t)((w1 >> 8U) & UINT32_C(0xFF));\n"
        "    p[6]  = (uint8_t)((w1 >> 16U) & UINT32_C(0xFF));\n"
        "    p[7]  = (uint8_t)((w1 >> 24U) & UINT32_C(0xFF));\n"
        "    p[8]  = (uint8_t)(w2 & UINT32_C(0xFF));\n"
        "    p[9]  = (uint8_t)((w2 >> 8U) & UINT32_C(0xFF));\n"
        "    p[10] = (uint8_t)((w2 >> 16U) & UINT32_C(0xFF));\n"
        "    p[11] = (uint8_t)((w2 >> 24U) & UINT32_C(0xFF));\n"
        "    p[12] = (uint8_t)(w3 & UINT32_C(0xFF));\n"
        "    p[13] = (uint8_t)((w3 >> 8U) & UINT32_C(0xFF));\n"
        "    p[14] = (uint8_t)((w3 >> 16U) & UINT32_C(0xFF));\n"
        "    p[15] = (uint8_t)((w3 >> 24U) & UINT32_C(0xFF));\n"
        "    return UINT64_C(16);\n"
        "}\n"
        "static inline uint64_t seed_r4_store(seed_slice_u8_t s, uint64_t off, seed_r4_t x) {\n"
        "    if (off > s.len || (s.len - off) < UINT64_C(16)) { return UINT64_C(0); }\n"
        "    return seed_r4_store_unchecked(s, off, x);\n"
        "}\n"
        "static inline seed_r4_t seed_r4_select(uint64_t cond, seed_r4_t t, seed_r4_t f) {\n"
        "    uint32_t m = UINT32_C(0) - (uint32_t)(cond != UINT64_C(0));\n"
        "#if !defined(SEED_REFINE_MODE) && (defined(__GNUC__) || defined(__clang__))\n"
        "    __asm__(\"\" : \"+r\"(m));\n"
        "#endif\n"
        "    seed_r4_t r;\n"
        "#if SEED_R4_USE_VEC\n"
        "    seed_r4_vec_t mv = {m, m, m, m};\n"
        "    r.v = (t.v & mv) | (f.v & ~mv);\n"
        "#else\n"
        "    r.v[0] = (t.v[0] & m) | (f.v[0] & ~m);\n"
        "    r.v[1] = (t.v[1] & m) | (f.v[1] & ~m);\n"
        "    r.v[2] = (t.v[2] & m) | (f.v[2] & ~m);\n"
        "    r.v[3] = (t.v[3] & m) | (f.v[3] & ~m);\n"
        "#endif\n"
        "    return r;\n"
        "}\n"
        "static inline uint64_t seed_r4_eq(seed_r4_t a, seed_r4_t b) {\n"
        "    return (uint64_t)(a.v[0] == b.v[0] && a.v[1] == b.v[1] &&\n"
        "                      a.v[2] == b.v[2] && a.v[3] == b.v[3]);\n"
        "}\n"
        "static inline void seed_zeroize_r4(seed_r4_t *x) {\n"
        "    volatile seed_r4_t *p = x;\n"
        "    seed_r4_t z = {{UINT32_C(0), UINT32_C(0), UINT32_C(0), UINT32_C(0)}};\n"
        "    *p = z;\n"
        "}\n\n"
        "#endif /* SEED_GEN_R4_HELPERS_H */\n\n");
}

bool seed_emit_c17_ex(const seed_unit_t *u, seed_buf_t *out, bool include_pod_abi,
                      bool ring0_strict) {
    if (!u || !out) {
        return false;
    }
    bool prev_strict = g_c_ring0_strict;
    g_c_ring0_strict = ring0_strict;
    seed_buf_puts(out,
        "/* SPDX-License-Identifier: MIT */\n"
        "/* Auto-generated by Seed Compiler v1.0.0 (Ring-0 Pure-GPR, 0 heap, 0 FPU, 0 div, 0 NSW) */\n"
        "#ifndef SEED_GEN_RING0_HELPERS_H\n"
        "#define SEED_GEN_RING0_HELPERS_H\n\n"
        "#include <stdint.h>\n"
        "#include <stdbool.h>\n"
        "#include <stddef.h>\n\n");
    /* Helper prologue guarded separately so multiple namespaces can share one TU */
    seed_buf_puts(out,
        "static inline uint64_t seed_wrap_add64(uint64_t a, uint64_t b) { return a + b; }\n"
        "static inline uint64_t seed_wrap_sub64(uint64_t a, uint64_t b) { return a - b; }\n"
        "static inline uint64_t seed_wrap_mul64(uint64_t a, uint64_t b) { return a * b; }\n\n"
        "static inline uint64_t seed_bool_and64(uint64_t a, uint64_t b) {\n"
        "    uint64_t ba = (uint64_t)(a != UINT64_C(0));\n"
        "    uint64_t bb = (uint64_t)(b != UINT64_C(0));\n"
        "    return (ba + bb) >> UINT64_C(1);\n"
        "}\n\n"
        "static inline uint64_t seed_bool_or64(uint64_t a, uint64_t b) {\n"
        "    uint64_t ba = (uint64_t)(a != UINT64_C(0));\n"
        "    uint64_t bb = (uint64_t)(b != UINT64_C(0));\n"
        "    return (uint64_t)((ba + bb) != UINT64_C(0));\n"
        "}\n\n"
        "static inline uint64_t seed_mux_u64(uint64_t cond, uint64_t t, uint64_t f) {\n"
        "    uint64_t m = UINT64_C(0) - (uint64_t)(cond != UINT64_C(0));\n"
        "    return (t & m) | (f & ~m);\n"
        "}\n\n"
        "static inline uint64_t seed_secret_mux_u64(uint64_t cond, uint64_t t, uint64_t f) {\n"
        "    uint64_t m = UINT64_C(0) - (uint64_t)(cond != UINT64_C(0));\n"
        "#if !defined(SEED_REFINE_MODE) && (defined(__GNUC__) || defined(__clang__))\n"
        "    __asm__(\"\" : \"+r\"(m));\n"
        "#endif\n"
        "    return (t & m) | (f & ~m);\n"
        "}\n\n"
        "static inline void seed_zeroize_u64(uint64_t *x) {\n"
        "    volatile uint64_t *p = x;\n"
        "    *p = UINT64_C(0);\n"
        "}\n\n"
        "static inline uint64_t seed_ashr_i64(uint64_t ux, uint64_t sh) {\n"
        "    uint64_t s = sh & UINT64_C(63);\n"
        "    uint64_t neg = UINT64_C(0) - (ux >> UINT64_C(63));\n"
        "    uint64_t fill = seed_mux_u64(s, neg << ((UINT64_C(64) - s) & UINT64_C(63)), UINT64_C(0));\n"
        "    return (ux >> s) | fill;\n"
        "}\n\n"
        "static inline uint64_t seed_sym_shr_i64(uint64_t ux, uint64_t sh) {\n"
        "    uint64_t s = sh & UINT64_C(63);\n"
        "    uint64_t is_neg = ux >> UINT64_C(63);\n"
        "    uint64_t mag = seed_mux_u64(is_neg, UINT64_C(0) - ux, ux);\n"
        "    uint64_t half = seed_mux_u64(s, UINT64_C(1) << ((s - UINT64_C(1)) & UINT64_C(63)), UINT64_C(0));\n"
        "    uint64_t res = (mag + half) >> s;\n"
        "    return seed_mux_u64(is_neg, UINT64_C(0) - res, res);\n"
        "}\n\n"
        "static inline uint64_t seed_mul_shr_i64(uint64_t ua, uint64_t ub, uint64_t sh) {\n"
        "    uint64_t na = ua >> UINT64_C(63);\n"
        "    uint64_t nb = ub >> UINT64_C(63);\n"
        "    uint64_t neg = na ^ nb;\n"
        "    uint64_t ma = seed_mux_u64(na, UINT64_C(0) - ua, ua);\n"
        "    uint64_t mb = seed_mux_u64(nb, UINT64_C(0) - ub, ub);\n"
        "    uint64_t mask = UINT64_C(0xFFFFFFFF);\n"
        "    uint64_t a0 = ma & mask, a1 = ma >> UINT64_C(32);\n"
        "    uint64_t b0 = mb & mask, b1 = mb >> UINT64_C(32);\n"
        "    uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;\n"
        "    uint64_t mid = (p00 >> UINT64_C(32)) + (p01 & mask) + (p10 & mask);\n"
        "    uint64_t lo = (p00 & mask) | (mid << UINT64_C(32));\n"
        "    uint64_t hi = p11 + (p01 >> UINT64_C(32)) + (p10 >> UINT64_C(32)) + (mid >> UINT64_C(32));\n"
        "    uint64_t s = sh & UINT64_C(127);\n"
        "    uint64_t s64 = s & UINT64_C(63);\n"
        "    uint64_t carry = seed_mux_u64(s64, hi << ((UINT64_C(64) - s64) & UINT64_C(63)), UINT64_C(0));\n"
        "    uint64_t r_lo = (lo >> s64) | carry;\n"
        "    uint64_t r_hi = hi >> s64;\n"
        "    uint64_t mag = seed_mux_u64((uint64_t)(s >= UINT64_C(64)), r_hi, r_lo);\n"
        "    return seed_mux_u64(neg, UINT64_C(0) - mag, mag);\n"
        "}\n\n"
        "static inline uint64_t seed_sat_add_i64(uint64_t ua, uint64_t ub) {\n"
        "    uint64_t us = ua + ub;\n"
        "    uint64_t sign = UINT64_C(0x8000000000000000);\n"
        "    uint64_t ovf = (~(ua ^ ub) & (ua ^ us)) & sign;\n"
        "    uint64_t sat = seed_mux_u64(ua & sign, sign, UINT64_C(0x7FFFFFFFFFFFFFFF));\n"
        "    return seed_mux_u64(ovf, sat, us);\n"
        "}\n\n"
        "static inline uint64_t seed_sat_sub_i64(uint64_t ua, uint64_t ub) {\n"
        "    uint64_t ud = ua - ub;\n"
        "    uint64_t sign = UINT64_C(0x8000000000000000);\n"
        "    uint64_t ovf = ((ua ^ ub) & (ua ^ ud)) & sign;\n"
        "    uint64_t sat = seed_mux_u64(ua & sign, sign, UINT64_C(0x7FFFFFFFFFFFFFFF));\n"
        "    return seed_mux_u64(ovf, sat, ud);\n"
        "}\n\n"
        "static inline uint32_t seed_clz64(uint64_t x) {\n"
        "    uint64_t nz = (uint64_t)(x != UINT64_C(0));\n"
        "    uint64_t v = seed_mux_u64(nz, x, UINT64_C(1));\n"
        "    uint32_t c = (uint32_t)__builtin_clzll(v);\n"
        "    return (uint32_t)seed_mux_u64(nz, (uint64_t)c, UINT64_C(64));\n"
        "}\n\n"
        "static inline uint64_t seed_rotl64(uint64_t x, uint64_t k) {\n"
        "    uint64_t s = k & UINT64_C(63);\n"
        "    return (x << s) | (x >> ((UINT64_C(64) - s) & UINT64_C(63)));\n"
        "}\n\n"
        "static inline uint64_t seed_rotr64(uint64_t x, uint64_t k) {\n"
        "    uint64_t s = k & UINT64_C(63);\n"
        "    return (x >> s) | (x << ((UINT64_C(64) - s) & UINT64_C(63)));\n"
        "}\n\n"
        "static inline uint64_t seed_ctz64(uint64_t x) {\n"
        "    if (x == UINT64_C(0)) return UINT64_C(64);\n"
        "    uint64_t n = UINT64_C(0);\n"
        "    if ((x & UINT64_C(0x00000000FFFFFFFF)) == UINT64_C(0)) { n += UINT64_C(32); x >>= UINT64_C(32); }\n"
        "    if ((x & UINT64_C(0x000000000000FFFF)) == UINT64_C(0)) { n += UINT64_C(16); x >>= UINT64_C(16); }\n"
        "    if ((x & UINT64_C(0x00000000000000FF)) == UINT64_C(0)) { n += UINT64_C(8);  x >>= UINT64_C(8); }\n"
        "    if ((x & UINT64_C(0x000000000000000F)) == UINT64_C(0)) { n += UINT64_C(4);  x >>= UINT64_C(4); }\n"
        "    if ((x & UINT64_C(0x0000000000000003)) == UINT64_C(0)) { n += UINT64_C(2);  x >>= UINT64_C(2); }\n"
        "    if ((x & UINT64_C(0x0000000000000001)) == UINT64_C(0)) { n += UINT64_C(1); }\n"
        "    return n;\n"
        "}\n\n"
        "static inline uint64_t seed_popcnt64(uint64_t x) {\n"
        "    x = x - ((x >> UINT64_C(1)) & UINT64_C(0x5555555555555555));\n"
        "    x = (x & UINT64_C(0x3333333333333333)) + ((x >> UINT64_C(2)) & UINT64_C(0x3333333333333333));\n"
        "    x = (x + (x >> UINT64_C(4))) & UINT64_C(0x0F0F0F0F0F0F0F0F);\n"
        "    return (x * UINT64_C(0x0101010101010101)) >> UINT64_C(56);\n"
        "}\n\n"
        "typedef struct { uint8_t  *ptr; uint64_t len; } seed_slice_u8_t;\n"
        "typedef struct { uint32_t *ptr; uint64_t len; } seed_slice_u32_t;\n"
        "typedef struct { uint64_t *ptr; uint64_t len; } seed_slice_u64_t;\n"
        "typedef struct { int64_t  *ptr; uint64_t len; } seed_slice_i64_t;\n\n"
        "static inline uint64_t seed_slice_get_u8(seed_slice_u8_t s, uint64_t i) { return (i < s.len) ? (uint64_t)s.ptr[i] : UINT64_C(0); }\n"
        "static inline uint64_t seed_slice_get_u32(seed_slice_u32_t s, uint64_t i) { return (i < s.len) ? (uint64_t)s.ptr[i] : UINT64_C(0); }\n"
        "static inline uint64_t seed_slice_get_u64(seed_slice_u64_t s, uint64_t i) { return (i < s.len) ? s.ptr[i] : UINT64_C(0); }\n"
        "static inline uint64_t seed_slice_get_i64(seed_slice_i64_t s, uint64_t i) { return (i < s.len) ? (uint64_t)s.ptr[i] : UINT64_C(0); }\n"
        "static inline void seed_slice_set_u8(seed_slice_u8_t s, uint64_t i, uint64_t v) { if (i < s.len) s.ptr[i] = (uint8_t)v; }\n"
        "static inline void seed_slice_set_u32(seed_slice_u32_t s, uint64_t i, uint64_t v) { if (i < s.len) s.ptr[i] = (uint32_t)v; }\n"
        "static inline void seed_slice_set_u64(seed_slice_u64_t s, uint64_t i, uint64_t v) { if (i < s.len) s.ptr[i] = v; }\n"
        "static inline void seed_slice_set_i64(seed_slice_i64_t s, uint64_t i, uint64_t v) { if (i < s.len) s.ptr[i] = (int64_t)v; }\n"
        "static inline seed_slice_u8_t seed_slice_from_u8(uint8_t *p, uint64_t cap, uint64_t len) { seed_slice_u8_t r; r.ptr = p; r.len = (len < cap) ? len : cap; return r; }\n"
        "static inline seed_slice_u32_t seed_slice_from_u32(uint32_t *p, uint64_t cap, uint64_t len) { seed_slice_u32_t r; r.ptr = p; r.len = (len < cap) ? len : cap; return r; }\n"
        "static inline seed_slice_u64_t seed_slice_from_u64(uint64_t *p, uint64_t cap, uint64_t len) { seed_slice_u64_t r; r.ptr = p; r.len = (len < cap) ? len : cap; return r; }\n"
        "static inline seed_slice_i64_t seed_slice_from_i64(int64_t *p, uint64_t cap, uint64_t len) { seed_slice_i64_t r; r.ptr = p; r.len = (len < cap) ? len : cap; return r; }\n"
        "static inline seed_slice_u8_t seed_subslice_u8(seed_slice_u8_t s, uint64_t off, uint64_t len) { seed_slice_u8_t r; if (off >= s.len) { r.ptr = s.ptr; r.len = 0; return r; } uint64_t a = s.len - off; r.ptr = s.ptr + off; r.len = (len < a) ? len : a; return r; }\n"
        "static inline seed_slice_u32_t seed_subslice_u32(seed_slice_u32_t s, uint64_t off, uint64_t len) { seed_slice_u32_t r; if (off >= s.len) { r.ptr = s.ptr; r.len = 0; return r; } uint64_t a = s.len - off; r.ptr = s.ptr + off; r.len = (len < a) ? len : a; return r; }\n"
        "static inline seed_slice_u64_t seed_subslice_u64(seed_slice_u64_t s, uint64_t off, uint64_t len) { seed_slice_u64_t r; if (off >= s.len) { r.ptr = s.ptr; r.len = 0; return r; } uint64_t a = s.len - off; r.ptr = s.ptr + off; r.len = (len < a) ? len : a; return r; }\n"
        "static inline seed_slice_i64_t seed_subslice_i64(seed_slice_i64_t s, uint64_t off, uint64_t len) { seed_slice_i64_t r; if (off >= s.len) { r.ptr = s.ptr; r.len = 0; return r; } uint64_t a = s.len - off; r.ptr = s.ptr + off; r.len = (len < a) ? len : a; return r; }\n"
        "static inline uint64_t seed_slice_copy_u8(seed_slice_u8_t dst, uint64_t dst_off, seed_slice_u8_t src, uint64_t src_off, uint64_t len) {\n"
        "    if (dst_off >= dst.len || src_off >= src.len || len == UINT64_C(0)) { return UINT64_C(0); }\n"
        "    uint64_t da = dst.len - dst_off;\n"
        "    uint64_t sa = src.len - src_off;\n"
        "    uint64_t n = (len < da) ? len : da;\n"
        "    n = (n < sa) ? n : sa;\n"
        "    uint8_t *dp = dst.ptr + dst_off;\n"
        "    const uint8_t *sp = src.ptr + src_off;\n"
        "    uint64_t i = UINT64_C(0);\n"
        "    if ((uintptr_t)dp < (uintptr_t)sp || ((uintptr_t)dp - (uintptr_t)sp) >= (uintptr_t)8) {\n"
        "        for (; i + UINT64_C(8) <= n; i += UINT64_C(8)) {\n"
        "            uint64_t w = (uint64_t)sp[i] | ((uint64_t)sp[i + 1] << UINT64_C(8)) | ((uint64_t)sp[i + 2] << UINT64_C(16)) | ((uint64_t)sp[i + 3] << UINT64_C(24)) | ((uint64_t)sp[i + 4] << UINT64_C(32)) | ((uint64_t)sp[i + 5] << UINT64_C(40)) | ((uint64_t)sp[i + 6] << UINT64_C(48)) | ((uint64_t)sp[i + 7] << UINT64_C(56));\n"
        "            dp[i] = (uint8_t)w; dp[i + 1] = (uint8_t)(w >> UINT64_C(8)); dp[i + 2] = (uint8_t)(w >> UINT64_C(16)); dp[i + 3] = (uint8_t)(w >> UINT64_C(24));\n"
        "            dp[i + 4] = (uint8_t)(w >> UINT64_C(32)); dp[i + 5] = (uint8_t)(w >> UINT64_C(40)); dp[i + 6] = (uint8_t)(w >> UINT64_C(48)); dp[i + 7] = (uint8_t)(w >> UINT64_C(56));\n"
        "        }\n"
        "    }\n"
        "    for (; i < n; ++i) { dp[i] = sp[i]; }\n"
        "    return n;\n"
        "}\n"
        "static inline uint64_t seed_slice_load_u32_le_unchecked(seed_slice_u8_t src, uint64_t off) {\n"
        "    const uint8_t *p = src.ptr + off;\n"
        "    return (uint64_t)p[0] | ((uint64_t)p[1] << UINT64_C(8)) | ((uint64_t)p[2] << UINT64_C(16)) | ((uint64_t)p[3] << UINT64_C(24));\n"
        "}\n"
        "static inline uint64_t seed_slice_load_u32_le(seed_slice_u8_t src, uint64_t off) {\n"
        "    if (off > src.len || (src.len - off) < UINT64_C(4)) { return UINT64_C(0); }\n"
        "    return seed_slice_load_u32_le_unchecked(src, off);\n"
        "}\n"
        "static inline uint64_t seed_slice_load_u64_le_unchecked(seed_slice_u8_t src, uint64_t off) {\n"
        "    const uint8_t *p = src.ptr + off;\n"
        "    return (uint64_t)p[0] | ((uint64_t)p[1] << UINT64_C(8)) | ((uint64_t)p[2] << UINT64_C(16)) | ((uint64_t)p[3] << UINT64_C(24)) | ((uint64_t)p[4] << UINT64_C(32)) | ((uint64_t)p[5] << UINT64_C(40)) | ((uint64_t)p[6] << UINT64_C(48)) | ((uint64_t)p[7] << UINT64_C(56));\n"
        "}\n"
        "static inline uint64_t seed_slice_load_u64_le(seed_slice_u8_t src, uint64_t off) {\n"
        "    if (off > src.len || (src.len - off) < UINT64_C(8)) { return UINT64_C(0); }\n"
        "    return seed_slice_load_u64_le_unchecked(src, off);\n"
        "}\n"
        "static inline uint64_t seed_slice_store_u32_le_unchecked(seed_slice_u8_t dst, uint64_t off, uint64_t val) {\n"
        "    uint8_t *p = dst.ptr + off;\n"
        "    p[0] = (uint8_t)(val & UINT64_C(0xFF));\n"
        "    p[1] = (uint8_t)((val >> UINT64_C(8)) & UINT64_C(0xFF));\n"
        "    p[2] = (uint8_t)((val >> UINT64_C(16)) & UINT64_C(0xFF));\n"
        "    p[3] = (uint8_t)((val >> UINT64_C(24)) & UINT64_C(0xFF));\n"
        "    return UINT64_C(4);\n"
        "}\n"
        "static inline uint64_t seed_slice_store_u32_le(seed_slice_u8_t dst, uint64_t off, uint64_t val) {\n"
        "    if (off > dst.len || (dst.len - off) < UINT64_C(4)) { return UINT64_C(0); }\n"
        "    return seed_slice_store_u32_le_unchecked(dst, off, val);\n"
        "}\n"
        "static inline uint64_t seed_slice_store_u64_le_unchecked(seed_slice_u8_t dst, uint64_t off, uint64_t val) {\n"
        "    uint8_t *p = dst.ptr + off;\n"
        "    p[0] = (uint8_t)(val & UINT64_C(0xFF));\n"
        "    p[1] = (uint8_t)((val >> UINT64_C(8)) & UINT64_C(0xFF));\n"
        "    p[2] = (uint8_t)((val >> UINT64_C(16)) & UINT64_C(0xFF));\n"
        "    p[3] = (uint8_t)((val >> UINT64_C(24)) & UINT64_C(0xFF));\n"
        "    p[4] = (uint8_t)((val >> UINT64_C(32)) & UINT64_C(0xFF));\n"
        "    p[5] = (uint8_t)((val >> UINT64_C(40)) & UINT64_C(0xFF));\n"
        "    p[6] = (uint8_t)((val >> UINT64_C(48)) & UINT64_C(0xFF));\n"
        "    p[7] = (uint8_t)((val >> UINT64_C(56)) & UINT64_C(0xFF));\n"
        "    return UINT64_C(8);\n"
        "}\n"
        "static inline uint64_t seed_slice_store_u64_le(seed_slice_u8_t dst, uint64_t off, uint64_t val) {\n"
        "    if (off > dst.len || (dst.len - off) < UINT64_C(8)) { return UINT64_C(0); }\n"
        "    return seed_slice_store_u64_le_unchecked(dst, off, val);\n"
        "}\n\n"
        "#ifdef SEED_ENABLE_HOST_IO\n"
        "#include <stdio.h>\n"
        "static uint8_t seed_host_ws_mem[4194304];\n"
        "static inline seed_slice_u8_t seed_fn_host_workspace(void) {\n"
        "    seed_slice_u8_t s; s.ptr = seed_host_ws_mem; s.len = UINT64_C(4194304); return s;\n"
        "}\n"
        "static inline uint64_t seed_fn_host_stdin_read(seed_slice_u8_t dst) {\n"
        "    if (dst.len == UINT64_C(0)) { return UINT64_C(0); }\n"
        "    return (uint64_t)fread(dst.ptr, 1U, (size_t)dst.len, stdin);\n"
        "}\n"
        "static inline uint64_t seed_fn_host_stdout_write(seed_slice_u8_t src) {\n"
        "    if (src.len == UINT64_C(0)) { return UINT64_C(0); }\n"
        "    return (uint64_t)fwrite(src.ptr, 1U, (size_t)src.len, stdout);\n"
        "}\n"
        "#endif /* SEED_ENABLE_HOST_IO */\n\n"
        "#endif /* SEED_GEN_RING0_HELPERS_H */\n\n");

    if (unit_uses_r4(u)) {
        emit_r4_helpers_c(out, ring0_strict);
    }

    seed_buf_puts(out, "#ifndef SEED_GEN_");
    seed_buf_puts(out, u->ns_name);
    seed_buf_puts(out, "_H\n#define SEED_GEN_");
    seed_buf_puts(out, u->ns_name);
    seed_buf_puts(out, "_H\n\n#ifndef SEED_GEN_POD_ABI_HASH\n#define SEED_GEN_POD_ABI_HASH ");
    seed_buf_put_hex64(out, u->pod_abi_hash);
    seed_buf_puts(out, "ULL\n#endif\n\n");

    if (include_pod_abi) {
        for (uint32_t ti = 0U; ti < u->type_count; ++ti) {
            const seed_type_decl_t *td = &u->types[ti];
            if (td->is_alias || td->field_count == 0U) {
                continue;
            }
            char tn[SEED_MAX_IDENT];
            seed_sym_read(u, td->name_sym, tn, sizeof(tn));
            seed_buf_puts(out, "typedef struct {\n");
            for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
                const seed_field_t *f = &td->fields[fi];
                char fn[SEED_MAX_IDENT];
                seed_sym_read(u, f->name_sym, fn, sizeof(fn));
                seed_buf_puts(out, "    ");
                if (f->type_kind == (uint8_t)SEED_TY_VECTOR) {
                    emit_c_type(out, f->elem_kind, f->elem_width);
                    seed_buf_putc(out, ' ');
                    seed_buf_puts(out, fn);
                    seed_buf_putc(out, '[');
                    seed_buf_put_u64(out, (uint64_t)(f->array_len > 0U ? f->array_len : 1U));
                    seed_buf_puts(out, "];\n");
                } else {
                    emit_c_type(out, f->type_kind, f->bit_width);
                    seed_buf_putc(out, ' ');
                    seed_buf_puts(out, fn);
                    seed_buf_puts(out, ";\n");
                }
            }
            seed_buf_puts(out, "} seed_pod_");
            seed_buf_puts(out, tn);
            seed_buf_puts(out, ";\n");
            if (td->is_cell64) {
                seed_buf_puts(out, "_Static_assert(sizeof(seed_pod_");
                seed_buf_puts(out, tn);
                seed_buf_puts(out, ") == 64U, \"cell64 must be 64 bytes\");\n\n");
            } else {
                seed_buf_puts(out, "_Static_assert(sizeof(seed_pod_");
                seed_buf_puts(out, tn);
                seed_buf_puts(out, ") == ");
                seed_buf_put_u64(out, (uint64_t)td->byte_size);
                seed_buf_puts(out, "U, \"POD exact size mismatch\");\n\n");
            }
        }
    }

    g_c_in_test = false;
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        const seed_fn_decl_t *fn = &u->fns[fi];
        if (fn->is_test || fn->is_prop || (fn->effect_mask & SEED_EFF_GPU) != 0U) {
            continue;
        }
        bool is_host_io = (fn->effect_mask & SEED_EFF_HOST_IO) != 0U;
        if (is_host_io) seed_buf_puts(out, "#ifdef SEED_ENABLE_HOST_IO\n");
        emit_fn_sig_c(u, fn, out);
        seed_buf_puts(out, ";\n");
        if (is_host_io) seed_buf_puts(out, "#endif /* SEED_ENABLE_HOST_IO */\n");
    }
    seed_buf_putc(out, '\n');

    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        const seed_fn_decl_t *fn = &u->fns[fi];
        if (fn->is_test || fn->is_prop) {
            continue;
        }
        for (uint32_t li = 0U; li < 64U; ++li) {
            g_c_local_struct[li] = UINT32_C(0xFFFFFFFF);
            g_c_local_slice_elem[li] = 0U;
            g_c_local_arena_cap[li] = 0U;
            g_c_local_is_r4[li] = 0U;
        }
        char fname[SEED_MAX_IDENT];
        seed_sym_read(u, fn->name_sym, fname, sizeof(fname));
        if ((fn->effect_mask & SEED_EFF_GPU) != 0U) {
            seed_buf_puts(out, "/* GPU kernel seed_fn_");
            seed_buf_puts(out, fname);
            seed_buf_puts(out, " emitted via `seed emit-wgsl` */\n\n");
            continue;
        }
        bool is_host_io = (fn->effect_mask & SEED_EFF_HOST_IO) != 0U;
        if (is_host_io) {
            seed_buf_puts(out, "#ifdef SEED_ENABLE_HOST_IO\n");
        }
        emit_fn_sig_c(u, fn, out);
        seed_buf_puts(out, " {\n    uint64_t seed_sink = UINT64_C(0);\n    (void)seed_sink;\n");
        for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
            char pn[SEED_MAX_IDENT];
            seed_sym_read(u, fn->params[pi].name_sym, pn, sizeof(pn));
            bool is_strat_scale_param = (fn->scale_stratified != 0U &&
                                         (fn->effect_mask & SEED_EFF_SCALE) == 0U &&
                                         fn->scale_param_idx < fn->param_count &&
                                         pi == (uint32_t)fn->scale_param_idx);
            if (pn[0] == '_' || is_strat_scale_param) {
                seed_buf_puts(out, "    (void)");
                seed_buf_puts(out, pn);
                seed_buf_puts(out, ";\n");
            }
        }
        g_c_fn_is_secret = fn_uses_secret_c(u, fn);
        g_c_secret_local_cnt = 0U;
        emit_stmt_c(u, fn, fn->body_root, out, 0U, true);
        g_c_fn_is_secret = false;
        g_c_secret_local_cnt = 0U;
        seed_buf_puts(out, "}\n");
        if (is_host_io) {
            seed_buf_puts(out, "#endif /* SEED_ENABLE_HOST_IO */\n");
        }
        seed_buf_putc(out, '\n');
    }

    seed_buf_puts(out, "#endif /* SEED_GEN_");
    seed_buf_puts(out, u->ns_name);
    seed_buf_puts(out, "_H */\n");
    g_c_ring0_strict = prev_strict;
    return !out->overflow;
}

bool seed_emit_c17(const seed_unit_t *u, seed_buf_t *out, bool include_pod_abi) {
    return seed_emit_c17_ex(u, out, include_pod_abi, false);
}

bool seed_emit_c17_test_runner(const seed_unit_t *u, seed_buf_t *out) {
    if (!u || !out) {
        return false;
    }
    seed_buf_puts(out, "#include <stdio.h>\n\n");
    if (!seed_emit_c17(u, out, true)) {
        return false;
    }
    seed_buf_puts(out,
        "\n/* --- Seed v0.6 Built-in Test & Property Harness --- */\n"
        "static uint64_t seed_test_passed = UINT64_C(0);\n"
        "static uint64_t seed_test_failed = UINT64_C(0);\n"
        "static uint64_t seed_test_cur_fail = UINT64_C(0);\n"
        "static const char *seed_test_cur_name = \"\";\n\n"
        "static void seed_assert_eq64(uint64_t a, uint64_t b, uint64_t line) {\n"
        "    if (a != b) {\n"
        "        seed_test_cur_fail++;\n"
        "        fprintf(stderr, \"ASSERT_EQ_FAIL %s:%llu got=%llu expected=%llu\\n\",\n"
        "                seed_test_cur_name, (unsigned long long)line,\n"
        "                (unsigned long long)a, (unsigned long long)b);\n"
        "    }\n"
        "}\n\n"
        "static uint64_t seed_prop_rng(uint64_t *s) {\n"
        "    *s = *s + UINT64_C(0x9E3779B97F4A7C15);\n"
        "    uint64_t z = *s;\n"
        "    z = (z ^ (z >> UINT64_C(30))) * UINT64_C(0xBF58476D1CE4E5B9);\n"
        "    z = (z ^ (z >> UINT64_C(27))) * UINT64_C(0x94D049BB133111EB);\n"
        "    return z ^ (z >> UINT64_C(31));\n"
        "}\n\n");

    g_c_in_test = true;
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        const seed_fn_decl_t *fn = &u->fns[fi];
        if (!fn->is_test && !fn->is_prop) {
            continue;
        }
        for (uint32_t li = 0U; li < 64U; ++li) {
            g_c_local_struct[li] = UINT32_C(0xFFFFFFFF);
            g_c_local_slice_elem[li] = 0U;
            g_c_local_arena_cap[li] = 0U;
            g_c_local_is_r4[li] = 0U;
        }
        seed_buf_puts(out, "static void seed_test_fn_");
        seed_buf_put_u64(out, (uint64_t)fi);
        seed_buf_putc(out, '(');
        if (fn->param_count == 0U) {
            seed_buf_puts(out, "void");
        } else {
            for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
                if (pi > 0U) seed_buf_puts(out, ", ");
                char pn[SEED_MAX_IDENT];
                seed_sym_read(u, fn->params[pi].name_sym, pn, sizeof(pn));
                seed_buf_puts(out, param_is_r4(u, fn, pi) ? "seed_r4_t " : "uint64_t ");
                seed_buf_puts(out, pn);
            }
        }
        seed_buf_puts(out, ") {\n    uint64_t seed_sink = UINT64_C(0);\n    (void)seed_sink;\n");
        emit_stmt_c(u, fn, fn->body_root, out, 0U, false);
        seed_buf_puts(out, "}\n\n");
    }
    g_c_in_test = false;

    seed_buf_puts(out,
        "int main(void) {\n"
        "    static const uint64_t kEdges[8] = {0U, 1U, 2U, 7U, 16U, 42U, 255U, 1000U};\n"
        "    uint64_t rng = UINT64_C(0x5EED0600CAFEBABE);\n"
        "    (void)kEdges; (void)rng;\n");

    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        const seed_fn_decl_t *fn = &u->fns[fi];
        if (!fn->is_test && !fn->is_prop) {
            continue;
        }
        char dname[SEED_MAX_IDENT];
        seed_sym_read(u, fn->recv_sym, dname, sizeof(dname));
        seed_buf_puts(out, "    seed_test_cur_fail = UINT64_C(0);\n"
                           "    seed_test_cur_name = \"");
        seed_buf_puts(out, dname[0] ? dname : "unnamed");
        seed_buf_puts(out, "\";\n");
        if (fn->is_test) {
            seed_buf_puts(out, "    seed_test_fn_");
            seed_buf_put_u64(out, (uint64_t)fi);
            seed_buf_puts(out, "();\n");
        } else {
            seed_buf_puts(out, "    for (uint64_t iter = UINT64_C(0); iter < UINT64_C(64); ++iter) {\n"
                               "        seed_test_fn_");
            seed_buf_put_u64(out, (uint64_t)fi);
            seed_buf_putc(out, '(');
            for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
                if (pi > 0U) seed_buf_puts(out, ", ");
                uint8_t pty = SEED_TY_U64;
                if (fn->params[pi].slot_idx < u->slot_count) {
                    pty = u->slots[fn->params[pi].slot_idx].type_kind;
                }
                if (pty == (uint8_t)SEED_TY_R4) {
                    seed_buf_puts(out, "seed_r4_pack(seed_prop_rng(&rng), seed_prop_rng(&rng), seed_prop_rng(&rng), seed_prop_rng(&rng))");
                } else if (pty == (uint8_t)SEED_TY_BOOL) {
                    seed_buf_puts(out, "(seed_prop_rng(&rng) & UINT64_C(1))");
                } else if (pty == (uint8_t)SEED_TY_U8 || pty == (uint8_t)SEED_TY_I8) {
                    seed_buf_puts(out, "(iter < 8U ? kEdges[iter] & UINT64_C(0xFF) : (seed_prop_rng(&rng) & UINT64_C(0xFF)))");
                } else if (pty == (uint8_t)SEED_TY_U16 || pty == (uint8_t)SEED_TY_I16) {
                    seed_buf_puts(out, "(iter < 8U ? kEdges[iter] : (seed_prop_rng(&rng) & UINT64_C(0xFFFF)))");
                } else if (pty == (uint8_t)SEED_TY_U32 || pty == (uint8_t)SEED_TY_I32) {
                    seed_buf_puts(out, "(iter < 8U ? kEdges[iter] : (seed_prop_rng(&rng) & UINT64_C(0xFFFFFF)))");
                } else if (pty == (uint8_t)SEED_TY_I64 || pty == (uint8_t)SEED_TY_SCALED) {
                    seed_buf_puts(out, "(iter < 8U ? kEdges[iter] : (seed_prop_rng(&rng) & UINT64_C(0xFFFFFF)))");
                } else {
                    seed_buf_puts(out, "(iter < 8U ? kEdges[iter] : seed_prop_rng(&rng))");
                }
            }
            seed_buf_puts(out, ");\n    }\n");
        }
        seed_buf_puts(out,
            "    if (seed_test_cur_fail == UINT64_C(0)) { seed_test_passed++; }\n"
            "    else { seed_test_failed++; }\n");
    }

    seed_buf_puts(out,
        "    if (seed_test_failed == UINT64_C(0)) {\n"
        "        printf(\"TEST_PASS passed=%llu failed=0\\n\", (unsigned long long)seed_test_passed);\n"
        "        return 0;\n"
        "    }\n"
        "    printf(\"TEST_FAIL passed=%llu failed=%llu\\n\",\n"
        "           (unsigned long long)seed_test_passed,\n"
        "           (unsigned long long)seed_test_failed);\n"
        "    return 1;\n"
        "}\n");
    return !out->overflow;
}

bool seed_emit_pod_js(const seed_unit_t *u, seed_buf_t *out) {
    if (!u || !out) {
        return false;
    }
    seed_buf_puts(out, "// Auto-generated by Seed Compiler v1.0.0 (zero-dep DataView POD ABI)\n");
    seed_buf_puts(out, "export const POD_ABI_HASH = ");
    seed_buf_put_hex64(out, u->pod_abi_hash);
    seed_buf_puts(out, "n;\n\n");
    for (uint32_t ti = 0U; ti < u->type_count; ++ti) {
        const seed_type_decl_t *td = &u->types[ti];
        if (td->is_alias || td->field_count == 0U) {
            continue;
        }
        char tn[SEED_MAX_IDENT];
        seed_sym_read(u, td->name_sym, tn, sizeof(tn));
        seed_buf_puts(out, "export const ");
        seed_buf_puts(out, tn);
        seed_buf_puts(out, "_SIZE = ");
        seed_buf_put_u64(out, (uint64_t)td->byte_size);
        seed_buf_puts(out, ";\nexport function read_");
        seed_buf_puts(out, tn);
        seed_buf_puts(out, "(buf, off = 0) {\n  const dv = new DataView(buf, off, ");
        seed_buf_put_u64(out, (uint64_t)td->byte_size);
        seed_buf_puts(out, ");\n  return {\n");
        for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
            const seed_field_t *f = &td->fields[fi];
            char fn[SEED_MAX_IDENT];
            seed_sym_read(u, f->name_sym, fn, sizeof(fn));
            if (f->type_kind == (uint8_t)SEED_TY_VECTOR) {
                continue;
            }
            seed_buf_puts(out, "    ");
            seed_buf_puts(out, fn);
            seed_buf_puts(out, ": dv.get");
            if (f->byte_size == 1U) seed_buf_puts(out, "Uint8(");
            else if (f->byte_size == 2U) seed_buf_puts(out, "Uint16(");
            else if (f->byte_size == 4U) seed_buf_puts(out, "Uint32(");
            else seed_buf_puts(out, "BigInt64(");
            seed_buf_put_u64(out, (uint64_t)f->byte_offset);
            seed_buf_puts(out, f->byte_size > 1U ? ", true),\n" : "),\n");
        }
        seed_buf_puts(out, "  };\n}\n\n");
    }
    return !out->overflow;
}
