/* SPDX-License-Identifier: MIT */
#include "seed_common.h"

/* ============================================================================
 * SEED_EMIT_WASM — Direct WebAssembly 1.0 Binary Emitter v1.0 (No wasm-ld!)
 * ============================================================================
 * Guarantees by construction:
 *   - 0 imports, 0 floats, 0 SIMD, 0 hardware division, 0 call_indirect,
 *     0 memory.grow
 *   - 0 SymTable / source path bytes emitted (auditor wasm --ring0 --no-path-leaks)
 *   - Pure scalar modules (!need_slice && !need_struct): 0 globals, pages=1/4
 *   - Slice/Arena/Struct modules: 3-region 256 KiB (4-page) linear memory:
 *       [0x00000 .. 0x30000) (192 KiB): host-managed Slice<T> buffers
 *       [0x30000 .. 0x3C000) ( 48 KiB): mutable i64 global 0 ($sp) Arena stack
 *       [0x3C000 .. 0x40000) ( 16 KiB): mutable i64 global 1 ($rp) Struct ring
 * ============================================================================ */

#define WASM_MEM_BYTES   UINT32_C(262144) /* 0x40000 = 4 pages */
#define WASM_ARENA_BASE  UINT32_C(196608) /* 0x30000 */
#define WASM_ARENA_END   UINT32_C(245760) /* 0x3C000 */
#define WASM_ARENA_MAX   UINT32_C(49152)  /* 0x0C000 = 48 KiB */
#define WASM_RING_BASE   UINT32_C(245760) /* 0x3C000 */
#define WASM_RING_END    UINT32_C(262144) /* 0x40000 */
#define WASM_RING_MAX    UINT32_C(16384)  /* 0x04000 = 16 KiB */

static bool wb_put(uint8_t *buf, size_t cap, size_t *pos, uint8_t b) {
    if (*pos >= cap) {
        return false;
    }
    buf[(*pos)++] = b;
    return true;
}

static bool wb_uleb(uint8_t *buf, size_t cap, size_t *pos, uint64_t v) {
    do {
        uint8_t b = (uint8_t)(v & UINT64_C(0x7F));
        v >>= 7U;
        if (v != UINT64_C(0)) {
            b |= UINT8_C(0x80);
        }
        if (!wb_put(buf, cap, pos, b)) {
            return false;
        }
    } while (v != UINT64_C(0));
    return true;
}

static bool wb_sleb(uint8_t *buf, size_t cap, size_t *pos, int64_t v) {
    bool more = true;
    while (more) {
        uint8_t b = (uint8_t)((uint64_t)v & UINT64_C(0x7F));
        uint64_t sign = (uint64_t)v >> 63U;
        uint64_t fill = (sign != 0U) ? (UINT64_C(0x7F) << 57U) : UINT64_C(0);
        v = (int64_t)(((uint64_t)v >> 7U) | fill);
        if ((v == 0 && (b & 0x40U) == 0U) || (v == -1 && (b & 0x40U) != 0U)) {
            more = false;
        } else {
            b |= 0x80U;
        }
        if (!wb_put(buf, cap, pos, b)) {
            return false;
        }
    }
    return true;
}

static bool wb_section(uint8_t *out, size_t cap, size_t *pos, uint8_t id, const uint8_t *payload,
                       size_t plen) {
    if (!wb_put(out, cap, pos, id) || !wb_uleb(out, cap, pos, (uint64_t)plen)) {
        return false;
    }
    if (*pos + plen > cap) {
        return false;
    }
    seed_memcpy_s(out + *pos, payload, plen);
    *pos += plen;
    return true;
}

typedef struct {
    bool need_sym_shr;
    bool need_mul_shr;
    bool need_add_sat;
    bool need_sub_sat;
    bool need_slice;
    bool need_struct;
    uint32_t sym_shr_idx;
    uint32_t mul_shr_idx;
    uint32_t add_sat_idx;
    uint32_t sub_sat_idx;
    uint32_t subslice_idx;
    uint32_t slice_get_idx;
    uint32_t slice_set_idx;
    uint32_t arena_alloc_idx;
    uint32_t slice_copy_idx;
    uint32_t slice_load_u32_idx;
    uint32_t slice_load_u64_idx;
    uint32_t slice_store_u32_idx;
    uint32_t slice_store_u64_idx;
    uint32_t struct_alloc_idx;
    uint32_t field_load_idx;
    uint32_t field_store_idx;
    uint32_t cur_st_tmp;
    uint32_t cur_val_tmp;
    uint32_t mem_pages;
    uint32_t mem_bytes;
    uint32_t arena_base;
    uint32_t arena_end;
    uint32_t ring_base;
    uint32_t ring_end;
} wasm_ctx_t;

static uint8_t g_wasm_local_shift[64];
static uint32_t g_wasm_local_struct[64];
static int32_t g_wasm_fn_map[SEED_MAX_FNS];
static uint8_t g_wasm_body[32768];
static uint8_t g_wasm_code[131072];

static uint8_t wasm_elem_shift(uint8_t et) {
    if (et == (uint8_t)SEED_TY_U32 || et == (uint8_t)SEED_TY_I32) return 2U;
    if (et == (uint8_t)SEED_TY_U64 || et == (uint8_t)SEED_TY_I64) return 3U;
    return 0U;
}

static uint32_t wasm_find_type_idx_by_sym(const seed_unit_t *u, uint32_t sym) {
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

static int32_t wasm_find_fn_unit_idx(const seed_unit_t *u, uint32_t sym) {
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, sym, target, sizeof(target));
    for (uint32_t i = 0U; i < u->fn_count; ++i) {
        if (g_wasm_fn_map[i] < 0) continue;
        char fn[SEED_MAX_IDENT];
        seed_sym_read(u, u->fns[i].name_sym, fn, sizeof(fn));
        if (seed_streq(fn, target)) {
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t wasm_find_fn(const seed_unit_t *u, uint32_t sym) {
    int32_t ui = wasm_find_fn_unit_idx(u, sym);
    return (ui >= 0) ? g_wasm_fn_map[ui] : -1;
}

static uint8_t wasm_expr_slice_shift(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                     uint32_t node, uint32_t depth) {
    if (!u || !fn || node == 0U || node >= u->skel_count || depth > 64U) return 0U;
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_NOP) return wasm_expr_slice_shift(u, fn, n->a, depth + 1U);
    if (n->op == SEED_OP_BVAR && n->a < 64U) return g_wasm_local_shift[n->a];
    if (n->op == SEED_OP_SLICE_SUB || n->op == SEED_OP_SLICE_FROM) {
        return wasm_expr_slice_shift(u, fn, n->a, depth + 1U);
    }
    return 0U;
}

static uint32_t wasm_expr_struct_idx(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                     uint32_t node, uint32_t depth) {
    if (!u || !fn || node == 0U || node >= u->skel_count || depth > 128U) {
        return UINT32_C(0xFFFFFFFF);
    }
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_STRUCT_LIT) {
        if ((n->flags & 1U) != 0U && n->slot_idx < u->type_count &&
            !u->types[n->slot_idx].is_alias) {
            return n->slot_idx;
        }
        return wasm_find_type_idx_by_sym(u, n->a);
    }
    if (n->op == SEED_OP_BVAR && n->a < 64U) {
        return g_wasm_local_struct[n->a];
    }
    if (n->op == SEED_OP_CALL) {
        int32_t ui = wasm_find_fn_unit_idx(u, n->a);
        if (ui >= 0) {
            return seed_fn_ret_struct_idx(u, &u->fns[ui]);
        }
        return UINT32_C(0xFFFFFFFF);
    }
    if (n->op == SEED_OP_IF) {
        uint32_t t = wasm_expr_struct_idx(u, fn, n->b, depth + 1U);
        if (t != UINT32_C(0xFFFFFFFF)) return t;
        return wasm_expr_struct_idx(u, fn, n->c & 0xFFFFU, depth + 1U);
    }
    if (n->op == SEED_OP_MATCH) {
        uint32_t cur = n->b;
        uint32_t guard = 0U;
        while (cur > 0U && cur < u->skel_count && guard < 64U) {
            const seed_skel_node_t *arm = &u->skel[cur];
            if (arm->op != SEED_OP_MATCH_ARM) break;
            uint32_t t = wasm_expr_struct_idx(u, fn, arm->b, depth + 1U);
            if (t != UINT32_C(0xFFFFFFFF)) return t;
            cur = arm->c;
            guard++;
        }
        return UINT32_C(0xFFFFFFFF);
    }
    if (n->op == SEED_OP_BLOCK) return wasm_expr_struct_idx(u, fn, n->b, depth + 1U);
    if (n->op == SEED_OP_NOP) return wasm_expr_struct_idx(u, fn, n->a, depth + 1U);
    if (n->op == SEED_OP_PROVIDE_SCOPE) return wasm_expr_struct_idx(u, fn, n->c, depth + 1U);
    return UINT32_C(0xFFFFFFFF);
}

static bool wasm_lookup_field(const seed_unit_t *u, uint32_t st_idx, uint32_t fsym,
                              uint32_t *out_off, uint32_t *out_sz) {
    if (!u || st_idx >= u->type_count) return false;
    const seed_type_decl_t *td = &u->types[st_idx];
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, fsym, target, sizeof(target));
    for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
        char dfn[SEED_MAX_IDENT];
        seed_sym_read(u, td->fields[fi].name_sym, dfn, sizeof(dfn));
        if (seed_streq(dfn, target)) {
            *out_off = td->fields[fi].byte_offset;
            *out_sz = td->fields[fi].byte_size;
            return true;
        }
    }
    return false;
}

static bool wasm_node_is_slice_or_arena(const seed_unit_t *u, uint32_t node) {
    if (!u || node == 0U || node >= u->skel_count) return false;
    const seed_skel_node_t *n = &u->skel[node];
    return n->op == SEED_OP_SLICE_LEN || n->op == SEED_OP_SLICE_SUB ||
           n->op == SEED_OP_SLICE_FROM || n->op == SEED_OP_INDEX_GET ||
           n->op == SEED_OP_INDEX_SET || n->op == SEED_OP_SLICE_COPY ||
           n->op == SEED_OP_SLICE_LOAD_U32 || n->op == SEED_OP_SLICE_LOAD_U64 ||
           n->op == SEED_OP_SLICE_STORE_U32 || n->op == SEED_OP_SLICE_STORE_U64;
}

static void scan_wasm_node(const seed_unit_t *u, uint32_t node, uint32_t depth,
                           wasm_ctx_t *ctx, uint32_t *max_local,
                           bool *fn_has_arena, bool *fn_has_struct_lit) {
    if (!u || node == 0U || node >= u->skel_count || depth > 256U) {
        return;
    }
    uint32_t cur = node;
    while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK) {
        scan_wasm_node(u, u->skel[cur].b, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        cur = u->skel[cur].a;
    }
    if (cur == 0U || cur >= u->skel_count) return;
    const seed_skel_node_t *n = &u->skel[cur];
    if (n->op == SEED_OP_SYM_SHR) ctx->need_sym_shr = true;
    else if (n->op == SEED_OP_MUL_SHR) ctx->need_mul_shr = true;
    else if (n->op == SEED_OP_ADD_SAT) ctx->need_add_sat = true;
    else if (n->op == SEED_OP_SUB_SAT) ctx->need_sub_sat = true;
    else if (wasm_node_is_slice_or_arena(u, cur)) ctx->need_slice = true;
    else if (n->op == SEED_OP_STRUCT_LIT) {
        ctx->need_struct = true;
        *fn_has_struct_lit = true;
        scan_wasm_node(u, n->b, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        return;
    } else if (n->op == SEED_OP_FIELD_GET) {
        ctx->need_struct = true;
        scan_wasm_node(u, n->a, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        return;
    } else if (n->op == SEED_OP_FIELD_SET) {
        ctx->need_struct = true;
        scan_wasm_node(u, n->a, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        scan_wasm_node(u, n->c, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        return;
    } else if (n->op == SEED_OP_BVAR || n->op == SEED_OP_LET) {
        if (n->a + 1U > *max_local) *max_local = n->a + 1U;
        if (n->op == SEED_OP_LET && n->slot_idx > 0U && n->slot_idx < u->slot_count) {
            uint8_t tk = u->slots[n->slot_idx].type_kind;
            if (tk == (uint8_t)SEED_TY_SLICE) {
                ctx->need_slice = true;
            } else if (tk == (uint8_t)SEED_TY_ARENA) {
                ctx->need_slice = true;
                *fn_has_arena = true;
            } else if (tk == (uint8_t)SEED_TY_STRUCT || tk == (uint8_t)SEED_TY_CELL64) {
                ctx->need_struct = true;
            }
        }
    } else if (n->op == SEED_OP_STEP) {
        uint32_t lv = n->c & 0xFFFFU;
        if (lv + 1U > *max_local) *max_local = lv + 1U;
        if ((n->flags & 1U) != 0U && n->slot_idx > 0U) {
            scan_wasm_node(u, n->slot_idx, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        }
    }

    if (n->op == SEED_OP_CONST || n->op == SEED_OP_BOOL || n->op == SEED_OP_BVAR ||
        n->op == SEED_OP_FN_REF || n->op == SEED_OP_BARRIER || n->op == SEED_OP_ENTROPY) {
        return;
    }
    if (n->op == SEED_OP_MATCH) {
        scan_wasm_node(u, n->a, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        scan_wasm_node(u, n->b, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        return;
    }
    if (n->op == SEED_OP_MATCH_ARM) {
        if ((n->flags & 8U) != 0U) {
            scan_wasm_node(u, n->a, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        }
        scan_wasm_node(u, n->b, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        scan_wasm_node(u, n->c, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        return;
    }
    if (n->op == SEED_OP_PROVIDE_SCOPE) {
        scan_wasm_node(u, n->b, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        scan_wasm_node(u, n->c, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        return;
    }
    if (n->op == SEED_OP_CALL) {
        scan_wasm_node(u, n->b, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        return;
    }
    if (n->op == SEED_OP_ARG) {
        scan_wasm_node(u, n->a, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        scan_wasm_node(u, n->b, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        return;
    }
    if (n->op == SEED_OP_ARRAY_LIT) {
        scan_wasm_node(u, n->a, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        return;
    }
    if (n->op == SEED_OP_IF) {
        scan_wasm_node(u, n->a, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        scan_wasm_node(u, n->b, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        scan_wasm_node(u, n->c & 0xFFFFU, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        return;
    }
    if (n->op == SEED_OP_MUL_SHR || n->op == SEED_OP_SELECT ||
        n->op == SEED_OP_SLICE_SUB || n->op == SEED_OP_INDEX_SET ||
        n->op == SEED_OP_SLICE_STORE_U32 || n->op == SEED_OP_SLICE_STORE_U64) {
        scan_wasm_node(u, n->a, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        scan_wasm_node(u, n->b, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        scan_wasm_node(u, n->c, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        return;
    }
    if (n->op == SEED_OP_SLICE_COPY) {
        ctx->need_slice = true;
        scan_wasm_node(u, n->a, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        scan_wasm_node(u, n->b, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        return;
    }
    if (n->op == SEED_OP_SLICE_LOAD_U32 || n->op == SEED_OP_SLICE_LOAD_U64) {
        ctx->need_slice = true;
        scan_wasm_node(u, n->a, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        scan_wasm_node(u, n->b, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        return;
    }
    if (n->op == SEED_OP_NOP || n->op == SEED_OP_NEG || n->op == SEED_OP_BNOT ||
        n->op == SEED_OP_LNOT || n->op == SEED_OP_CLZ || n->op == SEED_OP_CTZ ||
        n->op == SEED_OP_POPCNT || n->op == SEED_OP_RESCALE || n->op == SEED_OP_SLICE_LEN ||
        n->op == SEED_OP_LIFT3_FWD || n->op == SEED_OP_LIFT3_INV ||
        n->op == SEED_OP_FWHT_STEP) {
        scan_wasm_node(u, n->a, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        return;
    }
    if (n->op == SEED_OP_LET || n->op == SEED_OP_STEP || n->op == SEED_OP_SUPERPOS_UNIFORM) {
        scan_wasm_node(u, n->b, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
        return;
    }
    scan_wasm_node(u, n->a, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
    scan_wasm_node(u, n->b, depth + 1U, ctx, max_local, fn_has_arena, fn_has_struct_lit);
}

static bool wasm_fn_eligible(const seed_unit_t *u, const seed_fn_decl_t *fn) {
    if (fn->is_test || fn->is_prop) return false;
    if ((fn->effect_mask & (SEED_EFF_GPU | SEED_EFF_HOST_IO)) != 0U) return false;
    if (fn->ret_slot < u->slot_count) {
        uint8_t rk = u->slots[fn->ret_slot].type_kind;
        if (rk == (uint8_t)SEED_TY_SLICE || rk == (uint8_t)SEED_TY_ARENA) return false;
    }
    return true;
}

static bool wasm_node_has_call_or_struct(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 128U) return false;
    uint32_t cur = node;
    while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK) {
        if (wasm_node_has_call_or_struct(u, u->skel[cur].b, depth + 1U)) return true;
        cur = u->skel[cur].a;
    }
    if (cur == 0U || cur >= u->skel_count) return false;
    const seed_skel_node_t *n = &u->skel[cur];
    if (n->op == SEED_OP_CALL || n->op == SEED_OP_STRUCT_LIT ||
        n->op == SEED_OP_FIELD_SET || n->op == SEED_OP_INDEX_SET ||
        n->op == SEED_OP_SLICE_COPY || n->op == SEED_OP_SLICE_STORE_U32 ||
        n->op == SEED_OP_SLICE_STORE_U64 ||
        n->op == SEED_OP_ASSIGN || n->op == SEED_OP_LET || n->op == SEED_OP_STEP) {
        return true;
    }
    if (n->op == SEED_OP_CONST || n->op == SEED_OP_BOOL || n->op == SEED_OP_BVAR ||
        n->op == SEED_OP_FN_REF || n->op == SEED_OP_BARRIER || n->op == SEED_OP_ENTROPY) {
        return false;
    }
    if (n->op == SEED_OP_IF) {
        return wasm_node_has_call_or_struct(u, n->a, depth + 1U) ||
               wasm_node_has_call_or_struct(u, n->b, depth + 1U) ||
               wasm_node_has_call_or_struct(u, n->c & 0xFFFFU, depth + 1U);
    }
    if (n->op == SEED_OP_MATCH) {
        return wasm_node_has_call_or_struct(u, n->a, depth + 1U) ||
               wasm_node_has_call_or_struct(u, n->b, depth + 1U);
    }
    if (n->op == SEED_OP_MATCH_ARM) {
        return wasm_node_has_call_or_struct(u, n->b, depth + 1U) ||
               wasm_node_has_call_or_struct(u, n->c, depth + 1U);
    }
    if (n->op == SEED_OP_PROVIDE_SCOPE) {
        return wasm_node_has_call_or_struct(u, n->b, depth + 1U) ||
               wasm_node_has_call_or_struct(u, n->c, depth + 1U);
    }
    if (n->op == SEED_OP_FIELD_GET || n->op == SEED_OP_NOP || n->op == SEED_OP_NEG ||
        n->op == SEED_OP_BNOT || n->op == SEED_OP_LNOT || n->op == SEED_OP_CLZ ||
        n->op == SEED_OP_CTZ || n->op == SEED_OP_POPCNT || n->op == SEED_OP_SLICE_LEN) {
        return wasm_node_has_call_or_struct(u, n->a, depth + 1U);
    }
    if (n->op == SEED_OP_MUL_SHR || n->op == SEED_OP_SELECT || n->op == SEED_OP_SLICE_SUB) {
        return wasm_node_has_call_or_struct(u, n->a, depth + 1U) ||
               wasm_node_has_call_or_struct(u, n->b, depth + 1U) ||
               wasm_node_has_call_or_struct(u, n->c, depth + 1U);
    }
    return wasm_node_has_call_or_struct(u, n->a, depth + 1U) ||
           wasm_node_has_call_or_struct(u, n->b, depth + 1U);
}

static bool wasm_stmt_has_side_effect(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 256U) {
        return false;
    }
    uint32_t cur = node;
    while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK) {
        if (wasm_stmt_has_side_effect(u, u->skel[cur].b, depth + 1U)) return true;
        cur = u->skel[cur].a;
    }
    if (cur == 0U || cur >= u->skel_count) return false;
    const seed_skel_node_t *n = &u->skel[cur];
    if (n->op == SEED_OP_ASSIGN || n->op == SEED_OP_INDEX_SET || n->op == SEED_OP_FIELD_SET ||
        n->op == SEED_OP_SLICE_COPY || n->op == SEED_OP_SLICE_STORE_U32 ||
        n->op == SEED_OP_SLICE_STORE_U64 ||
        n->op == SEED_OP_LET || n->op == SEED_OP_STEP) {
        return true;
    }
    if (n->op == SEED_OP_IF) {
        return wasm_stmt_has_side_effect(u, n->b, depth + 1U) ||
               wasm_stmt_has_side_effect(u, n->c & 0xFFFFU, depth + 1U);
    }
    if (n->op == SEED_OP_MATCH) {
        uint32_t arm = n->b;
        uint32_t guard = 0U;
        while (arm > 0U && arm < u->skel_count && guard < 64U) {
            if (u->skel[arm].op != SEED_OP_MATCH_ARM) break;
            if (wasm_stmt_has_side_effect(u, u->skel[arm].b, depth + 1U)) return true;
            arm = u->skel[arm].c;
            guard++;
        }
    }
    return false;
}

static bool emit_stmt_wasm(const seed_unit_t *u, const seed_fn_decl_t *fn, const wasm_ctx_t *ctx,
                           uint32_t node, uint8_t *b, size_t cap, size_t *pos, uint32_t depth,
                           bool is_tail);

static bool emit_match_wasm(const seed_unit_t *u, const seed_fn_decl_t *fn, const wasm_ctx_t *ctx,
                            const seed_skel_node_t *n, uint8_t *b, size_t cap, size_t *pos,
                            uint32_t depth, bool is_tail) {
    uint32_t cur = n->b;
    uint32_t closes = 0U;
    bool ok = true;
    uint8_t blk_ty = is_tail ? 0x7EU : 0x40U;
    while (cur > 0U && cur < u->skel_count && closes < 64U) {
        const seed_skel_node_t *arm = &u->skel[cur];
        if (arm->op != SEED_OP_MATCH_ARM) break;
        if ((arm->flags & 1U) != 0U || arm->c == 0U) {
            ok = ok && emit_stmt_wasm(u, fn, ctx, arm->b, b, cap, pos, depth + 1U, is_tail);
            break;
        }
        ok = ok && emit_stmt_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U, true);
        if ((arm->flags & 2U) != 0U) {
            ok = ok && wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0) &&
                 wb_put(b, cap, pos, 0x52U) &&
                 wb_put(b, cap, pos, 0x41U) && wb_sleb(b, cap, pos, arm->a ? 1 : 0) &&
                 wb_put(b, cap, pos, 0x46U); /* i32.eq */
        } else if ((arm->flags & 4U) != 0U) {
            int64_t nv = -(int64_t)(uint64_t)arm->a;
            ok = ok && wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, nv) &&
                 wb_put(b, cap, pos, 0x51U); /* i64.eq */
        } else if ((arm->flags & 8U) != 0U) {
            ok = ok && emit_stmt_wasm(u, fn, ctx, arm->a, b, cap, pos, depth + 1U, true) &&
                 wb_put(b, cap, pos, 0x51U); /* i64.eq */
        } else {
            ok = ok && wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, (int64_t)arm->a) &&
                 wb_put(b, cap, pos, 0x51U); /* i64.eq */
        }
        ok = ok && wb_put(b, cap, pos, 0x04U) && wb_put(b, cap, pos, blk_ty);
        ok = ok && emit_stmt_wasm(u, fn, ctx, arm->b, b, cap, pos, depth + 1U, is_tail);
        ok = ok && wb_put(b, cap, pos, 0x05U); /* else */
        closes++;
        cur = arm->c;
    }
    for (uint32_t ci = 0U; ci < closes; ++ci) {
        ok = ok && wb_put(b, cap, pos, 0x0BU); /* end */
    }
    return ok;
}

static bool emit_expr_wasm(const seed_unit_t *u, const seed_fn_decl_t *fn, const wasm_ctx_t *ctx,
                           uint32_t node, uint8_t *b, size_t cap, size_t *pos, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 256U) {
        return wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0);
    }
    const seed_skel_node_t *n = &u->skel[node];
    switch ((seed_op_t)n->op) {
    case SEED_OP_NOP:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U);
    case SEED_OP_CONST: {
        int64_t v = (int64_t)((uint64_t)n->a | ((uint64_t)n->b << 32U));
        return wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, v);
    }
    case SEED_OP_BOOL:
        return wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, n->a ? 1 : 0);
    case SEED_OP_BVAR:
        return wb_put(b, cap, pos, 0x20U) && wb_uleb(b, cap, pos, (uint64_t)n->a);
    case SEED_OP_ADD:
    case SEED_OP_ADD_WRAP:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x7CU); /* i64.add */
    case SEED_OP_ADD_SAT:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x10U) && wb_uleb(b, cap, pos, (uint64_t)ctx->add_sat_idx);
    case SEED_OP_SUB:
    case SEED_OP_SUB_WRAP:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x7DU); /* i64.sub */
    case SEED_OP_SUB_SAT:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x10U) && wb_uleb(b, cap, pos, (uint64_t)ctx->sub_sat_idx);
    case SEED_OP_MUL:
    case SEED_OP_MUL_WRAP:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x7EU); /* i64.mul */
    case SEED_OP_BAND:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x83U); /* i64.and */
    case SEED_OP_BOR:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x84U); /* i64.or */
    case SEED_OP_BXOR:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x85U); /* i64.xor */
    case SEED_OP_SHL:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x86U); /* i64.shl */
    case SEED_OP_SHR:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x88U); /* i64.shr_u */
    case SEED_OP_ASHR:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x87U); /* i64.shr_s */
    case SEED_OP_CLZ:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x79U); /* i64.clz */
    case SEED_OP_CTZ:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x7AU); /* i64.ctz */
    case SEED_OP_POPCNT:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x7BU); /* i64.popcnt */
    case SEED_OP_ROTL:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x89U); /* i64.rotl */
    case SEED_OP_ROTR:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x8AU); /* i64.rotr */
    case SEED_OP_SELECT:
        return emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->c, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0) &&
               wb_put(b, cap, pos, 0x52U) && /* i64.ne */
               wb_put(b, cap, pos, 0x1BU);   /* select */
    case SEED_OP_SYM_SHR:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x10U) && wb_uleb(b, cap, pos, (uint64_t)ctx->sym_shr_idx);
    case SEED_OP_MUL_SHR:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->c, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x10U) && wb_uleb(b, cap, pos, (uint64_t)ctx->mul_shr_idx);
    case SEED_OP_CMP_LT:
    case SEED_OP_CMP_LE:
    case SEED_OP_CMP_GT:
    case SEED_OP_CMP_GE:
    case SEED_OP_CMP_EQ:
    case SEED_OP_CMP_NE: {
        bool is_uns = (n->flags & SEED_CMP_UNSIGNED) != 0U;
        uint8_t op = 0x51U; /* i64.eq */
        if (n->op == SEED_OP_CMP_NE) op = 0x52U;
        else if (n->op == SEED_OP_CMP_LT) op = is_uns ? 0x54U : 0x53U; /* lt_u / lt_s */
        else if (n->op == SEED_OP_CMP_GT) op = is_uns ? 0x56U : 0x55U; /* gt_u / gt_s */
        else if (n->op == SEED_OP_CMP_LE) op = is_uns ? 0x58U : 0x57U; /* le_u / le_s */
        else if (n->op == SEED_OP_CMP_GE) op = is_uns ? 0x5AU : 0x59U; /* ge_u / ge_s */
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, op) && wb_put(b, cap, pos, 0xADU); /* i64.extend_i32_u */
    }
    case SEED_OP_LAND:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0) &&
               wb_put(b, cap, pos, 0x52U) && /* i64.ne */
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0) &&
               wb_put(b, cap, pos, 0x52U) && /* i64.ne */
               wb_put(b, cap, pos, 0x71U) && /* i32.and */
               wb_put(b, cap, pos, 0xADU);   /* i64.extend_i32_u */
    case SEED_OP_LOR:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0) &&
               wb_put(b, cap, pos, 0x52U) && /* i64.ne */
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0) &&
               wb_put(b, cap, pos, 0x52U) && /* i64.ne */
               wb_put(b, cap, pos, 0x72U) && /* i32.or */
               wb_put(b, cap, pos, 0xADU);   /* i64.extend_i32_u */
    case SEED_OP_LNOT:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x50U) && /* i64.eqz */
               wb_put(b, cap, pos, 0xADU);   /* i64.extend_i32_u */
    case SEED_OP_NEG:
        return wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0) &&
               emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x7DU);
    case SEED_OP_BNOT:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, -1) &&
               wb_put(b, cap, pos, 0x85U);
    case SEED_OP_SUPERPOS_UNIFORM:
        return emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U);
    case SEED_OP_LIFT3_FWD:
    case SEED_OP_LIFT3_INV:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U);
    case SEED_OP_FWHT_STEP: {
        if (!emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U)) return false;
        uint32_t hs = seed_fwht_half_shift(u, n->b);
        if (hs > 0U) {
            return wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, (int64_t)hs) &&
                   wb_put(b, cap, pos, 0x86U);
        }
        return true;
    }
    case SEED_OP_MUX:
        return emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0) &&
               emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0) &&
               wb_put(b, cap, pos, 0x52U) &&
               wb_put(b, cap, pos, 0x1BU);
    case SEED_OP_IF: {
        uint32_t el = n->c & 0xFFFFU;
        if (wasm_node_has_call_or_struct(u, n->b, 0U) ||
            wasm_node_has_call_or_struct(u, el, 0U)) {
            if (!emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) ||
                !wb_put(b, cap, pos, 0x42U) || !wb_sleb(b, cap, pos, 0) ||
                !wb_put(b, cap, pos, 0x52U) ||
                !wb_put(b, cap, pos, 0x04U) || !wb_put(b, cap, pos, 0x7EU) ||
                !emit_stmt_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U, true) ||
                !wb_put(b, cap, pos, 0x05U) ||
                !emit_stmt_wasm(u, fn, ctx, el, b, cap, pos, depth + 1U, true) ||
                !wb_put(b, cap, pos, 0x0BU)) {
                return false;
            }
            return true;
        }
        return emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, el, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0) &&
               wb_put(b, cap, pos, 0x52U) && /* i64.ne */
               wb_put(b, cap, pos, 0x1BU);   /* select */
    }
    case SEED_OP_MATCH:
        return emit_match_wasm(u, fn, ctx, n, b, cap, pos, depth, true);
    case SEED_OP_STRUCT_LIT: {
        uint32_t st_idx = ((n->flags & 1U) != 0U && n->slot_idx < u->type_count &&
                           !u->types[n->slot_idx].is_alias)
                              ? n->slot_idx
                              : wasm_find_type_idx_by_sym(u, n->a);
        if (st_idx >= u->type_count) {
            return wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0);
        }
        const seed_type_decl_t *td = &u->types[st_idx];
        uint32_t f_off[SEED_MAX_FIELDS];
        uint32_t f_sz[SEED_MAX_FIELDS];
        bool f_valid[SEED_MAX_FIELDS];
        uint32_t fc = 0U;
        uint32_t cur = n->b;
        while (cur > 0U && cur < u->skel_count && fc < n->c && fc < SEED_MAX_FIELDS) {
            const seed_skel_node_t *arg = &u->skel[cur];
            if (arg->op != SEED_OP_ARG) break;
            f_off[fc] = 0U;
            f_sz[fc] = 8U;
            f_valid[fc] = wasm_lookup_field(u, st_idx, arg->c, &f_off[fc], &f_sz[fc]);
            if (!emit_expr_wasm(u, fn, ctx, arg->a, b, cap, pos, depth + 1U)) return false;
            fc++;
            cur = arg->b;
        }
        if (!wb_put(b, cap, pos, 0x42U) || !wb_sleb(b, cap, pos, (int64_t)td->byte_size) ||
            !wb_put(b, cap, pos, 0x10U) || !wb_uleb(b, cap, pos, (uint64_t)ctx->struct_alloc_idx) ||
            !wb_put(b, cap, pos, 0x21U) || !wb_uleb(b, cap, pos, (uint64_t)ctx->cur_st_tmp)) {
            return false;
        }
        for (uint32_t ri = fc; ri > 0U; --ri) {
            uint32_t idx = ri - 1U;
            if (!wb_put(b, cap, pos, 0x21U) || !wb_uleb(b, cap, pos, (uint64_t)ctx->cur_val_tmp)) {
                return false;
            }
            if (f_valid[idx]) {
                if (!wb_put(b, cap, pos, 0x20U) || !wb_uleb(b, cap, pos, (uint64_t)ctx->cur_st_tmp) ||
                    !wb_put(b, cap, pos, 0x42U) || !wb_sleb(b, cap, pos, (int64_t)f_off[idx]) ||
                    !wb_put(b, cap, pos, 0x20U) || !wb_uleb(b, cap, pos, (uint64_t)ctx->cur_val_tmp) ||
                    !wb_put(b, cap, pos, 0x42U) || !wb_sleb(b, cap, pos, (int64_t)f_sz[idx]) ||
                    !wb_put(b, cap, pos, 0x10U) || !wb_uleb(b, cap, pos, (uint64_t)ctx->field_store_idx) ||
                    !wb_put(b, cap, pos, 0x1AU)) {
                    return false;
                }
            }
        }
        return wb_put(b, cap, pos, 0x20U) && wb_uleb(b, cap, pos, (uint64_t)ctx->cur_st_tmp);
    }
    case SEED_OP_FIELD_GET: {
        uint32_t st_idx = wasm_expr_struct_idx(u, fn, n->a, 0U);
        uint32_t f_off = 0U, f_sz = 8U;
        if (st_idx >= u->type_count || !wasm_lookup_field(u, st_idx, n->b, &f_off, &f_sz)) {
            return wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0);
        }
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, (int64_t)f_off) &&
               wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, (int64_t)f_sz) &&
               wb_put(b, cap, pos, 0x10U) && wb_uleb(b, cap, pos, (uint64_t)ctx->field_load_idx);
    }
    case SEED_OP_ASSERT_EQ:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x51U) && wb_put(b, cap, pos, 0xADU);
    case SEED_OP_SLICE_LEN:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 32) &&
               wb_put(b, cap, pos, 0x88U); /* i64.shr_u */
    case SEED_OP_SLICE_SUB: {
        uint8_t sh = wasm_expr_slice_shift(u, fn, n->a, 0U);
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->c, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, (int64_t)sh) &&
               wb_put(b, cap, pos, 0x10U) && wb_uleb(b, cap, pos, (uint64_t)ctx->subslice_idx);
    }
    case SEED_OP_SLICE_FROM: {
        uint8_t sh = wasm_expr_slice_shift(u, fn, n->a, 0U);
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, (int64_t)sh) &&
               wb_put(b, cap, pos, 0x10U) && wb_uleb(b, cap, pos, (uint64_t)ctx->subslice_idx);
    }
    case SEED_OP_INDEX_GET: {
        uint8_t sh = wasm_expr_slice_shift(u, fn, n->a, 0U);
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, (int64_t)sh) &&
               wb_put(b, cap, pos, 0x10U) && wb_uleb(b, cap, pos, (uint64_t)ctx->slice_get_idx);
    }
    case SEED_OP_SLICE_COPY: {
        uint32_t cur = n->b;
        uint32_t args[4] = {0U, 0U, 0U, 0U};
        uint32_t ac = 0U;
        while (cur > 0U && cur < u->skel_count && ac < 4U) {
            args[ac++] = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
            cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
        }
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, args[0], b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, args[1], b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, args[2], b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, args[3], b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x10U) && wb_uleb(b, cap, pos, (uint64_t)ctx->slice_copy_idx);
    }
    case SEED_OP_SLICE_LOAD_U32:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x10U) && wb_uleb(b, cap, pos, (uint64_t)ctx->slice_load_u32_idx);
    case SEED_OP_SLICE_LOAD_U64:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x10U) && wb_uleb(b, cap, pos, (uint64_t)ctx->slice_load_u64_idx);
    case SEED_OP_SLICE_STORE_U32:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->c, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x10U) && wb_uleb(b, cap, pos, (uint64_t)ctx->slice_store_u32_idx);
    case SEED_OP_SLICE_STORE_U64:
        return emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) &&
               emit_expr_wasm(u, fn, ctx, n->c, b, cap, pos, depth + 1U) &&
               wb_put(b, cap, pos, 0x10U) && wb_uleb(b, cap, pos, (uint64_t)ctx->slice_store_u64_idx);
    case SEED_OP_PROVIDE_SCOPE:
        return emit_expr_wasm(u, fn, ctx, n->c, b, cap, pos, depth + 1U);
    case SEED_OP_BLOCK:
        return emit_stmt_wasm(u, fn, ctx, node, b, cap, pos, depth + 1U, true);
    case SEED_OP_CALL: {
        int32_t callee = wasm_find_fn(u, n->a);
        if (callee < 0) {
            return wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0);
        }
        uint32_t cur = n->b;
        uint32_t idx = 0U;
        while (cur > 0U && cur < u->skel_count && idx < 16U) {
            uint32_t an = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
            if (!emit_expr_wasm(u, fn, ctx, an, b, cap, pos, depth + 1U)) return false;
            cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
            idx++;
        }
        return wb_put(b, cap, pos, 0x10U) && wb_uleb(b, cap, pos, (uint64_t)callee);
    }
    default:
        return wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0);
    }
}

static bool emit_stmt_wasm(const seed_unit_t *u, const seed_fn_decl_t *fn, const wasm_ctx_t *ctx,
                           uint32_t node, uint8_t *b, size_t cap, size_t *pos, uint32_t depth,
                           bool is_tail) {
    if (!u || node == 0U || node >= u->skel_count || depth > 256U) {
        return is_tail ? (wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0)) : true;
    }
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
            if (!emit_stmt_wasm(u, fn, ctx, stmts[si - 1U], b, cap, pos, depth + 1U,
                                is_tail && (si == 1U))) {
                return false;
            }
        }
        return true;
    }
    if (n->op == SEED_OP_LET) {
        if (n->slot_idx > 0U && n->slot_idx < u->slot_count &&
            u->slots[n->slot_idx].type_kind == (uint8_t)SEED_TY_ARENA) {
            uint32_t acap = u->slots[n->slot_idx].aux > 0U ? u->slots[n->slot_idx].aux : 64U;
            if (n->a < 64U) {
                g_wasm_local_shift[n->a] = 0U;
                g_wasm_local_struct[n->a] = UINT32_C(0xFFFFFFFF);
            }
            if (!wb_put(b, cap, pos, 0x42U) || !wb_sleb(b, cap, pos, (int64_t)acap) ||
                !wb_put(b, cap, pos, 0x10U) || !wb_uleb(b, cap, pos, (uint64_t)ctx->arena_alloc_idx) ||
                !wb_put(b, cap, pos, 0x21U) || !wb_uleb(b, cap, pos, (uint64_t)n->a)) return false;
            return is_tail ? (wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0)) : true;
        }
        if (n->a < 64U) {
            if (n->slot_idx > 0U && n->slot_idx < u->slot_count &&
                u->slots[n->slot_idx].type_kind == (uint8_t)SEED_TY_SLICE) {
                g_wasm_local_shift[n->a] = wasm_elem_shift(u->slots[n->slot_idx].pad0);
                g_wasm_local_struct[n->a] = UINT32_C(0xFFFFFFFF);
            } else if (n->slot_idx > 0U && n->slot_idx < u->slot_count &&
                       (u->slots[n->slot_idx].type_kind == (uint8_t)SEED_TY_STRUCT ||
                        u->slots[n->slot_idx].type_kind == (uint8_t)SEED_TY_CELL64) &&
                       u->slots[n->slot_idx].aux < u->type_count &&
                       !u->types[u->slots[n->slot_idx].aux].is_alias) {
                g_wasm_local_struct[n->a] = u->slots[n->slot_idx].aux;
                g_wasm_local_shift[n->a] = 0U;
            } else {
                uint32_t st = wasm_expr_struct_idx(u, fn, n->b, 0U);
                if (st < u->type_count) {
                    g_wasm_local_struct[n->a] = st;
                    g_wasm_local_shift[n->a] = 0U;
                } else {
                    g_wasm_local_struct[n->a] = UINT32_C(0xFFFFFFFF);
                    g_wasm_local_shift[n->a] = wasm_expr_slice_shift(u, fn, n->b, 0U);
                }
            }
        }
        if (!emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U)) return false;
        if (!wb_put(b, cap, pos, 0x21U) || !wb_uleb(b, cap, pos, (uint64_t)n->a)) return false;
        if (is_tail) {
            return wb_put(b, cap, pos, 0x20U) && wb_uleb(b, cap, pos, (uint64_t)n->a);
        }
        return true;
    }
    if (n->op == SEED_OP_FIELD_SET) {
        uint32_t st_idx = wasm_expr_struct_idx(u, fn, n->a, 0U);
        uint32_t f_off = 0U, f_sz = 8U;
        if (st_idx < u->type_count && wasm_lookup_field(u, st_idx, n->b, &f_off, &f_sz)) {
            if (!emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) ||
                !wb_put(b, cap, pos, 0x42U) || !wb_sleb(b, cap, pos, (int64_t)f_off) ||
                !emit_expr_wasm(u, fn, ctx, n->c, b, cap, pos, depth + 1U) ||
                !wb_put(b, cap, pos, 0x42U) || !wb_sleb(b, cap, pos, (int64_t)f_sz) ||
                !wb_put(b, cap, pos, 0x10U) || !wb_uleb(b, cap, pos, (uint64_t)ctx->field_store_idx) ||
                !wb_put(b, cap, pos, 0x1AU)) {
                return false;
            }
        }
        return is_tail ? (wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0)) : true;
    }
    if (n->op == SEED_OP_INDEX_SET) {
        uint8_t sh = wasm_expr_slice_shift(u, fn, n->a, 0U);
        if (!emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U) ||
            !emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U) ||
            !emit_expr_wasm(u, fn, ctx, n->c, b, cap, pos, depth + 1U) ||
            !wb_put(b, cap, pos, 0x42U) || !wb_sleb(b, cap, pos, (int64_t)sh) ||
            !wb_put(b, cap, pos, 0x10U) || !wb_uleb(b, cap, pos, (uint64_t)ctx->slice_set_idx) ||
            !wb_put(b, cap, pos, 0x1AU)) {
            return false;
        }
        return is_tail ? (wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0)) : true;
    }
    if (n->op == SEED_OP_ASSIGN) {
        uint32_t lv = (n->a > 0U && n->a < u->skel_count && u->skel[n->a].op == SEED_OP_BVAR)
                          ? u->skel[n->a].a
                          : 0U;
        if (!emit_expr_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U)) return false;
        if (!wb_put(b, cap, pos, 0x21U) || !wb_uleb(b, cap, pos, (uint64_t)lv)) return false;
        if (is_tail) {
            return wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0);
        }
        return true;
    }
    if (n->op == SEED_OP_STEP) {
        uint32_t lv = n->c & 0xFFFFU;
        bool has_lim = ((n->flags & 1U) != 0U && n->slot_idx > 0U);
        uint32_t where_expr = 0U;
        uint32_t body_node = n->b;
        if ((n->flags & 2U) != 0U && n->b > 0U && n->b < u->skel_count &&
            u->skel[n->b].op == SEED_OP_ARG) {
            where_expr = u->skel[n->b].a;
            body_node = u->skel[n->b].b;
        }
        /* lv = 0; block { loop { br_if 1 (lv >= N); [br_if 1 (lv >= lim);] [br_if 1 (!where);] body; lv += 1; br 0; } } */
        if (!wb_put(b, cap, pos, 0x42U) || !wb_sleb(b, cap, pos, 0) ||
            !wb_put(b, cap, pos, 0x21U) || !wb_uleb(b, cap, pos, (uint64_t)lv)) return false;
        if (!wb_put(b, cap, pos, 0x02U) || !wb_put(b, cap, pos, 0x40U)) return false; /* block */
        if (!wb_put(b, cap, pos, 0x03U) || !wb_put(b, cap, pos, 0x40U)) return false; /* loop */
        if (!wb_put(b, cap, pos, 0x20U) || !wb_uleb(b, cap, pos, (uint64_t)lv) ||
            !wb_put(b, cap, pos, 0x42U) || !wb_sleb(b, cap, pos, (int64_t)n->a) ||
            !wb_put(b, cap, pos, 0x5AU) || /* i64.ge_u */
            !wb_put(b, cap, pos, 0x0DU) || !wb_put(b, cap, pos, 0x01U)) return false; /* br_if 1 */
        if (has_lim) {
            if (!wb_put(b, cap, pos, 0x20U) || !wb_uleb(b, cap, pos, (uint64_t)lv)) return false;
            if (!emit_expr_wasm(u, fn, ctx, n->slot_idx, b, cap, pos, depth + 1U)) return false;
            if (!wb_put(b, cap, pos, 0x5AU) || !wb_put(b, cap, pos, 0x0DU) ||
                !wb_put(b, cap, pos, 0x01U)) return false;
        }
        if (where_expr > 0U) {
            if (!emit_expr_wasm(u, fn, ctx, where_expr, b, cap, pos, depth + 1U)) return false;
            if (!wb_put(b, cap, pos, 0x50U) || !wb_put(b, cap, pos, 0x0DU) ||
                !wb_put(b, cap, pos, 0x01U)) return false;
        }
        if (!emit_stmt_wasm(u, fn, ctx, body_node, b, cap, pos, depth + 1U, false)) return false;
        if (!wb_put(b, cap, pos, 0x20U) || !wb_uleb(b, cap, pos, (uint64_t)lv) ||
            !wb_put(b, cap, pos, 0x42U) || !wb_sleb(b, cap, pos, 1) ||
            !wb_put(b, cap, pos, 0x7CU) || /* i64.add */
            !wb_put(b, cap, pos, 0x21U) || !wb_uleb(b, cap, pos, (uint64_t)lv) ||
            !wb_put(b, cap, pos, 0x0CU) || !wb_put(b, cap, pos, 0x00U)) return false; /* br 0 */
        if (!wb_put(b, cap, pos, 0x0BU) || !wb_put(b, cap, pos, 0x0BU)) return false; /* end, end */
        if (is_tail) {
            return wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0);
        }
        return true;
    }
    if (n->op == SEED_OP_IF && (!is_tail || wasm_stmt_has_side_effect(u, node, 0U))) {
        uint32_t el = n->c & 0xFFFFU;
        if (!emit_expr_wasm(u, fn, ctx, n->a, b, cap, pos, depth + 1U)) return false;
        if (!wb_put(b, cap, pos, 0x42U) || !wb_sleb(b, cap, pos, 0) ||
            !wb_put(b, cap, pos, 0x52U) || /* i64.ne */
            !wb_put(b, cap, pos, 0x04U) || !wb_put(b, cap, pos, is_tail ? 0x7EU : 0x40U)) {
            return false;
        }
        if (!emit_stmt_wasm(u, fn, ctx, n->b, b, cap, pos, depth + 1U, is_tail)) return false;
        if (el != 0U) {
            if (!wb_put(b, cap, pos, 0x05U)) return false;
            if (!emit_stmt_wasm(u, fn, ctx, el, b, cap, pos, depth + 1U, is_tail)) return false;
        } else if (is_tail) {
            if (!wb_put(b, cap, pos, 0x05U) ||
                !wb_put(b, cap, pos, 0x42U) || !wb_sleb(b, cap, pos, 0)) {
                return false;
            }
        }
        return wb_put(b, cap, pos, 0x0BU);
    }
    if (n->op == SEED_OP_MATCH && (!is_tail || wasm_stmt_has_side_effect(u, node, 0U))) {
        return emit_match_wasm(u, fn, ctx, n, b, cap, pos, depth, is_tail);
    }
    if (n->op == SEED_OP_UNCOMPUTE) {
        return is_tail ? (wb_put(b, cap, pos, 0x42U) && wb_sleb(b, cap, pos, 0)) : true;
    }
    if (!emit_expr_wasm(u, fn, ctx, node, b, cap, pos, depth + 1U)) return false;
    if (!is_tail) {
        return wb_put(b, cap, pos, 0x1AU); /* drop */
    }
    return true;
}

/* Private helper: sym_shr(ux: i64, sh: i64) -> i64
 * locals: 2=s, 3=is_neg, 4=mag, 5=half, 6=res */
static bool emit_wasm_helper_sym_shr(uint8_t *code, size_t cap, size_t *cp) {
    uint8_t b[256];
    size_t bp = 0U;
    wb_put(b, sizeof(b), &bp, 0x01U); wb_put(b, sizeof(b), &bp, 0x05U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 63);
    wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 63);
    wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x52U);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 1);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 1);
    wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x86U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x52U);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 5U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 5U);
    wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 6U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 6U);
    wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 6U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x52U);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    if (!wb_uleb(code, cap, cp, (uint64_t)bp) || *cp + bp > cap) return false;
    seed_memcpy_s(code + *cp, b, bp);
    *cp += bp;
    return true;
}

/* Private helper: mul_shr(ua: i64, ub: i64, sh: i64) -> i64 */
static bool emit_wasm_helper_mul_shr(uint8_t *code, size_t cap, size_t *cp) {
    uint8_t b[512];
    size_t bp = 0U;
    wb_put(b, sizeof(b), &bp, 0x01U); wb_put(b, sizeof(b), &bp, 17U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 63); wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 63); wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x85U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U); wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 63); wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0); wb_put(b, sizeof(b), &bp, 0x52U);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U); wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 63); wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0); wb_put(b, sizeof(b), &bp, 0x52U);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 5U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 6U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 32); wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 7U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 5U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 8U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 5U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 32); wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 9U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 6U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 8U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 10U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 6U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 9U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 11U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 7U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 8U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 12U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 10U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 32); wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 11U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 12U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 13U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 10U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 13U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 32); wb_put(b, sizeof(b), &bp, 0x86U);
    wb_put(b, sizeof(b), &bp, 0x84U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 14U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 7U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 9U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 11U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 32); wb_put(b, sizeof(b), &bp, 0x88U); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 12U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 32); wb_put(b, sizeof(b), &bp, 0x88U); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 13U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 32); wb_put(b, sizeof(b), &bp, 0x88U); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 15U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 127); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 16U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 16U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 63); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 17U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 15U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 64);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 17U); wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x86U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 17U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0); wb_put(b, sizeof(b), &bp, 0x52U);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 18U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 15U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 17U); wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 14U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 17U); wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 18U); wb_put(b, sizeof(b), &bp, 0x84U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 16U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 64); wb_put(b, sizeof(b), &bp, 0x5AU);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 19U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 19U); wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 19U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0); wb_put(b, sizeof(b), &bp, 0x52U);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    if (!wb_uleb(code, cap, cp, (uint64_t)bp) || *cp + bp > cap) return false;
    seed_memcpy_s(code + *cp, b, bp);
    *cp += bp;
    return true;
}

/* Private helper: add_sat(ua: i64, ub: i64) -> i64 (branchless signed saturation) */
static bool emit_wasm_helper_add_sat(uint8_t *code, size_t cap, size_t *cp) {
    uint8_t b[128];
    size_t bp = 0U;
    const int64_t smin = (int64_t)UINT64_C(0x8000000000000000);
    const int64_t smax = (int64_t)UINT64_C(0x7FFFFFFFFFFFFFFF);
    wb_put(b, sizeof(b), &bp, 0x01U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0x7EU);
    /* l2 = p0 + p1 */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 2U);
    /* l3 = (((p0 ^ p1) ^ -1) & (p0 ^ l2)) & smin */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x85U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, -1);
    wb_put(b, sizeof(b), &bp, 0x85U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x85U);
    wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, smin);
    wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 3U);
    /* l4 = select(smin, smax, (p0 & smin) != 0) */
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, smin);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, smax);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, smin);
    wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x52U);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 4U);
    /* return select(l4, l2, l3 != 0) */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x52U);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    if (!wb_uleb(code, cap, cp, (uint64_t)bp) || *cp + bp > cap) return false;
    seed_memcpy_s(code + *cp, b, bp);
    *cp += bp;
    return true;
}

/* Private helper: sub_sat(ua: i64, ub: i64) -> i64 (branchless signed saturation) */
static bool emit_wasm_helper_sub_sat(uint8_t *code, size_t cap, size_t *cp) {
    uint8_t b[128];
    size_t bp = 0U;
    const int64_t smin = (int64_t)UINT64_C(0x8000000000000000);
    const int64_t smax = (int64_t)UINT64_C(0x7FFFFFFFFFFFFFFF);
    wb_put(b, sizeof(b), &bp, 0x01U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0x7EU);
    /* l2 = p0 - p1 */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 2U);
    /* l3 = ((p0 ^ p1) & (p0 ^ l2)) & smin */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x85U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x85U);
    wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, smin);
    wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 3U);
    /* l4 = select(smin, smax, (p0 & smin) != 0) */
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, smin);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, smax);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, smin);
    wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x52U);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 4U);
    /* return select(l4, l2, l3 != 0) */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x52U);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    if (!wb_uleb(code, cap, cp, (uint64_t)bp) || *cp + bp > cap) return false;
    seed_memcpy_s(code + *cp, b, bp);
    *cp += bp;
    return true;
}

/* Private helper: subslice(s, off, req, shift) -> i64 */
static bool emit_wasm_helper_subslice(uint8_t *code, size_t cap, size_t *cp) {
    uint8_t b[256];
    size_t bp = 0U;
    wb_put(b, sizeof(b), &bp, 0x01U); wb_put(b, sizeof(b), &bp, 5U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 32); wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 5U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 5U);
    wb_put(b, sizeof(b), &bp, 0x5AU);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 5U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U); wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 6U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 6U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 6U); wb_put(b, sizeof(b), &bp, 0x54U);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 7U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0x86U);
    wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 8U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 8U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 7U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 32); wb_put(b, sizeof(b), &bp, 0x86U);
    wb_put(b, sizeof(b), &bp, 0x84U);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    if (!wb_uleb(code, cap, cp, (uint64_t)bp) || *cp + bp > cap) return false;
    seed_memcpy_s(code + *cp, b, bp);
    *cp += bp;
    return true;
}

/* Private helper: slice_get(s, idx, shift) -> i64 */
static bool emit_wasm_helper_slice_get(const wasm_ctx_t *ctx, uint8_t *code, size_t cap, size_t *cp) {
    uint8_t b[256];
    size_t bp = 0U;
    wb_put(b, sizeof(b), &bp, 0x01U); wb_put(b, sizeof(b), &bp, 2U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 32); wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x5AU);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U); wb_put(b, sizeof(b), &bp, 0x86U);
    wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 1);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U); wb_put(b, sizeof(b), &bp, 0x86U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->mem_bytes); wb_put(b, sizeof(b), &bp, 0x56U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U); wb_put(b, sizeof(b), &bp, 0x50U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x31U); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 2); wb_put(b, sizeof(b), &bp, 0x51U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x35U); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x29U); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    if (!wb_uleb(code, cap, cp, (uint64_t)bp) || *cp + bp > cap) return false;
    seed_memcpy_s(code + *cp, b, bp);
    *cp += bp;
    return true;
}

/* Private helper: slice_set(s, idx, val, shift) -> i64 */
static bool emit_wasm_helper_slice_set(const wasm_ctx_t *ctx, uint8_t *code, size_t cap, size_t *cp) {
    uint8_t b[256];
    size_t bp = 0U;
    wb_put(b, sizeof(b), &bp, 0x01U); wb_put(b, sizeof(b), &bp, 2U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 32); wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x54U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x40U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0x86U);
    wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 1);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0x86U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 5U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 5U); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->mem_bytes); wb_put(b, sizeof(b), &bp, 0x58U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x40U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0x50U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x40U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U); wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x3CU); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 2); wb_put(b, sizeof(b), &bp, 0x51U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x40U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U); wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x3EU); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U); wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x37U); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    if (!wb_uleb(code, cap, cp, (uint64_t)bp) || *cp + bp > cap) return false;
    seed_memcpy_s(code + *cp, b, bp);
    *cp += bp;
    return true;
}

/* Private helper: arena_alloc(n: i64) -> i64 (packed slice in [arena_base..arena_end) via global 0)
 * locals: 1=base, 2=asz, 3=i */
static bool emit_wasm_helper_arena_alloc(const wasm_ctx_t *ctx, uint8_t *code, size_t cap, size_t *cp) {
    uint8_t b[256];
    size_t bp = 0U;
    wb_put(b, sizeof(b), &bp, 0x01U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0x7EU);
    /* if (n >_u 49152) return 0 */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)WASM_ARENA_MAX);
    wb_put(b, sizeof(b), &bp, 0x56U); /* gt_u */
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x05U);
    /* asz = (n + 7) & ~7 */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 7); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, -8); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 2U);
    /* base = global.get 0 */
    wb_put(b, sizeof(b), &bp, 0x23U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 1U);
    /* if ((base <u arena_base) | (base >u arena_end)) return 0 */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->arena_base);
    wb_put(b, sizeof(b), &bp, 0x54U); /* lt_u */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->arena_end);
    wb_put(b, sizeof(b), &bp, 0x56U); /* gt_u */
    wb_put(b, sizeof(b), &bp, 0x72U); /* i32.or */
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x05U);
    /* if (asz >u (arena_end - base)) return 0 */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->arena_end);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U); wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x56U); /* gt_u */
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x05U);
    /* global.set 0 (base + asz) */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x24U); wb_put(b, sizeof(b), &bp, 0U);
    /* zero loop: 8 bytes per iter */
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x02U); wb_put(b, sizeof(b), &bp, 0x40U);
    wb_put(b, sizeof(b), &bp, 0x03U); wb_put(b, sizeof(b), &bp, 0x40U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x5AU); wb_put(b, sizeof(b), &bp, 0x0DU); wb_put(b, sizeof(b), &bp, 0x01U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x37U); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 8); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x0CU); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x0BU); wb_put(b, sizeof(b), &bp, 0x0BU);
    /* return (base & 0xFFFFFFFF) | (n << 32) */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 32); wb_put(b, sizeof(b), &bp, 0x86U);
    wb_put(b, sizeof(b), &bp, 0x84U);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    if (!wb_uleb(code, cap, cp, (uint64_t)bp) || *cp + bp > cap) return false;
    seed_memcpy_s(code + *cp, b, bp);
    *cp += bp;
    return true;
}

/* Private helper: slice_copy(dst, dst_off, src, src_off, len) -> i64
 * locals: 5=dptr, 6=dlen, 7=sptr, 8=slen, 9=n, 10=rem, 11=da, 12=sa, 13=i */
static bool emit_wasm_helper_slice_copy(const wasm_ctx_t *ctx, uint8_t *code, size_t cap, size_t *cp) {
    uint8_t b[512];
    size_t bp = 0U;
    wb_put(b, sizeof(b), &bp, 0x01U); wb_put(b, sizeof(b), &bp, 9U); wb_put(b, sizeof(b), &bp, 0x7EU);
    /* dptr, dlen, sptr, slen */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 5U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 32); wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 6U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 7U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 32); wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 8U);
    /* if ((dst_off >=u dlen) | (src_off >=u slen)) return 0 */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 6U); wb_put(b, sizeof(b), &bp, 0x5AU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 8U); wb_put(b, sizeof(b), &bp, 0x5AU);
    wb_put(b, sizeof(b), &bp, 0x72U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x05U);
    /* n = min(len, dlen - dst_off) */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 6U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U); wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 10U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 10U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 10U); wb_put(b, sizeof(b), &bp, 0x54U);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 9U);
    /* n = min(n, slen - src_off) */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 8U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 10U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 9U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 10U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 9U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 10U); wb_put(b, sizeof(b), &bp, 0x54U);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 9U);
    /* da = dptr + dst_off; sa = sptr + src_off */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 5U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 11U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 7U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 12U);
    /* if ((da >u mem_bytes) | (sa >u mem_bytes)) return 0 */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 11U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->mem_bytes); wb_put(b, sizeof(b), &bp, 0x56U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 12U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->mem_bytes); wb_put(b, sizeof(b), &bp, 0x56U);
    wb_put(b, sizeof(b), &bp, 0x72U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x05U);
    /* n = min(n, mem_bytes - da); n = min(n, mem_bytes - sa) */
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->mem_bytes);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 11U); wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 10U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 9U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 10U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 9U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 10U); wb_put(b, sizeof(b), &bp, 0x54U);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 9U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->mem_bytes);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 12U); wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 10U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 9U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 10U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 9U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 10U); wb_put(b, sizeof(b), &bp, 0x54U);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 9U);
    /* forward byte copy loop */
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 13U);
    wb_put(b, sizeof(b), &bp, 0x02U); wb_put(b, sizeof(b), &bp, 0x40U);
    wb_put(b, sizeof(b), &bp, 0x03U); wb_put(b, sizeof(b), &bp, 0x40U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 13U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 9U);
    wb_put(b, sizeof(b), &bp, 0x5AU); wb_put(b, sizeof(b), &bp, 0x0DU); wb_put(b, sizeof(b), &bp, 0x01U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 11U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 13U); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 12U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 13U); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x31U); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x3CU); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 13U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 1); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 13U);
    wb_put(b, sizeof(b), &bp, 0x0CU); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x0BU); wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 9U);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    if (!wb_uleb(code, cap, cp, (uint64_t)bp) || *cp + bp > cap) return false;
    seed_memcpy_s(code + *cp, b, bp);
    *cp += bp;
    return true;
}

/* Private helper: slice_load_u32(src, off) -> i64
 * locals: 2=len, 3=addr */
static bool emit_wasm_helper_slice_load_u32(const wasm_ctx_t *ctx, uint8_t *code, size_t cap, size_t *cp) {
    uint8_t b[128];
    size_t bp = 0U;
    wb_put(b, sizeof(b), &bp, 0x01U); wb_put(b, sizeof(b), &bp, 2U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 32); wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 2U);
    /* if ((off >u len) | ((len - off) <u 4)) return 0 */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U); wb_put(b, sizeof(b), &bp, 0x56U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U); wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 4); wb_put(b, sizeof(b), &bp, 0x54U);
    wb_put(b, sizeof(b), &bp, 0x72U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x05U);
    /* addr = (src & 0xFFFFFFFF) + off */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)(ctx->mem_bytes - 4U)); wb_put(b, sizeof(b), &bp, 0x56U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x35U); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    if (!wb_uleb(code, cap, cp, (uint64_t)bp) || *cp + bp > cap) return false;
    seed_memcpy_s(code + *cp, b, bp);
    *cp += bp;
    return true;
}

/* Private helper: slice_load_u64(src, off) -> i64
 * locals: 2=len, 3=addr */
static bool emit_wasm_helper_slice_load_u64(const wasm_ctx_t *ctx, uint8_t *code, size_t cap, size_t *cp) {
    uint8_t b[128];
    size_t bp = 0U;
    wb_put(b, sizeof(b), &bp, 0x01U); wb_put(b, sizeof(b), &bp, 2U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 32); wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U); wb_put(b, sizeof(b), &bp, 0x56U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U); wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 8); wb_put(b, sizeof(b), &bp, 0x54U);
    wb_put(b, sizeof(b), &bp, 0x72U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)(ctx->mem_bytes - 8U)); wb_put(b, sizeof(b), &bp, 0x56U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x29U); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    if (!wb_uleb(code, cap, cp, (uint64_t)bp) || *cp + bp > cap) return false;
    seed_memcpy_s(code + *cp, b, bp);
    *cp += bp;
    return true;
}

/* Private helper: slice_store_n(dst, off, val) -> i64
 * locals: 3=len, 4=addr */
static bool emit_wasm_helper_slice_store_n(const wasm_ctx_t *ctx, uint32_t width,
                                             uint8_t store_op, uint8_t *code, size_t cap,
                                             size_t *cp) {
    uint8_t b[128];
    size_t bp = 0U;
    wb_put(b, sizeof(b), &bp, 0x01U); wb_put(b, sizeof(b), &bp, 2U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 32); wb_put(b, sizeof(b), &bp, 0x88U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0x56U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U); wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)width); wb_put(b, sizeof(b), &bp, 0x54U);
    wb_put(b, sizeof(b), &bp, 0x72U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)(ctx->mem_bytes - width)); wb_put(b, sizeof(b), &bp, 0x56U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U); wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, store_op); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)width);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    if (!wb_uleb(code, cap, cp, (uint64_t)bp) || *cp + bp > cap) return false;
    seed_memcpy_s(code + *cp, b, bp);
    *cp += bp;
    return true;
}

/* Private helper: struct_alloc(sz: i64) -> i64 (ring in [ring_base..ring_end) via global 1)
 * locals: 1=asz, 2=ptr, 3=i */
static bool emit_wasm_helper_struct_alloc(const wasm_ctx_t *ctx, uint8_t *code, size_t cap, size_t *cp) {
    uint8_t b[256];
    size_t bp = 0U;
    wb_put(b, sizeof(b), &bp, 0x01U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0x7EU);
    /* if (sz >_u 16384) return 0 */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)WASM_RING_MAX);
    wb_put(b, sizeof(b), &bp, 0x56U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x05U);
    /* asz = (sz + 7) & ~7; if (asz == 0) asz = 8 */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 7); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, -8); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 8);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U); wb_put(b, sizeof(b), &bp, 0x50U);
    wb_put(b, sizeof(b), &bp, 0x1BU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 1U);
    /* ptr = global.get 1 */
    wb_put(b, sizeof(b), &bp, 0x23U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 2U);
    /* if ((ptr <u ring_base) | (ptr >=u ring_end)) ptr = ring_base */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->ring_base);
    wb_put(b, sizeof(b), &bp, 0x54U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->ring_end);
    wb_put(b, sizeof(b), &bp, 0x5AU);
    wb_put(b, sizeof(b), &bp, 0x72U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x40U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->ring_base);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    /* if (asz >u (ring_end - ptr)) ptr = ring_base */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->ring_end);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U); wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x56U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x40U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->ring_base);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    /* global.set 1 (ptr + asz) */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x24U); wb_put(b, sizeof(b), &bp, 1U);
    /* zero loop: 8 bytes per iter */
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x02U); wb_put(b, sizeof(b), &bp, 0x40U);
    wb_put(b, sizeof(b), &bp, 0x03U); wb_put(b, sizeof(b), &bp, 0x40U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x5AU); wb_put(b, sizeof(b), &bp, 0x0DU); wb_put(b, sizeof(b), &bp, 0x01U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x37U); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 8); wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x0CU); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x0BU); wb_put(b, sizeof(b), &bp, 0x0BU);
    /* return ptr */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    if (!wb_uleb(code, cap, cp, (uint64_t)bp) || *cp + bp > cap) return false;
    seed_memcpy_s(code + *cp, b, bp);
    *cp += bp;
    return true;
}

/* Private helper: field_load(base, off, sz) -> i64
 * locals: 3=addr */
static bool emit_wasm_helper_field_load(const wasm_ctx_t *ctx, uint8_t *code, size_t cap, size_t *cp) {
    uint8_t b[256];
    size_t bp = 0U;
    wb_put(b, sizeof(b), &bp, 0x01U); wb_put(b, sizeof(b), &bp, 1U); wb_put(b, sizeof(b), &bp, 0x7EU);
    /* addr = (base & 0xFFFFFFFF) + (off & 0xFFFFFFFF) */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 3U);
    /* if (addr >u mem_bytes) return 0 */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->mem_bytes);
    wb_put(b, sizeof(b), &bp, 0x56U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x05U);
    /* if (sz >u (mem_bytes - addr)) return 0 */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->mem_bytes);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x56U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x05U);
    /* dispatch load width */
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 1); wb_put(b, sizeof(b), &bp, 0x51U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x31U); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 2); wb_put(b, sizeof(b), &bp, 0x51U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x33U); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 4); wb_put(b, sizeof(b), &bp, 0x51U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x35U); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U); wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x29U); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    if (!wb_uleb(code, cap, cp, (uint64_t)bp) || *cp + bp > cap) return false;
    seed_memcpy_s(code + *cp, b, bp);
    *cp += bp;
    return true;
}

/* Private helper: field_store(base, off, val, sz) -> i64
 * locals: 4=addr */
static bool emit_wasm_helper_field_store(const wasm_ctx_t *ctx, uint8_t *code, size_t cap, size_t *cp) {
    uint8_t b[256];
    size_t bp = 0U;
    wb_put(b, sizeof(b), &bp, 0x01U); wb_put(b, sizeof(b), &bp, 1U); wb_put(b, sizeof(b), &bp, 0x7EU);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 0U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 1U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, INT64_C(0xFFFFFFFF)); wb_put(b, sizeof(b), &bp, 0x83U);
    wb_put(b, sizeof(b), &bp, 0x7CU);
    wb_put(b, sizeof(b), &bp, 0x21U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->mem_bytes);
    wb_put(b, sizeof(b), &bp, 0x58U); /* le_u */
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x40U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, (int64_t)ctx->mem_bytes);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U); wb_put(b, sizeof(b), &bp, 0x7DU);
    wb_put(b, sizeof(b), &bp, 0x58U); /* le_u */
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x40U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 1); wb_put(b, sizeof(b), &bp, 0x51U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x40U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U); wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x3CU); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 2); wb_put(b, sizeof(b), &bp, 0x51U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x40U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U); wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x3DU); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 3U);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 4); wb_put(b, sizeof(b), &bp, 0x51U);
    wb_put(b, sizeof(b), &bp, 0x04U); wb_put(b, sizeof(b), &bp, 0x40U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U); wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x3EU); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x05U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 4U); wb_put(b, sizeof(b), &bp, 0xA7U);
    wb_put(b, sizeof(b), &bp, 0x20U); wb_put(b, sizeof(b), &bp, 2U);
    wb_put(b, sizeof(b), &bp, 0x37U); wb_put(b, sizeof(b), &bp, 0x00U); wb_put(b, sizeof(b), &bp, 0x00U);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    wb_put(b, sizeof(b), &bp, 0x42U); wb_sleb(b, sizeof(b), &bp, 0);
    wb_put(b, sizeof(b), &bp, 0x0BU);
    if (!wb_uleb(code, cap, cp, (uint64_t)bp) || *cp + bp > cap) return false;
    seed_memcpy_s(code + *cp, b, bp);
    *cp += bp;
    return true;
}

static bool wb_emit_sig(uint8_t *sec, size_t cap, size_t *sp, uint32_t nparams) {
    if (!wb_put(sec, cap, sp, 0x60U) || !wb_uleb(sec, cap, sp, (uint64_t)nparams)) return false;
    for (uint32_t i = 0U; i < nparams; ++i) {
        if (!wb_put(sec, cap, sp, 0x7EU)) return false;
    }
    return wb_put(sec, cap, sp, 0x01U) && wb_put(sec, cap, sp, 0x7EU);
}

size_t seed_emit_wasm_ex(const seed_unit_t *u, uint8_t *out, size_t cap, uint32_t req_pages) {
    if (!u || !out || u->fn_count == 0U || cap < 64U) {
        return 0U;
    }
    wasm_ctx_t ctx;
    seed_memset_s(&ctx, 0U, sizeof(ctx));
    uint32_t fn_max_local[SEED_MAX_FNS];
    bool fn_has_arena[SEED_MAX_FNS];
    bool fn_has_struct_lit[SEED_MAX_FNS];
    uint32_t fn_sp_local[SEED_MAX_FNS];
    uint32_t fn_st_tmp[SEED_MAX_FNS];
    uint32_t fn_val_tmp[SEED_MAX_FNS];
    seed_memset_s(fn_max_local, 0U, sizeof(fn_max_local));
    seed_memset_s(fn_has_arena, 0U, sizeof(fn_has_arena));
    seed_memset_s(fn_has_struct_lit, 0U, sizeof(fn_has_struct_lit));
    seed_memset_s(fn_sp_local, 0U, sizeof(fn_sp_local));
    seed_memset_s(fn_st_tmp, 0U, sizeof(fn_st_tmp));
    seed_memset_s(fn_val_tmp, 0U, sizeof(fn_val_tmp));

    uint32_t emitted_fns = 0U;
    for (uint32_t i = 0U; i < u->fn_count; ++i) {
        if (!wasm_fn_eligible(u, &u->fns[i])) {
            g_wasm_fn_map[i] = -1;
            continue;
        }
        g_wasm_fn_map[i] = (int32_t)emitted_fns++;
        fn_max_local[i] = u->fns[i].param_count;
        if (u->fns[i].ret_slot < u->slot_count) {
            uint8_t rk = u->slots[u->fns[i].ret_slot].type_kind;
            if (rk == (uint8_t)SEED_TY_STRUCT || rk == (uint8_t)SEED_TY_CELL64) {
                ctx.need_struct = true;
            }
        }
        for (uint32_t pi = 0U; pi < u->fns[i].param_count; ++pi) {
            uint32_t sl = u->fns[i].params[pi].slot_idx;
            if (sl < u->slot_count) {
                uint8_t tk = u->slots[sl].type_kind;
                if (tk == (uint8_t)SEED_TY_SLICE || tk == (uint8_t)SEED_TY_ARENA) {
                    ctx.need_slice = true;
                } else if (tk == (uint8_t)SEED_TY_STRUCT || tk == (uint8_t)SEED_TY_CELL64) {
                    ctx.need_struct = true;
                }
            }
            if (u->fns[i].params[pi].type_idx < u->type_count &&
                !u->types[u->fns[i].params[pi].type_idx].is_alias) {
                ctx.need_struct = true;
            }
        }
        scan_wasm_node(u, u->fns[i].body_root, 0U, &ctx, &fn_max_local[i],
                       &fn_has_arena[i], &fn_has_struct_lit[i]);
        if (fn_has_arena[i]) {
            fn_sp_local[i] = fn_max_local[i]++;
        }
        if (fn_has_struct_lit[i]) {
            fn_st_tmp[i] = fn_max_local[i]++;
            fn_val_tmp[i] = fn_max_local[i]++;
        }
    }
    if (emitted_fns == 0U) {
        return 0U;
    }

    bool need_mem = ctx.need_slice || ctx.need_struct;
    uint32_t init_pages = need_mem ? 4U : 1U;
    uint32_t max_pages = 4U;
    if (req_pages > 0U) {
        uint32_t p = req_pages;
        if (need_mem && p < 4U) p = 4U;
        if (p > 16U) p = 16U;
        init_pages = p;
        max_pages = p;
    }
    ctx.mem_pages = init_pages;
    ctx.mem_bytes = init_pages * UINT32_C(65536);
    ctx.arena_base = (ctx.mem_bytes >= UINT32_C(65536))
                         ? (ctx.mem_bytes - UINT32_C(65536))
                         : UINT32_C(0);
    ctx.arena_end = (ctx.mem_bytes >= UINT32_C(16384))
                        ? (ctx.mem_bytes - UINT32_C(16384))
                        : ctx.mem_bytes;
    ctx.ring_base = ctx.arena_end;
    ctx.ring_end = ctx.mem_bytes;

    uint32_t total_fns = emitted_fns;
    if (ctx.need_sym_shr) ctx.sym_shr_idx = total_fns++;
    if (ctx.need_mul_shr) ctx.mul_shr_idx = total_fns++;
    if (ctx.need_add_sat) ctx.add_sat_idx = total_fns++;
    if (ctx.need_sub_sat) ctx.sub_sat_idx = total_fns++;
    if (ctx.need_slice) {
        ctx.subslice_idx = total_fns++;
        ctx.slice_get_idx = total_fns++;
        ctx.slice_set_idx = total_fns++;
        ctx.arena_alloc_idx = total_fns++;
        ctx.slice_copy_idx = total_fns++;
        ctx.slice_load_u32_idx = total_fns++;
        ctx.slice_load_u64_idx = total_fns++;
        ctx.slice_store_u32_idx = total_fns++;
        ctx.slice_store_u64_idx = total_fns++;
    }
    if (ctx.need_struct) {
        ctx.struct_alloc_idx = total_fns++;
        ctx.field_load_idx = total_fns++;
        ctx.field_store_idx = total_fns++;
    }

    size_t pos = 0U;
    static const uint8_t kMagic[8] = {0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00};
    seed_memcpy_s(out, kMagic, 8U);
    pos = 8U;

    uint8_t sec[8192];
    size_t sp = 0U;

    /* 1. Type Section (id = 1) */
    if (!wb_uleb(sec, sizeof(sec), &sp, (uint64_t)total_fns)) return 0U;
    for (uint32_t i = 0U; i < u->fn_count; ++i) {
        if (g_wasm_fn_map[i] < 0) continue;
        if (!wb_emit_sig(sec, sizeof(sec), &sp, u->fns[i].param_count)) return 0U;
    }
    if (ctx.need_sym_shr && !wb_emit_sig(sec, sizeof(sec), &sp, 2U)) return 0U;
    if (ctx.need_mul_shr && !wb_emit_sig(sec, sizeof(sec), &sp, 3U)) return 0U;
    if (ctx.need_add_sat && !wb_emit_sig(sec, sizeof(sec), &sp, 2U)) return 0U;
    if (ctx.need_sub_sat && !wb_emit_sig(sec, sizeof(sec), &sp, 2U)) return 0U;
    if (ctx.need_slice) {
        if (!wb_emit_sig(sec, sizeof(sec), &sp, 4U)) return 0U; /* subslice */
        if (!wb_emit_sig(sec, sizeof(sec), &sp, 3U)) return 0U; /* slice_get */
        if (!wb_emit_sig(sec, sizeof(sec), &sp, 4U)) return 0U; /* slice_set */
        if (!wb_emit_sig(sec, sizeof(sec), &sp, 1U)) return 0U; /* arena_alloc */
        if (!wb_emit_sig(sec, sizeof(sec), &sp, 5U)) return 0U; /* slice_copy */
        if (!wb_emit_sig(sec, sizeof(sec), &sp, 2U)) return 0U; /* slice_load_u32 */
        if (!wb_emit_sig(sec, sizeof(sec), &sp, 2U)) return 0U; /* slice_load_u64 */
        if (!wb_emit_sig(sec, sizeof(sec), &sp, 3U)) return 0U; /* slice_store_u32 */
        if (!wb_emit_sig(sec, sizeof(sec), &sp, 3U)) return 0U; /* slice_store_u64 */
    }
    if (ctx.need_struct) {
        if (!wb_emit_sig(sec, sizeof(sec), &sp, 1U)) return 0U; /* struct_alloc */
        if (!wb_emit_sig(sec, sizeof(sec), &sp, 3U)) return 0U; /* field_load */
        if (!wb_emit_sig(sec, sizeof(sec), &sp, 4U)) return 0U; /* field_store */
    }
    if (!wb_section(out, cap, &pos, 1U, sec, sp)) return 0U;

    /* 2. Function Section (id = 3) */
    sp = 0U;
    if (!wb_uleb(sec, sizeof(sec), &sp, (uint64_t)total_fns)) return 0U;
    for (uint32_t i = 0U; i < total_fns; ++i) {
        if (!wb_uleb(sec, sizeof(sec), &sp, (uint64_t)i)) return 0U;
    }
    if (!wb_section(out, cap, &pos, 3U, sec, sp)) return 0U;

    /* 3. Memory Section (id = 5; 1/4 pages default scalar, 4/4 Slice/Arena/Struct, or --wasm-pages 1..16) */
    sp = 0U;
    wb_put(sec, sizeof(sec), &sp, 1U);
    wb_put(sec, sizeof(sec), &sp, 0x01U);
    wb_uleb(sec, sizeof(sec), &sp, (uint64_t)init_pages);
    wb_uleb(sec, sizeof(sec), &sp, (uint64_t)max_pages);
    if (!wb_section(out, cap, &pos, 5U, sec, sp)) return 0U;

    /* 4. Global Section (id = 6; omitted for pure scalar modules -> 0 globals!) */
    if (need_mem) {
        sp = 0U;
        wb_put(sec, sizeof(sec), &sp, 2U);
        /* global 0: mut i64 $sp = arena_base (Arena stack frame pointer) */
        wb_put(sec, sizeof(sec), &sp, 0x7EU);
        wb_put(sec, sizeof(sec), &sp, 0x01U);
        wb_put(sec, sizeof(sec), &sp, 0x42U);
        wb_sleb(sec, sizeof(sec), &sp, (int64_t)ctx.arena_base);
        wb_put(sec, sizeof(sec), &sp, 0x0BU);
        /* global 1: mut i64 $rp = ring_base (value-struct ring allocator pointer) */
        wb_put(sec, sizeof(sec), &sp, 0x7EU);
        wb_put(sec, sizeof(sec), &sp, 0x01U);
        wb_put(sec, sizeof(sec), &sp, 0x42U);
        wb_sleb(sec, sizeof(sec), &sp, (int64_t)ctx.ring_base);
        wb_put(sec, sizeof(sec), &sp, 0x0BU);
        if (!wb_section(out, cap, &pos, 6U, sec, sp)) return 0U;
    }

    /* 5. Export Section (id = 7) — export only user fns + memory */
    sp = 0U;
    if (!wb_uleb(sec, sizeof(sec), &sp, (uint64_t)(emitted_fns + 1U))) return 0U;
    wb_put(sec, sizeof(sec), &sp, 6U);
    seed_memcpy_s(sec + sp, "memory", 6U);
    sp += 6U;
    wb_put(sec, sizeof(sec), &sp, 0x02U);
    wb_put(sec, sizeof(sec), &sp, 0x00U);
    for (uint32_t i = 0U; i < u->fn_count; ++i) {
        if (g_wasm_fn_map[i] < 0) continue;
        char fname[SEED_MAX_IDENT];
        seed_sym_read(u, u->fns[i].name_sym, fname, sizeof(fname));
        size_t flen = seed_strlen(fname);
        if (!wb_uleb(sec, sizeof(sec), &sp, (uint64_t)flen)) return 0U;
        if (sp + flen + 8U >= sizeof(sec)) return 0U;
        seed_memcpy_s(sec + sp, fname, flen);
        sp += flen;
        wb_put(sec, sizeof(sec), &sp, 0x00U);
        wb_uleb(sec, sizeof(sec), &sp, (uint64_t)g_wasm_fn_map[i]);
    }
    if (!wb_section(out, cap, &pos, 7U, sec, sp)) return 0U;

    /* 6. Code Section (id = 10) */
    size_t cp = 0U;
    if (!wb_uleb(g_wasm_code, sizeof(g_wasm_code), &cp, (uint64_t)total_fns)) return 0U;
    for (uint32_t i = 0U; i < u->fn_count; ++i) {
        if (g_wasm_fn_map[i] < 0) continue;
        seed_memset_s(g_wasm_local_shift, 0U, sizeof(g_wasm_local_shift));
        for (uint32_t li = 0U; li < 64U; ++li) {
            g_wasm_local_struct[li] = UINT32_C(0xFFFFFFFF);
        }
        for (uint32_t pi = 0U; pi < u->fns[i].param_count && pi < 64U; ++pi) {
            uint32_t sl = u->fns[i].params[pi].slot_idx;
            if (sl < u->slot_count && u->slots[sl].type_kind == (uint8_t)SEED_TY_SLICE) {
                g_wasm_local_shift[pi] = wasm_elem_shift(u->slots[sl].pad0);
            }
            if (u->fns[i].params[pi].type_idx < u->type_count &&
                !u->types[u->fns[i].params[pi].type_idx].is_alias) {
                g_wasm_local_struct[pi] = u->fns[i].params[pi].type_idx;
            }
        }
        ctx.cur_st_tmp = fn_st_tmp[i];
        ctx.cur_val_tmp = fn_val_tmp[i];

        size_t bp = 0U;
        uint32_t extra = (fn_max_local[i] > u->fns[i].param_count)
                             ? (fn_max_local[i] - u->fns[i].param_count)
                             : 0U;
        if (extra == 0U) {
            if (!wb_put(g_wasm_body, sizeof(g_wasm_body), &bp, 0x00U)) return 0U;
        } else {
            if (!wb_put(g_wasm_body, sizeof(g_wasm_body), &bp, 0x01U) ||
                !wb_uleb(g_wasm_body, sizeof(g_wasm_body), &bp, (uint64_t)extra) ||
                !wb_put(g_wasm_body, sizeof(g_wasm_body), &bp, 0x7EU)) {
                return 0U;
            }
        }
        /* Prologue: save Arena $sp global 0 if this fn allocates any Arena<N> */
        if (fn_has_arena[i]) {
            if (!wb_put(g_wasm_body, sizeof(g_wasm_body), &bp, 0x23U) ||
                !wb_put(g_wasm_body, sizeof(g_wasm_body), &bp, 0x00U) ||
                !wb_put(g_wasm_body, sizeof(g_wasm_body), &bp, 0x21U) ||
                !wb_uleb(g_wasm_body, sizeof(g_wasm_body), &bp, (uint64_t)fn_sp_local[i])) {
                return 0U;
            }
        }
        if (!emit_stmt_wasm(u, &u->fns[i], &ctx, u->fns[i].body_root, g_wasm_body,
                            sizeof(g_wasm_body), &bp, 0U, true)) {
            return 0U;
        }
        /* Epilogue: restore Arena $sp global 0 (return value stays on top of stack!) */
        if (fn_has_arena[i]) {
            if (!wb_put(g_wasm_body, sizeof(g_wasm_body), &bp, 0x20U) ||
                !wb_uleb(g_wasm_body, sizeof(g_wasm_body), &bp, (uint64_t)fn_sp_local[i]) ||
                !wb_put(g_wasm_body, sizeof(g_wasm_body), &bp, 0x24U) ||
                !wb_put(g_wasm_body, sizeof(g_wasm_body), &bp, 0x00U)) {
                return 0U;
            }
        }
        if (!wb_put(g_wasm_body, sizeof(g_wasm_body), &bp, 0x0BU)) return 0U;
        if (!wb_uleb(g_wasm_code, sizeof(g_wasm_code), &cp, (uint64_t)bp)) return 0U;
        if (cp + bp > sizeof(g_wasm_code)) return 0U;
        seed_memcpy_s(g_wasm_code + cp, g_wasm_body, bp);
        cp += bp;
    }
    if (ctx.need_sym_shr && !emit_wasm_helper_sym_shr(g_wasm_code, sizeof(g_wasm_code), &cp)) return 0U;
    if (ctx.need_mul_shr && !emit_wasm_helper_mul_shr(g_wasm_code, sizeof(g_wasm_code), &cp)) return 0U;
    if (ctx.need_add_sat && !emit_wasm_helper_add_sat(g_wasm_code, sizeof(g_wasm_code), &cp)) return 0U;
    if (ctx.need_sub_sat && !emit_wasm_helper_sub_sat(g_wasm_code, sizeof(g_wasm_code), &cp)) return 0U;
    if (ctx.need_slice) {
        if (!emit_wasm_helper_subslice(g_wasm_code, sizeof(g_wasm_code), &cp)) return 0U;
        if (!emit_wasm_helper_slice_get(&ctx, g_wasm_code, sizeof(g_wasm_code), &cp)) return 0U;
        if (!emit_wasm_helper_slice_set(&ctx, g_wasm_code, sizeof(g_wasm_code), &cp)) return 0U;
        if (!emit_wasm_helper_arena_alloc(&ctx, g_wasm_code, sizeof(g_wasm_code), &cp)) return 0U;
        if (!emit_wasm_helper_slice_copy(&ctx, g_wasm_code, sizeof(g_wasm_code), &cp)) return 0U;
        if (!emit_wasm_helper_slice_load_u32(&ctx, g_wasm_code, sizeof(g_wasm_code), &cp)) return 0U;
        if (!emit_wasm_helper_slice_load_u64(&ctx, g_wasm_code, sizeof(g_wasm_code), &cp)) return 0U;
        if (!emit_wasm_helper_slice_store_n(&ctx, 4U, 0x3EU, g_wasm_code, sizeof(g_wasm_code), &cp)) return 0U;
        if (!emit_wasm_helper_slice_store_n(&ctx, 8U, 0x37U, g_wasm_code, sizeof(g_wasm_code), &cp)) return 0U;
    }
    if (ctx.need_struct) {
        if (!emit_wasm_helper_struct_alloc(&ctx, g_wasm_code, sizeof(g_wasm_code), &cp)) return 0U;
        if (!emit_wasm_helper_field_load(&ctx, g_wasm_code, sizeof(g_wasm_code), &cp)) return 0U;
        if (!emit_wasm_helper_field_store(&ctx, g_wasm_code, sizeof(g_wasm_code), &cp)) return 0U;
    }
    if (!wb_section(out, cap, &pos, 10U, g_wasm_code, cp)) return 0U;
    return pos;
}

size_t seed_emit_wasm(const seed_unit_t *u, uint8_t *out, size_t cap) {
    return seed_emit_wasm_ex(u, out, cap, 0U);
}
