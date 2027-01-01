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
        n->op == SEED_OP_CMP_EQ || n->op == SEED_OP_CMP_NE || n->op == SEED_OP_CMP_LT ||
        n->op == SEED_OP_CMP_LE || n->op == SEED_OP_CMP_GT || n->op == SEED_OP_CMP_GE) {
        return expr_is_secret(u, n->a, depth + 1U) || expr_is_secret(u, n->b, depth + 1U);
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
        check_node(u, fn_idx, n->b, next_lane, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, el, next_lane, depth + 1U, magic_used, local_stack_bytes);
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
            check_node(u, fn_idx, arm->b, in_lane_branch, depth + 1U, magic_used,
                       local_stack_bytes);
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
        nt->ty = SEED_TY_U64;
        nt->bw = 64U;
        nt->is_secret = g_node_ty[n->a].is_secret;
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
                             seed_streq(cname, "host_stdout_write");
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
            record_edge(u, fn_idx, (uint32_t)callee);
            if ((uint32_t)callee == fn_idx) {
                seed_add_diag(u, 601U, fn->line, fname, "unbounded recursion banned",
                              "use step(N) with const fuel");
            }
            inferred_from_slot(u, u->fns[callee].ret_slot, nt);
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
    case SEED_OP_SLICE_STORE_U32: {
        check_node(u, fn_idx, n->a, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->c, in_lane_branch, depth + 1U, magic_used, local_stack_bytes);
        if ((g_node_ty[n->a].ty == SEED_TY_SLICE || g_node_ty[n->a].ty == SEED_TY_ARENA) &&
            !g_node_ty[n->a].is_mut) {
            seed_add_diag(u, 304U, fn->line, fname,
                          "immutable Slice<u8> in slice_store_u32_le",
                          "mark parameter/local mut");
        }
        if (g_node_ty[n->b].is_secret) {
            seed_add_diag(u, 203U, fn->line, fname,
                          "Secret<T> offset in slice_store_u32_le", "use public offset");
        }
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
        check_node(u, fn_idx, n->a, in_lane_branch, next_depth, magic_used, local_stack_bytes);
        check_node(u, fn_idx, n->b, in_lane_branch, next_depth, magic_used, local_stack_bytes);
        if (n->op == SEED_OP_ASSIGN) {
            if (n->a > 0U && n->a < u->skel_count && u->skel[n->a].op == SEED_OP_BVAR &&
                u->skel[n->a].a < 64U) {
                if (g_node_ty[n->b].is_secret) g_local_ty[u->skel[n->a].a].is_secret = 1U;
                if (g_node_ty[n->b].is_lane) g_local_ty[u->skel[n->a].a].is_lane = 1U;
            }
            *nt = g_node_ty[n->b];
        } else if (n->op == SEED_OP_MUX) {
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
        acc->lin_ops++;
        break;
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
        acc->nl_ops++;
        walk_fn_phase(u, n->a, nd, acc);
        walk_fn_phase(u, n->b, nd, acc);
        return;
    case SEED_OP_SLICE_STORE_U32:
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

    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        seed_fn_decl_t *fn = &u->fns[fi];
        char fname[SEED_MAX_IDENT];
        seed_sym_read(u, fn->name_sym, fname, sizeof(fname));
        seed_memset_s(g_local_ty, 0U, sizeof(g_local_ty));
        for (uint32_t pi = 0U; pi < fn->param_count && pi < 64U; ++pi) {
            inferred_from_slot(u, fn->params[pi].slot_idx, &g_local_ty[pi]);
            g_local_ty[pi].is_mut = fn->params[pi].is_mut ? 1U : 0U;
            if (fn->params[pi].type_idx != UINT32_C(0xFFFFFFFF)) {
                g_local_ty[pi].type_idx = fn->params[pi].type_idx;
            }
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
        fn->stack_est = 64U + (fn->param_count * 16U) + local_stack_bytes;
        if (fn->stack_est > SEED_MAX_RING0_STACK) {
            seed_add_diag(u, 601U, fn->line, fname, "stack > 8192B", "shrink local cells");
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

    seed_sdag_compute_hashes(u);
    return u->diag_count == 0U;
}
