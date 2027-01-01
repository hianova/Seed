/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include <stdlib.h>
#include <sys/wait.h>
#include <unistd.h>

#include "seed_common.h"

static const char *cg_resolve_lean(char *buf, size_t cap) {
    const char *env = getenv("LEAN");
    if (env && env[0] != '\0') return env;
    const char *home = getenv("HOME");
    if (home && home[0] != '\0') {
        int n = snprintf(buf, cap, "%s/.elan/bin/lean", home);
        if (n > 0 && (size_t)n < cap && access(buf, X_OK) == 0) {
            return buf;
        }
    }
    return "lean";
}

/* ============================================================================
 * SEED_CEGAR — Native Zero-Heap Inductive-Deductive CEGAR Engine (v3.1)
 * ============================================================================
 * Converges nature/MATH's three CEGAR pillars directly inside `build/seed`:
 *   1. `seed cegar guard`: Concrete `seed_interp` pool + Z3 QF_BV exact
 *      `(get-value ...)` scar extraction + Pure-GPR 64-bit bitmask stump
 *      scorer (`viol_blocked` -> `train_kept` -> `mdl_cost`) -> Anti-Vacuity
 *      SAT check -> repaired `.seed` + Pure-Init Lean 4 CEGAR certificate.
 *   2. `seed cegar synth`: `.smath` 256-bit synthesis + `seed_interp` 17-point
 *      grid probe refinement + optional E-Graph/WASM TV + Lean audit gate.
 *   3. `seed cegar lean`:  Anti-Lobotomy Lean 4 gate (`E0801..E0804` challenge
 *      signature lock) + optional `--seed` early QF_BV counterexample stop +
 *      real `lean -DwarningAsError=true` check.
 *
 * Strictly zero heap, zero float/double, zero network, NSW-0 clean.
 * ============================================================================ */

#define CEGAR_MAX_SAMPLES   256U
#define CEGAR_SAMPLE_WORDS  4U
#define CEGAR_MAX_CANDS     512U
#define CEGAR_MAX_ROUNDS    8U
#define CEGAR_MAX_SCARS     16U

static seed_unit_t g_cg_unit;
static seed_unit_t g_cg_unit2;
static char g_cg_src[SEED_MAX_SRC];
static char g_cg_out[SEED_MAX_SRC];
static char g_cg_log[32768];
static char g_cg_cert[SEED_MAX_SRC];
static char g_cg_diag[32768];
static uint64_t g_cg_samples[CEGAR_MAX_SAMPLES][SEED_MAX_PARAMS];
static uint8_t g_cg_sample_pass[CEGAR_MAX_SAMPLES];
static uint64_t g_cg_scars[CEGAR_MAX_SCARS][SEED_MAX_PARAMS];
static uint64_t g_cg_cand_masks[CEGAR_MAX_CANDS][CEGAR_SAMPLE_WORDS];
static seed_cegar_atom_t g_cg_cands[CEGAR_MAX_CANDS];
static seed_cegar_atom_t g_cg_chosen[CEGAR_MAX_ROUNDS];

/* --- Pure-GPR Bitmask Scoring Core (from nature/MATH math_cegar_ring0.c) --- */

static uint32_t cg_popcnt64(uint64_t x) {
    x = x - ((x >> 1U) & UINT64_C(0x5555555555555555));
    x = (x & UINT64_C(0x3333333333333333)) + ((x >> 2U) & UINT64_C(0x3333333333333333));
    x = (x + (x >> 4U)) & UINT64_C(0x0F0F0F0F0F0F0F0F);
    return (uint32_t)((x * UINT64_C(0x0101010101010101)) >> 56U);
}

static uint64_t cg_rng(uint64_t *s) {
    *s = *s + UINT64_C(0x9E3779B97F4A7C15);
    uint64_t z = *s;
    z = (z ^ (z >> 30U)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27U)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31U);
}

static void cg_mask_set(uint64_t *words, uint32_t idx) {
    if (idx < CEGAR_MAX_SAMPLES) {
        words[idx >> 6U] |= (UINT64_C(1) << (idx & 63U));
    }
}

static void cg_score_mask(const uint64_t *pred, const uint64_t *viol, const uint64_t *train,
                          uint32_t nwords, uint32_t *out_vb, uint32_t *out_tk) {
    uint32_t vb = 0U, tk = 0U;
    for (uint32_t i = 0U; i < nwords; ++i) {
        uint64_t p = pred[i];
        vb += cg_popcnt64((~p) & viol[i]);
        tk += cg_popcnt64(p & train[i]);
    }
    *out_vb = vb;
    *out_tk = tk;
}

static bool cg_atom_eq(const seed_cegar_atom_t *a, const seed_cegar_atom_t *b) {
    return a->op == b->op && a->p0 == b->p0 && a->p1 == b->p1 &&
           a->is_signed == b->is_signed && a->imm == b->imm;
}

static bool cg_param_is_signed(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t pi) {
    if (!u || !fn || pi >= fn->param_count) return false;
    uint16_t sl = fn->params[pi].slot_idx;
    if (sl >= u->slot_count) return false;
    uint8_t tk = u->slots[sl].type_kind;
    return tk == (uint8_t)SEED_TY_I8 || tk == (uint8_t)SEED_TY_I16 ||
           tk == (uint8_t)SEED_TY_I32 || tk == (uint8_t)SEED_TY_I64 ||
           tk == (uint8_t)SEED_TY_SCALED;
}

static bool cg_eval_atom(const seed_cegar_atom_t *a, const uint64_t *vals) {
    uint64_t v0 = vals[a->p0];
    uint64_t v1 = vals[a->p1];
    switch ((seed_cegar_op_t)a->op) {
    case SEED_CG_NEQ_CONST:
        return v0 != a->imm;
    case SEED_CG_GT_CONST:
        return a->is_signed ? ((int64_t)v0 > (int64_t)a->imm) : (v0 > a->imm);
    case SEED_CG_GE_CONST:
        return a->is_signed ? ((int64_t)v0 >= (int64_t)a->imm) : (v0 >= a->imm);
    case SEED_CG_LT_CONST:
        return a->is_signed ? ((int64_t)v0 < (int64_t)a->imm) : (v0 < a->imm);
    case SEED_CG_LE_CONST:
        return a->is_signed ? ((int64_t)v0 <= (int64_t)a->imm) : (v0 <= a->imm);
    case SEED_CG_LE_PARAM:
        return a->is_signed ? ((int64_t)v0 <= (int64_t)v1) : (v0 <= v1);
    case SEED_CG_LT_PARAM:
        return a->is_signed ? ((int64_t)v0 < (int64_t)v1) : (v0 < v1);
    case SEED_CG_MASK_ZERO:
        return (v0 & a->imm) == UINT64_C(0);
    case SEED_CG_ADD_LE_CONST: {
        uint64_t sum = v0 + v1;
        return (sum <= a->imm) && (sum >= v0);
    }
    default:
        return false;
    }
}

static void cg_push_cand(uint32_t *cnt, uint8_t op, uint8_t p0, uint8_t p1,
                         uint8_t is_signed, uint32_t mdl, uint64_t imm) {
    if (*cnt >= CEGAR_MAX_CANDS) return;
    seed_cegar_atom_t a;
    a.op = op;
    a.p0 = p0;
    a.p1 = p1;
    a.is_signed = is_signed;
    a.mdl_cost = mdl;
    a.imm = imm;
    for (uint32_t i = 0U; i < *cnt; ++i) {
        if (cg_atom_eq(&g_cg_cands[i], &a)) return;
    }
    g_cg_cands[*cnt] = a;
    (*cnt)++;
}

static uint32_t cg_build_candidates(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                    uint32_t scar_cnt) {
    uint32_t cnt = 0U;
    uint32_t np = fn->param_count;
    if (np > SEED_MAX_PARAMS) np = SEED_MAX_PARAMS;

    static const uint64_t kSignedPosBounds[7] = {
        UINT64_C(0x7FFF), UINT64_C(0x7FFFFF), UINT64_C(0x3FFFFFFF),
        UINT64_C(0x7FFFFFFF), UINT64_C(0x7FFFFFFFFFFF),
        UINT64_C(0x1FFFFFFFFFFFFFFF), UINT64_C(0x3FFFFFFFFFFFFFFF)
    };
    static const uint64_t kUnsignedBounds[9] = {
        UINT64_C(63), UINT64_C(255), UINT64_C(65535), UINT64_C(16777215),
        UINT64_C(1073741823), UINT64_C(2147483646), UINT64_C(2147483647),
        UINT64_C(4294967295), UINT64_C(281474976710655)
    };

    for (uint32_t p = 0U; p < np; ++p) {
        bool sgn = cg_param_is_signed(u, fn, p);
        uint8_t ps = sgn ? 1U : 0U;
        if (sgn) {
            cg_push_cand(&cnt, (uint8_t)SEED_CG_NEQ_CONST, (uint8_t)p, 0U, 1U, 2U,
                         UINT64_C(0x8000000000000000));
            cg_push_cand(&cnt, (uint8_t)SEED_CG_GT_CONST, (uint8_t)p, 0U, 1U, 2U,
                         UINT64_C(0x8000000000000000));
            cg_push_cand(&cnt, (uint8_t)SEED_CG_GE_CONST, (uint8_t)p, 0U, 1U, 1U, UINT64_C(0));
            cg_push_cand(&cnt, (uint8_t)SEED_CG_GT_CONST, (uint8_t)p, 0U, 1U, 2U, UINT64_C(0));
            cg_push_cand(&cnt, (uint8_t)SEED_CG_LE_CONST, (uint8_t)p, 0U, 1U, 2U, UINT64_C(0));
            cg_push_cand(&cnt, (uint8_t)SEED_CG_LT_CONST, (uint8_t)p, 0U, 1U, 2U, UINT64_C(0));
            for (uint32_t bi = 0U; bi < 7U; ++bi) {
                uint64_t hi = kSignedPosBounds[bi];
                uint64_t lo = UINT64_C(0) - (hi + UINT64_C(1));
                cg_push_cand(&cnt, (uint8_t)SEED_CG_LE_CONST, (uint8_t)p, 0U, 1U, 3U, hi);
                cg_push_cand(&cnt, (uint8_t)SEED_CG_GE_CONST, (uint8_t)p, 0U, 1U, 3U, lo);
            }
        } else {
            cg_push_cand(&cnt, (uint8_t)SEED_CG_NEQ_CONST, (uint8_t)p, 0U, 0U, 1U, UINT64_C(0));
            for (uint32_t bi = 0U; bi < 9U; ++bi) {
                cg_push_cand(&cnt, (uint8_t)SEED_CG_LE_CONST, (uint8_t)p, 0U, 0U, 3U,
                             kUnsignedBounds[bi]);
            }
            cg_push_cand(&cnt, (uint8_t)SEED_CG_MASK_ZERO, (uint8_t)p, 0U, 0U, 3U, UINT64_C(1));
        }
        for (uint32_t q = p + 1U; q < np; ++q) {
            bool qsgn = cg_param_is_signed(u, fn, q);
            if (sgn == qsgn) {
                cg_push_cand(&cnt, (uint8_t)SEED_CG_LE_PARAM, (uint8_t)p, (uint8_t)q, ps, 2U, 0U);
                cg_push_cand(&cnt, (uint8_t)SEED_CG_LT_PARAM, (uint8_t)p, (uint8_t)q, ps, 2U, 0U);
            }
            if (!sgn && !qsgn) {
                cg_push_cand(&cnt, (uint8_t)SEED_CG_ADD_LE_CONST, (uint8_t)p, (uint8_t)q, 0U, 3U,
                             UINT64_C(2147483646));
                cg_push_cand(&cnt, (uint8_t)SEED_CG_ADD_LE_CONST, (uint8_t)p, (uint8_t)q, 0U, 3U,
                             UINT64_C(1073741823));
                cg_push_cand(&cnt, (uint8_t)SEED_CG_ADD_LE_CONST, (uint8_t)p, (uint8_t)q, 0U, 3U,
                             UINT64_C(4294967295));
                cg_push_cand(&cnt, (uint8_t)SEED_CG_ADD_LE_CONST, (uint8_t)p, (uint8_t)q, 0U, 3U,
                             UINT64_C(0x7FFFFFFFFFFFFFFF));
            }
        }
    }

    /* Scar-derived dynamic atoms */
    for (uint32_t si = 0U; si < scar_cnt; ++si) {
        const uint64_t *cx = g_cg_scars[si];
        for (uint32_t p = 0U; p < np; ++p) {
            bool sgn = cg_param_is_signed(u, fn, p);
            uint64_t v = cx[p];
            cg_push_cand(&cnt, (uint8_t)SEED_CG_NEQ_CONST, (uint8_t)p, 0U, sgn ? 1U : 0U, 4U, v);
            if (sgn) {
                if ((int64_t)v < 0) {
                    cg_push_cand(&cnt, (uint8_t)SEED_CG_GT_CONST, (uint8_t)p, 0U, 1U, 3U, v);
                } else if ((int64_t)v > 0) {
                    cg_push_cand(&cnt, (uint8_t)SEED_CG_LT_CONST, (uint8_t)p, 0U, 1U, 3U, v);
                }
            } else if (v > UINT64_C(0)) {
                cg_push_cand(&cnt, (uint8_t)SEED_CG_LT_CONST, (uint8_t)p, 0U, 0U, 3U, v);
            }
        }
        if (np >= 2U && !cg_param_is_signed(u, fn, 0U) && !cg_param_is_signed(u, fn, 1U)) {
            uint64_t sum = cx[0] + cx[1];
            if (sum >= cx[0] && sum > UINT64_C(0)) {
                cg_push_cand(&cnt, (uint8_t)SEED_CG_ADD_LE_CONST, 0U, 1U, 0U, 5U,
                             sum - UINT64_C(1));
            }
        }
    }
    return cnt;
}

static bool cg_select_best_stump(uint32_t cand_cnt, uint32_t sample_cnt,
                                 const uint64_t *viol_words, const uint64_t *train_words,
                                 const seed_cegar_atom_t *chosen, uint32_t chosen_cnt,
                                 uint32_t *out_idx, uint32_t *out_vb, uint32_t *out_tk) {
    uint32_t nwords = (sample_cnt + 63U) >> 6U;
    if (nwords == 0U) nwords = 1U;
    if (nwords > CEGAR_SAMPLE_WORDS) nwords = CEGAR_SAMPLE_WORDS;

    bool found = false;
    uint32_t best_idx = 0U, best_vb = 0U, best_tk = 0U, best_mdl = UINT32_C(0xFFFFFFFF);
    for (uint32_t ci = 0U; ci < cand_cnt; ++ci) {
        bool dup = false;
        for (uint32_t gi = 0U; gi < chosen_cnt; ++gi) {
            if (cg_atom_eq(&g_cg_cands[ci], &chosen[gi])) { dup = true; break; }
        }
        if (dup) continue;
        for (uint32_t w = 0U; w < CEGAR_SAMPLE_WORDS; ++w) g_cg_cand_masks[ci][w] = UINT64_C(0);
        for (uint32_t si = 0U; si < sample_cnt; ++si) {
            if (cg_eval_atom(&g_cg_cands[ci], g_cg_samples[si])) {
                cg_mask_set(g_cg_cand_masks[ci], si);
            }
        }
        uint32_t vb = 0U, tk = 0U;
        cg_score_mask(g_cg_cand_masks[ci], viol_words, train_words, nwords, &vb, &tk);
        if (vb == 0U || tk == 0U) continue;
        uint32_t mdl = g_cg_cands[ci].mdl_cost;
        bool better = false;
        if (!found) {
            better = true;
        } else if (vb != best_vb) {
            better = (vb > best_vb);
        } else if (tk != best_tk) {
            better = (tk > best_tk);
        } else {
            better = (mdl < best_mdl);
        }
        if (better) {
            found = true;
            best_idx = ci;
            best_vb = vb;
            best_tk = tk;
            best_mdl = mdl;
        }
    }
    if (found) {
        *out_idx = best_idx;
        *out_vb = best_vb;
        *out_tk = best_tk;
    }
    return found;
}

static void cg_put_i64_seed(uint64_t v, seed_buf_t *out) {
    if (v == UINT64_C(0x8000000000000000)) {
        seed_buf_puts(out, "(-9223372036854775807 wrap- 1)");
    } else if ((v >> 63U) != UINT64_C(0)) {
        uint64_t mag = UINT64_C(0) - v;
        seed_buf_puts(out, "(-");
        seed_buf_put_u64(out, mag);
        seed_buf_putc(out, ')');
    } else {
        seed_buf_put_u64(out, v);
    }
}

static void cg_fmt_atom_seed(const seed_cegar_atom_t *a, const seed_unit_t *u,
                             const seed_fn_decl_t *fn, seed_buf_t *out) {
    char p0[SEED_MAX_IDENT], p1[SEED_MAX_IDENT];
    seed_sym_read(u, fn->params[a->p0].name_sym, p0, sizeof(p0));
    p1[0] = '\0';
    if (a->p1 < fn->param_count) seed_sym_read(u, fn->params[a->p1].name_sym, p1, sizeof(p1));
    seed_buf_putc(out, '(');
    switch ((seed_cegar_op_t)a->op) {
    case SEED_CG_NEQ_CONST:
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " != ");
        if (a->is_signed) cg_put_i64_seed(a->imm, out);
        else seed_buf_put_u64(out, a->imm);
        break;
    case SEED_CG_GT_CONST:
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " > ");
        if (a->is_signed) cg_put_i64_seed(a->imm, out);
        else seed_buf_put_u64(out, a->imm);
        break;
    case SEED_CG_GE_CONST:
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " >= ");
        if (a->is_signed) cg_put_i64_seed(a->imm, out);
        else seed_buf_put_u64(out, a->imm);
        break;
    case SEED_CG_LT_CONST:
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " < ");
        if (a->is_signed) cg_put_i64_seed(a->imm, out);
        else seed_buf_put_u64(out, a->imm);
        break;
    case SEED_CG_LE_CONST:
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " <= ");
        if (a->is_signed) cg_put_i64_seed(a->imm, out);
        else seed_buf_put_u64(out, a->imm);
        break;
    case SEED_CG_LE_PARAM:
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " <= ");
        seed_buf_puts(out, p1);
        break;
    case SEED_CG_LT_PARAM:
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " < ");
        seed_buf_puts(out, p1);
        break;
    case SEED_CG_MASK_ZERO:
        seed_buf_puts(out, "(");
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " & ");
        seed_buf_put_u64(out, a->imm);
        seed_buf_puts(out, ") == 0");
        break;
    case SEED_CG_ADD_LE_CONST:
        seed_buf_puts(out, "((");
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " wrap+ ");
        seed_buf_puts(out, p1);
        seed_buf_puts(out, ") <= ");
        seed_buf_put_u64(out, a->imm);
        seed_buf_puts(out, ") && ((");
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " wrap+ ");
        seed_buf_puts(out, p1);
        seed_buf_puts(out, ") >= ");
        seed_buf_puts(out, p0);
        seed_buf_putc(out, ')');
        break;
    default:
        seed_buf_puts(out, "true");
        break;
    }
    seed_buf_putc(out, ')');
}

static void cg_fmt_conj_seed(const seed_cegar_atom_t *guards, uint32_t gcnt,
                             const seed_unit_t *u, const seed_fn_decl_t *fn, seed_buf_t *out) {
    if (gcnt == 0U) {
        seed_buf_puts(out, "true");
        return;
    }
    for (uint32_t i = 0U; i < gcnt; ++i) {
        if (i > 0U) seed_buf_puts(out, " && ");
        cg_fmt_atom_seed(&guards[i], u, fn, out);
    }
}

static void cg_put_i64_lean(uint64_t v, seed_buf_t *out) {
    if ((v >> 63U) != UINT64_C(0)) {
        uint64_t mag = UINT64_C(0) - v;
        seed_buf_puts(out, "(-");
        seed_buf_put_u64(out, mag);
        seed_buf_putc(out, ')');
    } else {
        seed_buf_put_u64(out, v);
    }
}

static void cg_put_u64_hex(uint64_t v, seed_buf_t *out) {
    static const char kHex[17] = "0123456789abcdef";
    seed_buf_puts(out, "0x");
    for (uint32_t s = 0U; s < 16U; ++s) {
        uint32_t sh = (15U - s) * 4U;
        seed_buf_putc(out, kHex[(uint32_t)(v >> sh) & 0xFU]);
    }
}

static void cg_fmt_atom_lean(const seed_cegar_atom_t *a, const seed_unit_t *u,
                             const seed_fn_decl_t *fn, seed_buf_t *out) {
    char p0[SEED_MAX_IDENT], p1[SEED_MAX_IDENT];
    seed_sym_read(u, fn->params[a->p0].name_sym, p0, sizeof(p0));
    p1[0] = '\0';
    if (a->p1 < fn->param_count) seed_sym_read(u, fn->params[a->p1].name_sym, p1, sizeof(p1));
    seed_buf_puts(out, "decide (");
    switch ((seed_cegar_op_t)a->op) {
    case SEED_CG_NEQ_CONST:
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " ≠ ");
        if (a->is_signed) cg_put_i64_lean(a->imm, out);
        else seed_buf_put_u64(out, a->imm);
        break;
    case SEED_CG_GT_CONST:
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " > ");
        if (a->is_signed) cg_put_i64_lean(a->imm, out);
        else seed_buf_put_u64(out, a->imm);
        break;
    case SEED_CG_GE_CONST:
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " ≥ ");
        if (a->is_signed) cg_put_i64_lean(a->imm, out);
        else seed_buf_put_u64(out, a->imm);
        break;
    case SEED_CG_LT_CONST:
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " < ");
        if (a->is_signed) cg_put_i64_lean(a->imm, out);
        else seed_buf_put_u64(out, a->imm);
        break;
    case SEED_CG_LE_CONST:
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " ≤ ");
        if (a->is_signed) cg_put_i64_lean(a->imm, out);
        else seed_buf_put_u64(out, a->imm);
        break;
    case SEED_CG_LE_PARAM:
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " ≤ ");
        seed_buf_puts(out, p1);
        break;
    case SEED_CG_LT_PARAM:
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " < ");
        seed_buf_puts(out, p1);
        break;
    case SEED_CG_MASK_ZERO:
        seed_buf_puts(out, "Nat.land ");
        seed_buf_puts(out, p0);
        seed_buf_putc(out, ' ');
        seed_buf_put_u64(out, a->imm);
        seed_buf_puts(out, " = 0");
        break;
    case SEED_CG_ADD_LE_CONST:
        seed_buf_puts(out, "((");
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " + ");
        seed_buf_puts(out, p1);
        seed_buf_puts(out, ") % 18446744073709551616) ≤ ");
        seed_buf_put_u64(out, a->imm);
        seed_buf_puts(out, " ∧ ((");
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " + ");
        seed_buf_puts(out, p1);
        seed_buf_puts(out, ") % 18446744073709551616) ≥ ");
        seed_buf_puts(out, p0);
        break;
    default:
        seed_buf_puts(out, "True");
        break;
    }
    seed_buf_putc(out, ')');
}

static void cg_emit_lean_cert(const seed_unit_t *u, const seed_fn_decl_t *fn,
                              const char *prop_name, uint32_t scar_cnt,
                              const seed_cegar_atom_t *guards, uint32_t gcnt,
                              const uint64_t *benign_vals, seed_buf_t *out) {
    seed_buf_puts(out, "/- SPDX-License-Identifier: MIT -/\n");
    seed_buf_puts(out, "/- Auto-generated Pure-Init Lean 4 CEGAR certificate by Seed v3.1.0 -/\n");
    seed_buf_puts(out, "namespace SeedCegarCert_");
    seed_buf_puts(out, prop_name);
    seed_buf_puts(out, "\n\ndef cegarGuard");
    for (uint32_t pi = 0U; pi < fn->param_count && pi < SEED_MAX_PARAMS; ++pi) {
        char pn[SEED_MAX_IDENT];
        seed_sym_read(u, fn->params[pi].name_sym, pn, sizeof(pn));
        seed_buf_puts(out, " (");
        seed_buf_puts(out, pn);
        seed_buf_puts(out, cg_param_is_signed(u, fn, pi) ? " : Int)" : " : Nat)");
    }
    seed_buf_puts(out, " : Bool :=\n  ");
    if (gcnt == 0U) {
        seed_buf_puts(out, "true");
    } else {
        for (uint32_t i = 0U; i < gcnt; ++i) {
            if (i > 0U) seed_buf_puts(out, " && ");
            cg_fmt_atom_lean(&guards[i], u, fn, out);
        }
    }
    seed_buf_puts(out, "\n\n");
    for (uint32_t si = 0U; si < scar_cnt; ++si) {
        seed_buf_puts(out, "theorem scar_");
        seed_buf_put_u64(out, (uint64_t)si);
        seed_buf_puts(out, "_blocked : cegarGuard");
        for (uint32_t pi = 0U; pi < fn->param_count && pi < SEED_MAX_PARAMS; ++pi) {
            seed_buf_putc(out, ' ');
            if (cg_param_is_signed(u, fn, pi)) cg_put_i64_lean(g_cg_scars[si][pi], out);
            else seed_buf_put_u64(out, g_cg_scars[si][pi]);
        }
        seed_buf_puts(out, " = false := by decide\n");
    }
    if (benign_vals) {
        seed_buf_puts(out, "theorem benign_witness_kept : cegarGuard");
        for (uint32_t pi = 0U; pi < fn->param_count && pi < SEED_MAX_PARAMS; ++pi) {
            seed_buf_putc(out, ' ');
            if (cg_param_is_signed(u, fn, pi)) cg_put_i64_lean(benign_vals[pi], out);
            else seed_buf_put_u64(out, benign_vals[pi]);
        }
        seed_buf_puts(out, " = true := by decide\n");
    }
    seed_buf_puts(out, "\nend SeedCegarCert_");
    seed_buf_puts(out, prop_name);
    seed_buf_putc(out, '\n');
}

static bool cg_rewrite_prop_source(const char *src, size_t len, const char *prop_name,
                                   const char *guard_expr, seed_buf_t *out) {
    size_t plen = seed_strlen(prop_name);
    size_t pos = 0U;
    size_t open_brace = 0U, close_brace = 0U;
    bool found = false;
    while (pos + 10U < len) {
        if (src[pos] == '/' && src[pos + 1U] == '/') {
            while (pos < len && src[pos] != '\n') pos++;
            continue;
        }
        if (pos + 8U < len &&
            src[pos] == 'p' && src[pos + 1U] == 'r' && src[pos + 2U] == 'o' &&
            src[pos + 3U] == 'p' && src[pos + 4U] == 'e' && src[pos + 5U] == 'r' &&
            src[pos + 6U] == 't' && src[pos + 7U] == 'y' &&
            (src[pos + 8U] == ' ' || src[pos + 8U] == '\t')) {
            size_t j = pos + 8U;
            while (j < len && (src[j] == ' ' || src[j] == '\t')) j++;
            if (j < len && src[j] == '"') {
                j++;
                size_t ns = j;
                while (j < len && src[j] != '"') j++;
                if (j - ns == plen) {
                    bool eq = true;
                    for (size_t k = 0U; k < plen; ++k) {
                        if (src[ns + k] != prop_name[k]) { eq = false; break; }
                    }
                    if (eq) {
                        while (j < len && src[j] != '{') j++;
                        if (j < len) {
                            open_brace = j;
                            uint32_t depth = 1U;
                            j++;
                            bool instr = false;
                            while (j < len && depth > 0U) {
                                if (instr) {
                                    if (src[j] == '\\' && j + 1U < len) { j += 2U; continue; }
                                    if (src[j] == '"') instr = false;
                                } else if (src[j] == '/' && j + 1U < len && src[j + 1U] == '/') {
                                    while (j < len && src[j] != '\n') j++;
                                    continue;
                                } else if (src[j] == '"') {
                                    instr = true;
                                } else if (src[j] == '{') {
                                    depth++;
                                } else if (src[j] == '}') {
                                    depth--;
                                    if (depth == 0U) { close_brace = j; found = true; break; }
                                }
                                j++;
                            }
                        }
                    }
                }
            }
            if (found) break;
        }
        pos++;
    }
    if (!found) return false;
    for (size_t i = 0U; i <= open_brace; ++i) seed_buf_putc(out, src[i]);
    seed_buf_puts(out, "\n    if ");
    seed_buf_puts(out, guard_expr);
    seed_buf_puts(out, " {\n");
    for (size_t i = open_brace + 1U; i < close_brace; ++i) {
        if (src[i] == '\n') {
            seed_buf_putc(out, '\n');
            if (i + 1U < close_brace && src[i + 1U] != '\n') seed_buf_puts(out, "    ");
        } else {
            seed_buf_putc(out, src[i]);
        }
    }
    seed_buf_puts(out, "\n    }\n");
    for (size_t i = close_brace; i < len; ++i) seed_buf_putc(out, src[i]);
    return !out->overflow;
}

static bool cg_write_file(const char *path, const char *data, size_t len) {
    FILE *fp = fopen(path, "wb");
    if (!fp) return false;
    size_t w = fwrite(data, 1U, len, fp);
    fclose(fp);
    return w == len;
}

static size_t cg_read_file(const char *path, char *buf, size_t cap) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return 0U;
    size_t n = fread(buf, 1U, cap - 1U, fp);
    fclose(fp);
    buf[n] = '\0';
    return n;
}

int seed_cegar_guard_to_buf(const char *in_path, const char *prop_name, uint32_t max_rounds,
                            const char *out_path, const char *cert_path, seed_buf_t *log_out) {
    if (!in_path || !log_out) return 1;
    if (max_rounds == 0U || max_rounds > CEGAR_MAX_ROUNDS) max_rounds = CEGAR_MAX_ROUNDS;

    if (!seed_parse_file_with_imports(&g_cg_unit, in_path) || g_cg_unit.diag_count > 0U ||
        !seed_air_check_and_erase(&g_cg_unit) || g_cg_unit.diag_count > 0U) {
        seed_diag_format_agent(&g_cg_unit, log_out);
        return 2;
    }

    int32_t prop_fi = -1;
    char target_name[SEED_MAX_IDENT];
    target_name[0] = '\0';
    for (uint32_t fi = 0U; fi < g_cg_unit.fn_count; ++fi) {
        if (!g_cg_unit.fns[fi].is_prop) continue;
        char pn[SEED_MAX_IDENT];
        seed_sym_read(&g_cg_unit, g_cg_unit.fns[fi].recv_sym, pn, sizeof(pn));
        if (!prop_name || seed_streq(pn, prop_name)) {
            prop_fi = (int32_t)fi;
            seed_strcpy_s(target_name, sizeof(target_name), pn);
            break;
        }
    }
    if (prop_fi < 0) {
        seed_buf_puts(log_out, "CEGAR_GUARD_FAIL reason=property_not_found\n");
        return 2;
    }

    const seed_fn_decl_t *fn = &g_cg_unit.fns[(uint32_t)prop_fi];
    uint32_t np = fn->param_count;
    if (np > SEED_MAX_PARAMS) np = SEED_MAX_PARAMS;

    /* 1. Seed concrete sample pool via zero-clang SDAG interpreter */
    static const uint64_t kEdges[10] = {
        UINT64_C(0), UINT64_C(1), UINT64_C(2), UINT64_C(7), UINT64_C(42),
        UINT64_C(1000), UINT64_C(1073741823), UINT64_C(2147483647),
        UINT64_C(0xFFFFFFFFFFFFFFFF), UINT64_C(0x8000000000000000)
    };
    uint64_t rng = UINT64_C(0xCE6A000310000001);
    uint32_t sample_cnt = 0U;
    uint64_t train_init[CEGAR_SAMPLE_WORDS] = {0};
    uint64_t viol_init[CEGAR_SAMPLE_WORDS] = {0};
    bool has_benign = false;
    uint64_t benign_witness[SEED_MAX_PARAMS] = {0};

    for (uint32_t si = 0U; si < 96U && sample_cnt < CEGAR_MAX_SAMPLES - CEGAR_MAX_SCARS; ++si) {
        for (uint32_t pi = 0U; pi < np; ++pi) {
            bool sgn = cg_param_is_signed(&g_cg_unit, fn, pi);
            uint64_t v = UINT64_C(0);
            if (si < 10U) {
                v = kEdges[si];
            } else if (si < 32U) {
                uint64_t r = cg_rng(&rng);
                v = sgn ? (r & UINT64_C(0xFFFF)) : (r & UINT64_C(0xFFFFF));
            } else if (si < 56U) {
                uint64_t r = cg_rng(&rng);
                v = sgn ? (UINT64_C(0) - (r & UINT64_C(0xFFFF))) : (r & UINT64_C(0x3FFFFFFF));
            } else {
                v = cg_rng(&rng);
            }
            g_cg_samples[sample_cnt][pi] = v;
        }
        bool passed = false;
        if (seed_interp_eval_prop(&g_cg_unit, (uint32_t)prop_fi, g_cg_samples[sample_cnt], np,
                                  &passed)) {
            g_cg_sample_pass[sample_cnt] = passed ? 1U : 0U;
            if (passed) {
                cg_mask_set(train_init, sample_cnt);
                if (!has_benign) {
                    has_benign = true;
                    for (uint32_t pi = 0U; pi < np; ++pi) {
                        benign_witness[pi] = g_cg_samples[sample_cnt][pi];
                    }
                }
            } else {
                cg_mask_set(viol_init, sample_cnt);
            }
            sample_cnt++;
        }
    }

    uint64_t train_active[CEGAR_SAMPLE_WORDS];
    uint64_t viol_active[CEGAR_SAMPLE_WORDS];
    for (uint32_t w = 0U; w < CEGAR_SAMPLE_WORDS; ++w) {
        train_active[w] = train_init[w];
        viol_active[w] = viol_init[w];
    }

    /* 2. Inductive-Deductive CEGAR loop */
    uint32_t chosen_cnt = 0U;
    uint32_t scar_cnt = 0U;
    uint32_t rounds_used = 0U;
    bool proved = false;

    for (uint32_t r = 0U; r <= max_rounds; ++r) {
        seed_smt_prop_res_t res;
        int32_t st = seed_smt_prove_prop_guarded(&g_cg_unit, (uint32_t)prop_fi, g_cg_chosen,
                                                 chosen_cnt, &res);
        if (st == 0) {
            bool sat = seed_smt_guard_is_sat(&g_cg_unit, (uint32_t)prop_fi, g_cg_chosen, chosen_cnt);
            if (!sat) {
                seed_buf_puts(log_out, "CEGAR_GUARD_FAIL reason=vacuous_guard\n");
                return 2;
            }
            proved = true;
            break;
        }
        if (st != 1 || r == max_rounds || chosen_cnt >= CEGAR_MAX_ROUNDS) {
            seed_buf_puts(log_out, "CEGAR_GUARD_FAIL reason=");
            seed_buf_puts(log_out, (st == 2) ? "smt_unknown\n" : "max_rounds_exceeded\n");
            return 2;
        }
        rounds_used++;

        /* Record Z3 counterexample scar */
        uint32_t sidx = sample_cnt;
        if (scar_cnt < CEGAR_MAX_SCARS) {
            for (uint32_t pi = 0U; pi < np; ++pi) g_cg_scars[scar_cnt][pi] = res.cx_vals[pi];
            scar_cnt++;
        }
        bool interp_passed = true;
        bool interp_ok = seed_interp_eval_prop(&g_cg_unit, (uint32_t)prop_fi, res.cx_vals, np,
                                               &interp_passed);
        if (sidx < CEGAR_MAX_SAMPLES) {
            for (uint32_t pi = 0U; pi < np; ++pi) g_cg_samples[sidx][pi] = res.cx_vals[pi];
            g_cg_sample_pass[sidx] = 0U;
            cg_mask_set(viol_active, sidx);
            sample_cnt++;
        }
        seed_buf_puts(log_out, "CEGAR_ROUND r=");
        seed_buf_put_u64(log_out, (uint64_t)r);
        seed_buf_puts(log_out, " status=SCAR cx=(");
        for (uint32_t pi = 0U; pi < np; ++pi) {
            if (pi > 0U) seed_buf_puts(log_out, ",");
            cg_put_u64_hex(res.cx_vals[pi], log_out);
        }
        seed_buf_puts(log_out, ") interp_confirmed=");
        seed_buf_puts(log_out, (interp_ok && !interp_passed) ? "1\n" : "0\n");

        /* Build candidates & select best bitmask stump */
        uint32_t cand_cnt = cg_build_candidates(&g_cg_unit, fn, scar_cnt);
        uint32_t best_idx = 0U, best_vb = 0U, best_tk = 0U;
        if (!cg_select_best_stump(cand_cnt, sample_cnt, viol_active, train_active,
                                  g_cg_chosen, chosen_cnt, &best_idx, &best_vb, &best_tk)) {
            seed_buf_puts(log_out, "CEGAR_GUARD_FAIL reason=no_separating_stump\n");
            return 2;
        }
        g_cg_chosen[chosen_cnt] = g_cg_cands[best_idx];
        chosen_cnt++;
        for (uint32_t w = 0U; w < CEGAR_SAMPLE_WORDS; ++w) {
            viol_active[w] &= g_cg_cand_masks[best_idx][w];
            train_active[w] &= g_cg_cand_masks[best_idx][w];
        }
        seed_buf_puts(log_out, "CEGAR_PICK r=");
        seed_buf_put_u64(log_out, (uint64_t)r);
        seed_buf_puts(log_out, " guard=");
        cg_fmt_atom_seed(&g_cg_chosen[chosen_cnt - 1U], &g_cg_unit, fn, log_out);
        seed_buf_puts(log_out, " viol_blocked=");
        seed_buf_put_u64(log_out, (uint64_t)best_vb);
        seed_buf_puts(log_out, " train_kept=");
        seed_buf_put_u64(log_out, (uint64_t)best_tk);
        seed_buf_putc(log_out, '\n');
    }

    if (!proved) return 2;

    /* Find a benign sample satisfying ALL chosen guards for Lean cert witness */
    uint64_t *bw_ptr = NULL;
    for (uint32_t si = 0U; si < sample_cnt; ++si) {
        if (!g_cg_sample_pass[si]) continue;
        bool ok = true;
        for (uint32_t gi = 0U; gi < chosen_cnt; ++gi) {
            if (!cg_eval_atom(&g_cg_chosen[gi], g_cg_samples[si])) { ok = false; break; }
        }
        if (ok) {
            for (uint32_t pi = 0U; pi < np; ++pi) benign_witness[pi] = g_cg_samples[si][pi];
            bw_ptr = benign_witness;
            break;
        }
    }

    char gexpr[2048];
    seed_buf_t gb;
    seed_buf_init(&gb, gexpr, sizeof(gexpr));
    cg_fmt_conj_seed(g_cg_chosen, chosen_cnt, &g_cg_unit, fn, &gb);

    if (out_path) {
        size_t slen = cg_read_file(in_path, g_cg_src, sizeof(g_cg_src));
        if (slen == 0U) {
            seed_buf_puts(log_out, "E0100 cegar-guard:0 cannot reread source\n");
            return 1;
        }
        seed_buf_t ob;
        seed_buf_init(&ob, g_cg_out, sizeof(g_cg_out));
        if (!cg_rewrite_prop_source(g_cg_src, slen, target_name, gexpr, &ob) ||
            !cg_write_file(out_path, g_cg_out, ob.len)) {
            seed_buf_puts(log_out, "CEGAR_GUARD_FAIL reason=rewrite_failed\n");
            return 2;
        }
    }

    if (cert_path) {
        seed_buf_t cb;
        seed_buf_init(&cb, g_cg_cert, sizeof(g_cg_cert));
        cg_emit_lean_cert(&g_cg_unit, fn, target_name, scar_cnt, g_cg_chosen, chosen_cnt,
                          bw_ptr, &cb);
        if (cb.overflow || !cg_write_file(cert_path, g_cg_cert, cb.len)) {
            seed_buf_puts(log_out, "CEGAR_GUARD_FAIL reason=cert_write_failed\n");
            return 2;
        }
    }

    seed_buf_puts(log_out, "CEGAR_GUARD_OK prop=");
    seed_buf_puts(log_out, target_name);
    seed_buf_puts(log_out, " rounds=");
    seed_buf_put_u64(log_out, (uint64_t)rounds_used);
    seed_buf_puts(log_out, " scars=");
    seed_buf_put_u64(log_out, (uint64_t)scar_cnt);
    seed_buf_puts(log_out, " guards=");
    seed_buf_put_u64(log_out, (uint64_t)chosen_cnt);
    seed_buf_puts(log_out, " expr=\"");
    seed_buf_puts(log_out, gexpr);
    seed_buf_puts(log_out, "\" anti_vacuity=SAT\n");
    return 0;
}

static void cg_extract_err_code(const char *diag, char out_code[16]) {
    out_code[0] = '\0';
    for (size_t i = 0U; diag[i] != '\0'; ++i) {
        if (diag[i] == 'E' && diag[i + 1U] >= '0' && diag[i + 1U] <= '9' &&
            diag[i + 2U] >= '0' && diag[i + 2U] <= '9' &&
            diag[i + 3U] >= '0' && diag[i + 3U] <= '9' &&
            diag[i + 4U] >= '0' && diag[i + 4U] <= '9') {
            for (size_t k = 0U; k < 5U; ++k) out_code[k] = diag[i + k];
            out_code[5] = '\0';
            return;
        }
    }
    seed_strcpy_s(out_code, 16U, "AUDIT_ERR");
}

int seed_cegar_lean_to_buf(const char *chal_path, const char *cand_path, const char *seed_path,
                           uint64_t max_bloat, seed_buf_t *log_out) {
    if (!chal_path || !cand_path || !log_out) return 1;
    if (max_bloat == UINT64_C(0)) max_bloat = UINT64_C(2500);

    /* Stage A: Anti-Lobotomy & Pure-Init Lean audit */
    seed_buf_t ab;
    seed_buf_init(&ab, g_cg_diag, sizeof(g_cg_diag));
    uint32_t viols = 0U;
    uint64_t thms = UINT64_C(0);
    if (!seed_audit_lean_check(cand_path, chal_path, max_bloat, &ab, &viols, &thms) || viols > 0U) {
        char code[16];
        cg_extract_err_code(g_cg_diag, code);
        seed_buf_puts(log_out, "CEGAR_LEAN_FAIL stage=audit code=");
        seed_buf_puts(log_out, code);
        seed_buf_puts(log_out, " violations=");
        seed_buf_put_u64(log_out, (uint64_t)viols);
        seed_buf_putc(log_out, '\n');
        seed_buf_puts(log_out, g_cg_diag);
        return 2;
    }

    /* Stage B: Optional twin .seed QF_BV early refutation */
    if (seed_path) {
        if (!seed_parse_file_with_imports(&g_cg_unit, seed_path) || g_cg_unit.diag_count > 0U ||
            !seed_air_check_and_erase(&g_cg_unit) || g_cg_unit.diag_count > 0U) {
            seed_buf_puts(log_out, "CEGAR_LEAN_FAIL stage=prove code=SEED_CHECK_ERR\n");
            seed_diag_format_agent(&g_cg_unit, log_out);
            return 2;
        }
        for (uint32_t fi = 0U; fi < g_cg_unit.fn_count; ++fi) {
            if (!g_cg_unit.fns[fi].is_prop) continue;
            seed_smt_prop_res_t res;
            int32_t st = seed_smt_prove_prop_guarded(&g_cg_unit, fi, NULL, 0U, &res);
            if (st == 1) {
                char pn[SEED_MAX_IDENT];
                seed_sym_read(&g_cg_unit, g_cg_unit.fns[fi].recv_sym, pn, sizeof(pn));
                seed_buf_puts(log_out, "CEGAR_LEAN_FAIL stage=prove code=REFUTED prop=");
                seed_buf_puts(log_out, pn[0] ? pn : "unnamed");
                seed_buf_puts(log_out, " scar=(");
                for (uint32_t pi = 0U; pi < res.param_count && pi < SEED_MAX_PARAMS; ++pi) {
                    if (pi > 0U) seed_buf_putc(log_out, ',');
                    cg_put_u64_hex(res.cx_vals[pi], log_out);
                }
                seed_buf_puts(log_out, ")\n");
                return 2;
            }
        }
    }

    /* Stage C: Real Lean 4 typecheck */
    char lean_buf[512];
    const char *lean_bin = cg_resolve_lean(lean_buf, sizeof(lean_buf));
    char cmd[1024];
    snprintf(cmd, sizeof(cmd), "%s -DwarningAsError=true \"%s\" 2>&1", lean_bin, cand_path);
    FILE *pp = popen(cmd, "r");
    if (!pp) {
        seed_buf_puts(log_out, "CEGAR_LEAN_FAIL stage=lean code=EXEC_ERR\n");
        return 1;
    }
    char lbuf[1024];
    size_t ln = fread(lbuf, 1U, sizeof(lbuf) - 1U, pp);
    lbuf[ln] = '\0';
    int rc = pclose(pp);
    if (rc == -1 || !WIFEXITED(rc) || WEXITSTATUS(rc) != 0) {
        seed_buf_puts(log_out, "CEGAR_LEAN_FAIL stage=lean code=LEAN_ERR msg=");
        for (size_t i = 0U; i < ln && i < 512U; ++i) {
            seed_buf_putc(log_out, (lbuf[i] == '\n' || lbuf[i] == '\r') ? ' ' : lbuf[i]);
        }
        seed_buf_putc(log_out, '\n');
        return 2;
    }

    seed_buf_puts(log_out, "CEGAR_LEAN_OK file=");
    seed_buf_puts(log_out, cand_path);
    seed_buf_puts(log_out, " challenge=");
    seed_buf_puts(log_out, chal_path);
    seed_buf_puts(log_out, " theorems=");
    seed_buf_put_u64(log_out, thms);
    seed_buf_puts(log_out, " violations=0\n");
    return 0;
}

static int cg_synth_cli(uint32_t argc, char **argv) {
    if (argc < 2U) {
        puts("Usage: seed cegar synth <spec.smath> -o <out.seed> [--lean-cert <c.lean>] [--challenge <s.lean>] [--egraph] [--verify-tv] [--check-lean]");
        return 1;
    }
    const char *in_path = argv[1];
    const char *out_path = NULL;
    const char *cert_path = NULL;
    const char *chal_path = NULL;
    bool use_egraph = false, verify_tv = false, check_lean = false;
    for (uint32_t i = 2U; i < argc; ++i) {
        if (seed_streq(argv[i], "-o") && i + 1U < argc) { out_path = argv[++i]; }
        else if (seed_streq(argv[i], "--lean-cert") && i + 1U < argc) { cert_path = argv[++i]; }
        else if (seed_streq(argv[i], "--challenge") && i + 1U < argc) { chal_path = argv[++i]; }
        else if (seed_streq(argv[i], "--egraph")) { use_egraph = true; }
        else if (seed_streq(argv[i], "--verify-tv")) { verify_tv = true; }
        else if (seed_streq(argv[i], "--check-lean")) { check_lean = true; }
    }
    if (!out_path) {
        fputs("ERROR: seed cegar synth requires -o <out.seed>\n", stderr);
        return 1;
    }
    seed_buf_t lb;
    seed_buf_init(&lb, g_cg_log, sizeof(g_cg_log));
    uint32_t kernels = 0U, probes = 0U, refines = 0U;
    if (!seed_synth_run_cegar(in_path, out_path, cert_path, &kernels, &probes, &refines, &lb)) {
        fputs(g_cg_log, stderr);
        return 2;
    }
    fputs(g_cg_log, stdout);

    if (!seed_parse_file_with_imports(&g_cg_unit, out_path) || g_cg_unit.diag_count > 0U ||
        !seed_air_check_and_erase(&g_cg_unit) || g_cg_unit.diag_count > 0U) {
        fputs("CEGAR_SYNTH_FAIL reason=check_failed\n", stderr);
        return 2;
    }
    int test_rc = 1;
    if (!seed_interp_test_unit(&g_cg_unit, &test_rc) || test_rc != 0) {
        fputs("CEGAR_SYNTH_FAIL reason=kat_failed\n", stderr);
        return 2;
    }

    uint32_t eg_ok = 0U, tv_ok = 0U;
    if (use_egraph) {
        g_cg_unit2 = g_cg_unit;
        seed_egraph_stats_t st;
        if (!seed_egraph_optimize(&g_cg_unit2, 8U, NULL, &st)) {
            fputs("CEGAR_SYNTH_FAIL reason=egraph_failed\n", stderr);
            return 2;
        }
        uint32_t ep = 0U, es = 0U, er = 0U;
        if (!seed_smt_verify_egraph_equiv(&g_cg_unit, &g_cg_unit2, &ep, &es, &er) || er > 0U) {
            fprintf(stderr, "CEGAR_SYNTH_FAIL reason=egraph_smt_refuted refuted=%u\n", er);
            return 2;
        }
        seed_buf_t sb;
        seed_buf_init(&sb, g_cg_src, sizeof(g_cg_src));
        if (!seed_lens_emit_seed(&g_cg_unit2, &sb) || !cg_write_file(out_path, g_cg_src, sb.len)) {
            fputs("CEGAR_SYNTH_FAIL reason=emit_opt_failed\n", stderr);
            return 2;
        }
        g_cg_unit = g_cg_unit2;
        eg_ok = 1U;
    }

    if (verify_tv) {
        uint32_t wp = 0U, ws = 0U, wr = 0U;
        if (!seed_smt_verify_wasm_equiv(&g_cg_unit, &wp, &ws, &wr) || wr > 0U) {
            fprintf(stderr, "CEGAR_SYNTH_FAIL reason=wasm_tv_refuted refuted=%u\n", wr);
            return 2;
        }
        tv_ok = 1U;
    }

    if (cert_path) {
        seed_buf_t ab;
        seed_buf_init(&ab, g_cg_diag, sizeof(g_cg_diag));
        uint32_t viols = 0U;
        uint64_t thms = UINT64_C(0);
        if (!seed_audit_lean_check(cert_path, chal_path, UINT64_C(2500), &ab, &viols, &thms) ||
            viols > 0U) {
            fputs(g_cg_diag, stderr);
            return 2;
        }
        if (check_lean) {
            char lean_buf[512];
            const char *lean_bin = cg_resolve_lean(lean_buf, sizeof(lean_buf));
            char cmd[1024];
            snprintf(cmd, sizeof(cmd), "%s -DwarningAsError=true \"%s\"", lean_bin, cert_path);
            int rc = system(cmd);
            if (rc == -1 || !WIFEXITED(rc) || WEXITSTATUS(rc) != 0) {
                fputs("CEGAR_SYNTH_FAIL reason=lean_check_failed\n", stderr);
                return 2;
            }
        }
    }

    printf("CEGAR_SYNTH_OK kernels=%u probes=%u refines=%u egraph=%u tv=%u audit=0\n",
           kernels, probes, refines, eg_ok, tv_ok);
    return 0;
}

int seed_cegar_cli_main(uint32_t argc, char **argv) {
    if (argc < 2U) {
        puts("Usage:");
        puts("  seed cegar guard <in.seed> [--prop <name>] [-o <out.seed>] [--lean-cert <c.lean>] [--max-rounds N]");
        puts("  seed cegar synth <spec.smath> -o <out.seed> [--lean-cert <c.lean>] [--challenge <s.lean>] [--egraph] [--verify-tv] [--check-lean]");
        puts("  seed cegar lean <challenge.lean> --candidate <proof.lean> [--seed <twin.seed>] [--max-bloat N]");
        return 1;
    }
    const char *sub = argv[1];
    if (seed_streq(sub, "guard")) {
        if (argc < 3U) return 1;
        const char *in_path = argv[2];
        const char *prop_name = NULL;
        const char *out_path = NULL;
        const char *cert_path = NULL;
        uint32_t max_rounds = CEGAR_MAX_ROUNDS;
        for (uint32_t i = 3U; i + 1U < argc; ++i) {
            if (seed_streq(argv[i], "--prop")) { prop_name = argv[++i]; }
            else if (seed_streq(argv[i], "-o")) { out_path = argv[++i]; }
            else if (seed_streq(argv[i], "--lean-cert")) { cert_path = argv[++i]; }
            else if (seed_streq(argv[i], "--max-rounds")) {
                long r = strtol(argv[++i], NULL, 10);
                if (r > 0L && r <= (long)CEGAR_MAX_ROUNDS) max_rounds = (uint32_t)r;
            }
        }
        seed_buf_t lb;
        seed_buf_init(&lb, g_cg_log, sizeof(g_cg_log));
        int rc = seed_cegar_guard_to_buf(in_path, prop_name, max_rounds, out_path, cert_path, &lb);
        fputs(g_cg_log, stdout);
        return rc;
    }
    if (seed_streq(sub, "synth")) {
        return cg_synth_cli(argc - 1U, argv + 1);
    }
    if (seed_streq(sub, "lean")) {
        if (argc < 3U) return 1;
        const char *chal_path = argv[2];
        const char *cand_path = NULL;
        const char *seed_path = NULL;
        uint64_t max_bloat = UINT64_C(2500);
        for (uint32_t i = 3U; i + 1U < argc; ++i) {
            if (seed_streq(argv[i], "--candidate")) { cand_path = argv[++i]; }
            else if (seed_streq(argv[i], "--seed")) { seed_path = argv[++i]; }
            else if (seed_streq(argv[i], "--max-bloat")) {
                max_bloat = (uint64_t)strtoull(argv[++i], NULL, 10);
            }
        }
        if (!cand_path) {
            fputs("ERROR: seed cegar lean requires --candidate <proof.lean>\n", stderr);
            return 1;
        }
        seed_buf_t lb;
        seed_buf_init(&lb, g_cg_log, sizeof(g_cg_log));
        int rc = seed_cegar_lean_to_buf(chal_path, cand_path, seed_path, max_bloat, &lb);
        fputs(g_cg_log, stdout);
        return rc;
    }
    fprintf(stderr, "ERROR: unknown seed cegar subcommand `%s`\n", sub);
    return 1;
}
