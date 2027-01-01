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
 * Unified Inductive-Deductive CEGAR & Basis-Discovery Engine (v3.1/v4.0/v5.0):
 *   1. `seed cegar guard`: Concrete `seed_interp` pool + Z3 QF_BV exact
 *      `(get-value ...)` scar extraction + Pure-GPR 64-bit bitmask stump
 *      scorer (`viol_blocked` -> `train_kept` -> `mdl_cost`) -> Anti-Vacuity
 *      SAT check -> repaired `.seed` + Pure-Init Lean 4 CEGAR certificate.
 *   2. `seed cegar synth`: `.smath` 256-bit synthesis + `seed_interp` 17-point
 *      grid probe refinement + optional E-Graph/WASM TV + Lean audit gate.
 *   3. `seed cegar lean`:  Anti-Lobotomy Lean 4 gate (`E0801..E0804` challenge
 *      signature lock) + optional `--seed` early QF_BV counterexample stop +
 *      real `lean -DwarningAsError=true` check.
 *   4. `seed basis`:       Shares the exact sample/scar/bitmask core above to
 *      detect 1D geometric obstruction (`BASIS_OBSTRUCTION`) and synthesize
 *      2-variable lifted features (`parity`, `diff-eq`, `diag-sum`, `norm-le`).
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

/* --- Shared Pure-GPR Bitmask Scoring Core --- */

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

/* ============================================================================
 * Unified `seed basis` Obstruction-Driven Automatic Basis Discovery (v4.0/v5.0)
 * Reuses g_cg_unit, g_cg_samples, g_cg_scars, cg_popcnt64, cg_rng, cg_mask_set,
 * cg_param_is_signed, cg_eval_atom, cg_atom_eq, cg_rewrite_prop_source, etc.
 * ============================================================================ */

#define BASIS_MAX_BASE_ROUNDS 6U
#define BASIS_MAX_LIFT_CANDS  256U
#define BASIS_MDL_SCAR_W      64U
#define BASIS_NORM_SAFE_S     UINT64_C(0xB504F333)

typedef enum {
    BS_LIFT_PARITY = 0,
    BS_LIFT_DIFF_EQ,
    BS_LIFT_DIAG_SUM,
    BS_LIFT_NORM_LE
} bs_lift_kind_t;

typedef struct {
    uint8_t kind;
    uint8_t p0;
    uint8_t p1;
    uint8_t is_signed;
    uint32_t mdl_cost;
    uint64_t bound;
    uint64_t scale;
} bs_lift_t;

static char g_bs_probe[4096];
static bs_lift_t g_bs_lift_cands[BASIS_MAX_LIFT_CANDS];
static uint64_t g_bs_lift_masks[BASIS_MAX_LIFT_CANDS][CEGAR_SAMPLE_WORDS];
static uint32_t g_bs_lift_order[BASIS_MAX_LIFT_CANDS];
static uint32_t g_bs_lift_unblk[BASIS_MAX_LIFT_CANDS];
static uint32_t g_bs_lift_kept[BASIS_MAX_LIFT_CANDS];

static uint64_t bs_isqrt64(uint64_t n) {
    uint64_t res = UINT64_C(0);
    uint64_t bit = UINT64_C(1) << 62U;
    while (bit > n) bit >>= 2U;
    while (bit != UINT64_C(0)) {
        if (n >= res + bit) {
            n = n - (res + bit);
            res = (res >> 1U) + bit;
        } else {
            res >>= 1U;
        }
        bit >>= 2U;
    }
    return res;
}

static uint32_t bs_mask_count(const uint64_t *words, uint32_t nwords) {
    uint32_t tot = 0U;
    for (uint32_t i = 0U; i < nwords && i < CEGAR_SAMPLE_WORDS; ++i) {
        tot += cg_popcnt64(words[i]);
    }
    return tot;
}

static bool bs_sample_exists(uint32_t sample_cnt, const uint64_t *vals, uint32_t np) {
    for (uint32_t i = 0U; i < sample_cnt && i < CEGAR_MAX_SAMPLES; ++i) {
        bool eq = true;
        for (uint32_t p = 0U; p < np && p < SEED_MAX_PARAMS; ++p) {
            if (g_cg_samples[i][p] != vals[p]) { eq = false; break; }
        }
        if (eq) return true;
    }
    return false;
}

static bool bs_add_sample(const seed_unit_t *u, uint32_t prop_fi, uint32_t np,
                          const uint64_t *vals, uint32_t *sample_cnt,
                          uint64_t *train_mask, uint64_t *viol_mask, bool force_viol) {
    if (*sample_cnt >= CEGAR_MAX_SAMPLES || bs_sample_exists(*sample_cnt, vals, np)) return false;
    bool passed = false;
    bool ok = seed_interp_eval_prop(u, prop_fi, vals, np, &passed);
    if (!ok) {
        if (!force_viol) return false;
        passed = false;
    }
    if (force_viol) passed = false;
    uint32_t idx = *sample_cnt;
    for (uint32_t p = 0U; p < np && p < SEED_MAX_PARAMS; ++p) g_cg_samples[idx][p] = vals[p];
    g_cg_sample_pass[idx] = passed ? 1U : 0U;
    if (passed) cg_mask_set(train_mask, idx);
    else cg_mask_set(viol_mask, idx);
    (*sample_cnt)++;
    return true;
}

static uint32_t bs_build_base_cands(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                    uint32_t sample_cnt, uint32_t scar_cnt) {
    uint32_t cnt = 0U;
    uint32_t np = (fn->param_count > SEED_MAX_PARAMS) ? SEED_MAX_PARAMS : fn->param_count;
    static const uint64_t kUBounds[10] = {
        UINT64_C(0), UINT64_C(1), UINT64_C(2), UINT64_C(4), UINT64_C(8),
        UINT64_C(16), UINT64_C(32), UINT64_C(255), UINT64_C(65535), UINT64_C(0xFFFFFFFF)
    };
    for (uint32_t p = 0U; p < np; ++p) {
        bool sgn = cg_param_is_signed(u, fn, p);
        uint8_t ps = sgn ? 1U : 0U;
        if (sgn) {
            cg_push_cand(&cnt, (uint8_t)SEED_CG_GE_CONST, (uint8_t)p, (uint8_t)p, ps, 16U, UINT64_C(0));
            cg_push_cand(&cnt, (uint8_t)SEED_CG_GT_CONST, (uint8_t)p, (uint8_t)p, ps, 16U, UINT64_C(0));
        }
        for (uint32_t k = 0U; k < 10U; ++k) {
            cg_push_cand(&cnt, (uint8_t)SEED_CG_LE_CONST, (uint8_t)p, (uint8_t)p, ps, 16U, kUBounds[k]);
            if (kUBounds[k] > UINT64_C(0)) {
                cg_push_cand(&cnt, (uint8_t)SEED_CG_LT_CONST, (uint8_t)p, (uint8_t)p, ps, 16U, kUBounds[k]);
            }
        }
        uint64_t max_b = UINT64_C(0);
        bool have_b = false;
        for (uint32_t si = 0U; si < sample_cnt && si < CEGAR_MAX_SAMPLES; ++si) {
            if (!g_cg_sample_pass[si]) continue;
            uint64_t v = g_cg_samples[si][p];
            if (!have_b || (!sgn && v > max_b) || (sgn && ((int64_t)v) > ((int64_t)max_b))) {
                max_b = v;
                have_b = true;
            }
        }
        if (have_b) cg_push_cand(&cnt, (uint8_t)SEED_CG_LE_CONST, (uint8_t)p, (uint8_t)p, ps, 16U, max_b);
        for (uint32_t si = 0U; si < scar_cnt && si < CEGAR_MAX_SCARS; ++si) {
            uint64_t sv = g_cg_scars[si][p];
            cg_push_cand(&cnt, (uint8_t)SEED_CG_NEQ_CONST, (uint8_t)p, (uint8_t)p, ps, 18U, sv);
            if (!sgn && sv > UINT64_C(0)) {
                cg_push_cand(&cnt, (uint8_t)SEED_CG_LT_CONST, (uint8_t)p, (uint8_t)p, ps, 16U, sv);
                cg_push_cand(&cnt, (uint8_t)SEED_CG_LE_CONST, (uint8_t)p, (uint8_t)p, ps, 16U, sv - UINT64_C(1));
            }
            cg_push_cand(&cnt, (uint8_t)SEED_CG_GT_CONST, (uint8_t)p, (uint8_t)p, ps, 16U, sv);
            cg_push_cand(&cnt, (uint8_t)SEED_CG_GE_CONST, (uint8_t)p, (uint8_t)p, ps, 16U, sv);
            if (sgn && ((int64_t)sv) > 0) {
                cg_push_cand(&cnt, (uint8_t)SEED_CG_LT_CONST, (uint8_t)p, (uint8_t)p, ps, 16U, sv);
            }
        }
    }
    return cnt;
}

static bool bs_select_base_atom(uint32_t cand_cnt, uint32_t sample_cnt,
                                const uint64_t *viol_active, const uint64_t *train_all,
                                uint32_t chosen_cnt, uint32_t *out_idx) {
    uint32_t nwords = (sample_cnt + 63U) >> 6U;
    if (nwords > CEGAR_SAMPLE_WORDS) nwords = CEGAR_SAMPLE_WORDS;
    uint32_t total_train = bs_mask_count(train_all, nwords);
    bool found = false;
    uint32_t best_idx = 0U, best_vb = 0U, best_mdl = UINT32_C(0xFFFFFFFF);
    for (uint32_t ci = 0U; ci < cand_cnt && ci < CEGAR_MAX_CANDS; ++ci) {
        bool dup = false;
        for (uint32_t gi = 0U; gi < chosen_cnt && gi < BASIS_MAX_BASE_ROUNDS; ++gi) {
            if (cg_atom_eq(&g_cg_cands[ci], &g_cg_chosen[gi])) { dup = true; break; }
        }
        if (dup) continue;
        for (uint32_t w = 0U; w < CEGAR_SAMPLE_WORDS; ++w) g_cg_cand_masks[ci][w] = UINT64_C(0);
        for (uint32_t si = 0U; si < sample_cnt && si < CEGAR_MAX_SAMPLES; ++si) {
            if (cg_eval_atom(&g_cg_cands[ci], g_cg_samples[si])) cg_mask_set(g_cg_cand_masks[ci], si);
        }
        uint32_t vb = 0U, tk = 0U;
        cg_score_mask(g_cg_cand_masks[ci], viol_active, train_all, nwords, &vb, &tk);
        if (vb == 0U || tk != total_train) continue;
        uint32_t mdl = g_cg_cands[ci].mdl_cost;
        if (!found || vb > best_vb || (vb == best_vb && mdl < best_mdl)) {
            found = true; best_idx = ci; best_vb = vb; best_mdl = mdl;
        }
    }
    if (!found) return false;
    *out_idx = best_idx;
    return true;
}

static bool bs_lift_eq(const bs_lift_t *a, const bs_lift_t *b) {
    return a->kind == b->kind && a->p0 == b->p0 && a->p1 == b->p1 &&
           a->is_signed == b->is_signed && a->bound == b->bound && a->scale == b->scale;
}

static bool bs_eval_lift(const bs_lift_t *f, const uint64_t *vals) {
    uint64_t v0 = vals[f->p0];
    uint64_t v1 = vals[f->p1];
    switch ((bs_lift_kind_t)f->kind) {
    case BS_LIFT_PARITY:
        return ((v0 ^ v1) & UINT64_C(1)) == UINT64_C(0);
    case BS_LIFT_DIFF_EQ:
        return v0 == v1;
    case BS_LIFT_DIAG_SUM: {
        if (f->is_signed && (((int64_t)v0) < 0 || ((int64_t)v1) < 0)) return false;
        uint64_t s = v0 + v1;
        return (s <= f->bound) && (s >= v0);
    }
    case BS_LIFT_NORM_LE: {
        if (f->is_signed && (((int64_t)v0) < 0 || ((int64_t)v1) < 0)) return false;
        if (v0 > f->scale || v1 > f->scale) return false;
        return ((v0 * v0) + (v1 * v1)) <= f->bound;
    }
    default:
        return false;
    }
}

static void bs_push_lift_cand(uint32_t *cnt, uint8_t kind, uint8_t p0, uint8_t p1,
                              uint8_t is_signed, uint32_t mdl, uint64_t bound, uint64_t scale) {
    if (*cnt >= BASIS_MAX_LIFT_CANDS) return;
    bs_lift_t f = { kind, p0, p1, is_signed, mdl, bound, scale };
    for (uint32_t i = 0U; i < *cnt; ++i) {
        if (bs_lift_eq(&g_bs_lift_cands[i], &f)) return;
    }
    g_bs_lift_cands[(*cnt)++] = f;
}

static uint64_t bs_norm_safe_scale(uint64_t r) {
    uint64_t s = bs_isqrt64(r);
    return (s > BASIS_NORM_SAFE_S) ? BASIS_NORM_SAFE_S : s;
}

static uint32_t bs_build_lift_cands(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                    uint32_t sample_cnt, uint32_t scar_cnt) {
    uint32_t cnt = 0U;
    uint32_t np = (fn->param_count > SEED_MAX_PARAMS) ? SEED_MAX_PARAMS : fn->param_count;
    static const uint64_t kDiagBounds[12] = {
        UINT64_C(2), UINT64_C(4), UINT64_C(8), UINT64_C(10), UINT64_C(16), UINT64_C(32),
        UINT64_C(64), UINT64_C(128), UINT64_C(255), UINT64_C(256), UINT64_C(1024), UINT64_C(65535)
    };
    static const uint64_t kNormBounds[13] = {
        UINT64_C(1), UINT64_C(2), UINT64_C(4), UINT64_C(8), UINT64_C(9), UINT64_C(16),
        UINT64_C(25), UINT64_C(32), UINT64_C(64), UINT64_C(100), UINT64_C(128), UINT64_C(256), UINT64_C(1024)
    };
    for (uint32_t p0 = 0U; p0 < np; ++p0) {
        for (uint32_t p1 = p0 + 1U; p1 < np; ++p1) {
            bool sgn = cg_param_is_signed(u, fn, p0) || cg_param_is_signed(u, fn, p1);
            uint8_t ps = sgn ? 1U : 0U;
            uint32_t extra = sgn ? 8U : 0U;
            bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_PARITY, (uint8_t)p0, (uint8_t)p1, ps, 10U, 0U, 0U);
            bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_DIFF_EQ, (uint8_t)p0, (uint8_t)p1, ps, 10U, 0U, 0U);
            uint64_t max_b_sum = 0U, min_v_sum = 0U, max_b_r2 = 0U, min_v_r2 = 0U;
            bool hb_s = false, hv_s = false, hb_r = false, hv_r = false;
            for (uint32_t si = 0U; si < sample_cnt && si < CEGAR_MAX_SAMPLES; ++si) {
                uint64_t v0 = g_cg_samples[si][p0], v1 = g_cg_samples[si][p1];
                if (sgn && (((int64_t)v0) < 0 || ((int64_t)v1) < 0)) continue;
                uint64_t sum = v0 + v1;
                if (sum >= v0) {
                    if (g_cg_sample_pass[si]) { if (!hb_s || sum > max_b_sum) { max_b_sum = sum; hb_s = true; } }
                    else { if (!hv_s || sum < min_v_sum) { min_v_sum = sum; hv_s = true; } }
                }
                if (v0 <= BASIS_NORM_SAFE_S && v1 <= BASIS_NORM_SAFE_S) {
                    uint64_t r2 = (v0 * v0) + (v1 * v1);
                    if (g_cg_sample_pass[si]) { if (!hb_r || r2 > max_b_r2) { max_b_r2 = r2; hb_r = true; } }
                    else { if (!hv_r || r2 < min_v_r2) { min_v_r2 = r2; hv_r = true; } }
                }
            }
            if (hb_s) bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_DIAG_SUM, (uint8_t)p0, (uint8_t)p1, ps, 14U + extra, max_b_sum, 0U);
            if (hv_s && min_v_sum > 0U) bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_DIAG_SUM, (uint8_t)p0, (uint8_t)p1, ps, 14U + extra, min_v_sum - 1U, 0U);
            for (uint32_t k = 0U; k < 12U; ++k) bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_DIAG_SUM, (uint8_t)p0, (uint8_t)p1, ps, 14U + extra, kDiagBounds[k], 0U);
            for (uint32_t si = 0U; si < scar_cnt && si < CEGAR_MAX_SCARS; ++si) {
                uint64_t v0 = g_cg_scars[si][p0], v1 = g_cg_scars[si][p1];
                if (sgn && (((int64_t)v0) < 0 || ((int64_t)v1) < 0)) continue;
                uint64_t sum = v0 + v1;
                if (sum >= v0 && sum > 0U) bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_DIAG_SUM, (uint8_t)p0, (uint8_t)p1, ps, 14U + extra, sum - 1U, 0U);
            }
            if (hb_r) bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_NORM_LE, (uint8_t)p0, (uint8_t)p1, ps, 18U + extra, max_b_r2, bs_norm_safe_scale(max_b_r2));
            if (hv_r && min_v_r2 > 0U) bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_NORM_LE, (uint8_t)p0, (uint8_t)p1, ps, 18U + extra, min_v_r2 - 1U, bs_norm_safe_scale(min_v_r2 - 1U));
            for (uint32_t k = 0U; k < 13U; ++k) bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_NORM_LE, (uint8_t)p0, (uint8_t)p1, ps, 18U + extra, kNormBounds[k], bs_norm_safe_scale(kNormBounds[k]));
        }
    }
    return cnt;
}

static void bs_fmt_lift_expr(const bs_lift_t *f, const seed_unit_t *u,
                             const seed_fn_decl_t *fn, bool for_lean, seed_buf_t *out) {
    char p0[SEED_MAX_IDENT], p1[SEED_MAX_IDENT];
    seed_sym_read(u, fn->params[f->p0].name_sym, p0, sizeof(p0));
    seed_sym_read(u, fn->params[f->p1].name_sym, p1, sizeof(p1));
    switch ((bs_lift_kind_t)f->kind) {
    case BS_LIFT_PARITY:
        seed_buf_puts(out, for_lean ? "(((" : "(("); seed_buf_puts(out, p0);
        seed_buf_puts(out, for_lean ? " ^^^ " : " ^ "); seed_buf_puts(out, p1);
        seed_buf_puts(out, for_lean ? ") &&& 1) == 0)" : ") & 1) == 0");
        break;
    case BS_LIFT_DIFF_EQ:
        seed_buf_putc(out, '('); seed_buf_puts(out, p0);
        seed_buf_puts(out, " == "); seed_buf_puts(out, p1); seed_buf_putc(out, ')');
        break;
    case BS_LIFT_DIAG_SUM:
        if (f->is_signed) {
            seed_buf_putc(out, '('); seed_buf_puts(out, p0); seed_buf_puts(out, " >= 0) && (");
            seed_buf_puts(out, p1); seed_buf_puts(out, " >= 0) && ");
        }
        if (for_lean) {
            seed_buf_puts(out, "(((("); seed_buf_puts(out, p0); seed_buf_puts(out, " + "); seed_buf_puts(out, p1);
            seed_buf_puts(out, ") % 18446744073709551616) <= "); seed_buf_put_u64(out, f->bound);
            seed_buf_puts(out, ") && ((("); seed_buf_puts(out, p0); seed_buf_puts(out, " + "); seed_buf_puts(out, p1);
            seed_buf_puts(out, ") % 18446744073709551616) >= "); seed_buf_puts(out, p0); seed_buf_puts(out, "))");
        } else {
            seed_buf_puts(out, "(("); seed_buf_puts(out, p0); seed_buf_puts(out, " wrap+ "); seed_buf_puts(out, p1);
            seed_buf_puts(out, ") <= "); seed_buf_put_u64(out, f->bound);
            seed_buf_puts(out, ") && (("); seed_buf_puts(out, p0); seed_buf_puts(out, " wrap+ "); seed_buf_puts(out, p1);
            seed_buf_puts(out, ") >= "); seed_buf_puts(out, p0); seed_buf_putc(out, ')');
        }
        break;
    case BS_LIFT_NORM_LE:
        if (f->is_signed) {
            seed_buf_putc(out, '('); seed_buf_puts(out, p0); seed_buf_puts(out, " >= 0) && (");
            seed_buf_puts(out, p1); seed_buf_puts(out, " >= 0) && ");
        }
        seed_buf_putc(out, '('); seed_buf_puts(out, p0); seed_buf_puts(out, " <= "); seed_buf_put_u64(out, f->scale);
        seed_buf_puts(out, ") && ("); seed_buf_puts(out, p1); seed_buf_puts(out, " <= "); seed_buf_put_u64(out, f->scale);
        if (for_lean) {
            seed_buf_puts(out, ") && ((((("); seed_buf_puts(out, p0); seed_buf_puts(out, " * "); seed_buf_puts(out, p0);
            seed_buf_puts(out, ") % 18446744073709551616) + (("); seed_buf_puts(out, p1); seed_buf_puts(out, " * ");
            seed_buf_puts(out, p1); seed_buf_puts(out, ") % 18446744073709551616)) % 18446744073709551616) <= ");
        } else {
            seed_buf_puts(out, ") && ((("); seed_buf_puts(out, p0); seed_buf_puts(out, " wrap* "); seed_buf_puts(out, p0);
            seed_buf_puts(out, ") wrap+ ("); seed_buf_puts(out, p1); seed_buf_puts(out, " wrap* "); seed_buf_puts(out, p1);
            seed_buf_puts(out, ")) <= ");
        }
        seed_buf_put_u64(out, f->bound); seed_buf_putc(out, ')');
        break;
    default:
        seed_buf_puts(out, "false");
        break;
    }
}

static bool bs_lift_better(uint32_t a, uint32_t b) {
    if (g_bs_lift_unblk[a] != g_bs_lift_unblk[b]) return g_bs_lift_unblk[a] < g_bs_lift_unblk[b];
    if (g_bs_lift_kept[a] != g_bs_lift_kept[b]) return g_bs_lift_kept[a] > g_bs_lift_kept[b];
    return g_bs_lift_cands[a].mdl_cost < g_bs_lift_cands[b].mdl_cost;
}

static uint32_t bs_rank_lift_cands(uint32_t cand_cnt, uint32_t sample_cnt,
                                   const uint64_t *viol_all, const uint64_t *train_all) {
    uint32_t nwords = (sample_cnt + 63U) >> 6U;
    if (nwords > CEGAR_SAMPLE_WORDS) nwords = CEGAR_SAMPLE_WORDS;
    uint32_t total_viol = bs_mask_count(viol_all, nwords);
    uint32_t ranked = 0U;
    for (uint32_t ci = 0U; ci < cand_cnt && ci < BASIS_MAX_LIFT_CANDS; ++ci) {
        for (uint32_t w = 0U; w < CEGAR_SAMPLE_WORDS; ++w) g_bs_lift_masks[ci][w] = UINT64_C(0);
        for (uint32_t si = 0U; si < sample_cnt && si < CEGAR_MAX_SAMPLES; ++si) {
            if (bs_eval_lift(&g_bs_lift_cands[ci], g_cg_samples[si])) cg_mask_set(g_bs_lift_masks[ci], si);
        }
        uint32_t vb = 0U, tk = 0U;
        cg_score_mask(g_bs_lift_masks[ci], viol_all, train_all, nwords, &vb, &tk);
        if (tk == 0U) continue;
        g_bs_lift_unblk[ci] = (total_viol >= vb) ? (total_viol - vb) : 0U;
        g_bs_lift_kept[ci] = tk;
        g_bs_lift_order[ranked++] = ci;
    }
    for (uint32_t i = 1U; i < ranked; ++i) {
        uint32_t key = g_bs_lift_order[i];
        uint32_t j = i;
        while (j > 0U && bs_lift_better(key, g_bs_lift_order[j - 1U])) {
            g_bs_lift_order[j] = g_bs_lift_order[j - 1U];
            j--;
        }
        g_bs_lift_order[j] = key;
    }
    return ranked;
}

static bool bs_slot_type_name(const seed_unit_t *u, uint16_t sl, char *dst, size_t cap) {
    if (!u || sl >= u->slot_count) return false;
    switch ((seed_ty_kind_t)u->slots[sl].type_kind) {
    case SEED_TY_U8:  seed_strcpy_s(dst, cap, "u8");  return true;
    case SEED_TY_I8:  seed_strcpy_s(dst, cap, "i8");  return true;
    case SEED_TY_U16: seed_strcpy_s(dst, cap, "u16"); return true;
    case SEED_TY_I16: seed_strcpy_s(dst, cap, "i16"); return true;
    case SEED_TY_U32: seed_strcpy_s(dst, cap, "u32"); return true;
    case SEED_TY_I32: seed_strcpy_s(dst, cap, "i32"); return true;
    case SEED_TY_U64: seed_strcpy_s(dst, cap, "u64"); return true;
    case SEED_TY_I64: seed_strcpy_s(dst, cap, "i64"); return true;
    default: return false;
    }
}

static bool bs_verify_guard_sat_smt(const seed_unit_t *u, const seed_fn_decl_t *fn, const char *guard_expr) {
    seed_buf_t pb;
    seed_buf_init(&pb, g_bs_probe, sizeof(g_bs_probe));
    seed_buf_puts(&pb, "namespace bs_sat_probe\nproperty \"probe\" (");
    for (uint32_t pi = 0U; pi < fn->param_count && pi < SEED_MAX_PARAMS; ++pi) {
        if (pi > 0U) seed_buf_puts(&pb, ", ");
        char pn[SEED_MAX_IDENT], tn[16];
        seed_sym_read(u, fn->params[pi].name_sym, pn, sizeof(pn));
        if (!bs_slot_type_name(u, (uint16_t)fn->params[pi].slot_idx, tn, sizeof(tn))) return false;
        seed_buf_puts(&pb, pn); seed_buf_puts(&pb, ": "); seed_buf_puts(&pb, tn);
    }
    seed_buf_puts(&pb, ") {\n    if "); seed_buf_puts(&pb, guard_expr);
    seed_buf_puts(&pb, " {\n        assert_eq(0, 1)\n    }\n}\n");
    if (pb.overflow) return false;
    seed_memset_s(&g_cg_unit2, 0U, sizeof(g_cg_unit2));
    if (!seed_parse_source(&g_cg_unit2, g_bs_probe, pb.len) || g_cg_unit2.diag_count > 0U ||
        !seed_air_check_and_erase(&g_cg_unit2) || g_cg_unit2.diag_count > 0U) return false;
    for (uint32_t fi = 0U; fi < g_cg_unit2.fn_count; ++fi) {
        if (!g_cg_unit2.fns[fi].is_prop) continue;
        seed_smt_prop_res_t res;
        return seed_smt_prove_prop_guarded(&g_cg_unit2, fi, NULL, 0U, &res) == 1;
    }
    return false;
}

static bool bs_verify_rewritten_unsat(const char *src, size_t slen, const char *prop_name,
                                      const char *guard_expr, bool has_imports) {
    seed_buf_t ob;
    seed_buf_init(&ob, g_cg_out, sizeof(g_cg_out));
    if (!cg_rewrite_prop_source(src, slen, prop_name, guard_expr, &ob)) return false;
    seed_memset_s(&g_cg_unit2, 0U, sizeof(g_cg_unit2));
    if (has_imports) {
        const char *tmp = "/tmp/seed_basis_verify.seed";
        if (!cg_write_file(tmp, g_cg_out, ob.len)) return false;
        if (!seed_parse_file_with_imports(&g_cg_unit2, tmp) || g_cg_unit2.diag_count > 0U ||
            !seed_air_check_and_erase(&g_cg_unit2) || g_cg_unit2.diag_count > 0U) return false;
    } else {
        if (!seed_parse_source(&g_cg_unit2, g_cg_out, ob.len) || g_cg_unit2.diag_count > 0U ||
            !seed_air_check_and_erase(&g_cg_unit2) || g_cg_unit2.diag_count > 0U) return false;
    }
    for (uint32_t fi = 0U; fi < g_cg_unit2.fn_count; ++fi) {
        if (!g_cg_unit2.fns[fi].is_prop) continue;
        char pn[SEED_MAX_IDENT];
        seed_sym_read(&g_cg_unit2, g_cg_unit2.fns[fi].recv_sym, pn, sizeof(pn));
        if (!seed_streq(pn, prop_name)) continue;
        seed_smt_prop_res_t res;
        return seed_smt_prove_prop_guarded(&g_cg_unit2, fi, NULL, 0U, &res) == 0;
    }
    return false;
}

static void bs_emit_lean_cert(const seed_unit_t *u, const seed_fn_decl_t *fn,
                              const char *prop_name, const bs_lift_t *lift,
                              bool use_base, uint32_t base_cnt, uint32_t scar_cnt,
                              const uint64_t *benign_vals, uint32_t mdl_before,
                              uint32_t mdl_after, seed_buf_t *out) {
    seed_buf_puts(out, "/- SPDX-License-Identifier: MIT -/\n");
    seed_buf_puts(out, "/- Auto-generated Pure-Init Lean 4 Basis-Lift Certificate (Seed v5.0) -/\n");
    seed_buf_puts(out, "namespace SeedBasisLiftCert_"); seed_buf_puts(out, prop_name);
    seed_buf_puts(out, "\n\ndef liftedGuard");
    for (uint32_t pi = 0U; pi < fn->param_count && pi < SEED_MAX_PARAMS; ++pi) {
        char pn[SEED_MAX_IDENT];
        seed_sym_read(u, fn->params[pi].name_sym, pn, sizeof(pn));
        seed_buf_puts(out, " ("); seed_buf_puts(out, pn);
        seed_buf_puts(out, cg_param_is_signed(u, fn, pi) ? " : Int)" : " : Nat)");
    }
    seed_buf_puts(out, " : Bool :=\n  ");
    if (!use_base && lift) bs_fmt_lift_expr(lift, u, fn, true, out);
    else if (base_cnt == 0U) seed_buf_puts(out, "true");
    else {
        for (uint32_t i = 0U; i < base_cnt && i < BASIS_MAX_BASE_ROUNDS; ++i) {
            if (i > 0U) seed_buf_puts(out, " && ");
            cg_fmt_atom_lean(&g_cg_chosen[i], u, fn, out);
        }
    }
    seed_buf_puts(out, "\n\n");
    uint32_t max_emit = (scar_cnt > 8U) ? 8U : scar_cnt;
    for (uint32_t si = 0U; si < max_emit; ++si) {
        seed_buf_puts(out, "theorem scar_"); seed_buf_put_u64(out, (uint64_t)si);
        seed_buf_puts(out, "_blocked : liftedGuard");
        for (uint32_t pi = 0U; pi < fn->param_count && pi < SEED_MAX_PARAMS; ++pi) {
            seed_buf_putc(out, ' ');
            if (cg_param_is_signed(u, fn, pi)) cg_put_i64_lean(g_cg_scars[si][pi], out);
            else seed_buf_put_u64(out, g_cg_scars[si][pi]);
        }
        seed_buf_puts(out, " = false := by decide\n");
    }
    if (benign_vals) {
        seed_buf_puts(out, "theorem benign_witness_kept : liftedGuard");
        for (uint32_t pi = 0U; pi < fn->param_count && pi < SEED_MAX_PARAMS; ++pi) {
            seed_buf_putc(out, ' ');
            if (cg_param_is_signed(u, fn, pi)) cg_put_i64_lean(benign_vals[pi], out);
            else seed_buf_put_u64(out, benign_vals[pi]);
        }
        seed_buf_puts(out, " = true := by decide\n");
    }
    seed_buf_puts(out, (mdl_after < mdl_before) ? "theorem mdl_strict_drop : " : "theorem mdl_non_increase : ");
    seed_buf_put_u64(out, (uint64_t)mdl_after);
    seed_buf_puts(out, (mdl_after < mdl_before) ? " < " : " <= ");
    seed_buf_put_u64(out, (uint64_t)mdl_before);
    seed_buf_puts(out, " := by decide\n\nend SeedBasisLiftCert_");
    seed_buf_puts(out, prop_name); seed_buf_putc(out, '\n');
}

static int bs_run(const char *in_path, const char *prop_name, const char *out_path,
                  const char *cert_path, seed_buf_t *log_out) {
    if (!in_path || !log_out) return 1;
    size_t slen = cg_read_file(in_path, g_cg_src, sizeof(g_cg_src));
    if (slen == 0U) { seed_buf_puts(log_out, "BASIS_LIFT_FAIL reason=cannot_read_input\n"); return 1; }
    seed_memset_s(&g_cg_unit, 0U, sizeof(g_cg_unit));
    if (!seed_parse_file_with_imports(&g_cg_unit, in_path) || g_cg_unit.diag_count > 0U ||
        !seed_air_check_and_erase(&g_cg_unit) || g_cg_unit.diag_count > 0U) {
        seed_diag_format_agent(&g_cg_unit, log_out);
        return 2;
    }
    int32_t prop_fi = -1;
    char target_name[SEED_MAX_IDENT]; target_name[0] = '\0';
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
    if (prop_fi < 0) { seed_buf_puts(log_out, "BASIS_LIFT_FAIL reason=property_not_found\n"); return 2; }
    const seed_fn_decl_t *fn = &g_cg_unit.fns[(uint32_t)prop_fi];
    uint32_t np = (fn->param_count > SEED_MAX_PARAMS) ? SEED_MAX_PARAMS : fn->param_count;
    uint32_t sample_cnt = 0U, scar_cnt = 0U;
    uint64_t train_all[CEGAR_SAMPLE_WORDS] = {0}, viol_all[CEGAR_SAMPLE_WORDS] = {0};
    uint64_t tmp_vals[SEED_MAX_PARAMS] = {0};
    if (np >= 2U) {
        static const uint64_t kGrid[9] = { 0U, 1U, 2U, 3U, 4U, 8U, 16U, 17U, 255U };
        for (uint32_t i = 0U; i < 9U && sample_cnt < CEGAR_MAX_SAMPLES - CEGAR_MAX_SCARS; ++i) {
            for (uint32_t j = 0U; j < 9U && sample_cnt < CEGAR_MAX_SAMPLES - CEGAR_MAX_SCARS; ++j) {
                for (uint32_t p = 0U; p < np; ++p) tmp_vals[p] = 0U;
                tmp_vals[0] = kGrid[i]; tmp_vals[1] = kGrid[j];
                (void)bs_add_sample(&g_cg_unit, (uint32_t)prop_fi, np, tmp_vals, &sample_cnt, train_all, viol_all, false);
            }
        }
    }
    uint64_t rng = UINT64_C(0xBA51500400000001);
    for (uint32_t k = 0U; k < 48U && sample_cnt < CEGAR_MAX_SAMPLES - CEGAR_MAX_SCARS; ++k) {
        for (uint32_t p = 0U; p < np; ++p) {
            uint64_t r = cg_rng(&rng);
            tmp_vals[p] = (k < 24U) ? (r & UINT64_C(0x1F)) : (r & UINT64_C(0xFFFF));
        }
        (void)bs_add_sample(&g_cg_unit, (uint32_t)prop_fi, np, tmp_vals, &sample_cnt, train_all, viol_all, false);
    }

    uint64_t viol_active[CEGAR_SAMPLE_WORDS];
    for (uint32_t w = 0U; w < CEGAR_SAMPLE_WORDS; ++w) viol_active[w] = viol_all[w];
    uint32_t base_cnt = 0U, base_atom_bits = 0U, base_unblocked_scars = 0U;
    bool base_proved = false, obstruction = false;
    for (uint32_t r = 0U; r <= BASIS_MAX_BASE_ROUNDS; ++r) {
        seed_smt_prop_res_t res;
        int32_t st = seed_smt_prove_prop_guarded(&g_cg_unit, (uint32_t)prop_fi, g_cg_chosen, base_cnt, &res);
        if (st == 0) {
            if (seed_smt_guard_is_sat(&g_cg_unit, (uint32_t)prop_fi, g_cg_chosen, base_cnt)) { base_proved = true; break; }
            obstruction = true; base_unblocked_scars = 1U; break;
        }
        if (st != 1) {
            obstruction = true; base_unblocked_scars = bs_mask_count(viol_active, CEGAR_SAMPLE_WORDS);
            if (base_unblocked_scars == 0U) base_unblocked_scars = 1U;
            break;
        }
        if (scar_cnt < CEGAR_MAX_SCARS) {
            bool dup_s = false;
            for (uint32_t si = 0U; si < scar_cnt; ++si) {
                bool eq = true;
                for (uint32_t p = 0U; p < np; ++p) if (g_cg_scars[si][p] != res.cx_vals[p]) { eq = false; break; }
                if (eq) { dup_s = true; break; }
            }
            if (!dup_s) {
                for (uint32_t p = 0U; p < np; ++p) g_cg_scars[scar_cnt][p] = res.cx_vals[p];
                scar_cnt++;
            }
        }
        (void)bs_add_sample(&g_cg_unit, (uint32_t)prop_fi, np, res.cx_vals, &sample_cnt, train_all, viol_all, true);
        for (uint32_t si = 0U; si < sample_cnt && si < CEGAR_MAX_SAMPLES; ++si) {
            if (g_cg_sample_pass[si]) continue;
            bool kept = true;
            for (uint32_t gi = 0U; gi < base_cnt && gi < BASIS_MAX_BASE_ROUNDS; ++gi) {
                if (!cg_eval_atom(&g_cg_chosen[gi], g_cg_samples[si])) { kept = false; break; }
            }
            if (kept) cg_mask_set(viol_active, si);
            else viol_active[si >> 6U] &= ~(UINT64_C(1) << (si & 63U));
        }
        if (r == BASIS_MAX_BASE_ROUNDS || base_cnt >= BASIS_MAX_BASE_ROUNDS) {
            obstruction = true; base_unblocked_scars = bs_mask_count(viol_active, CEGAR_SAMPLE_WORDS);
            if (base_unblocked_scars == 0U) base_unblocked_scars = 1U;
            break;
        }
        uint32_t bcand_cnt = bs_build_base_cands(&g_cg_unit, fn, sample_cnt, scar_cnt);
        uint32_t bidx = 0U;
        if (!bs_select_base_atom(bcand_cnt, sample_cnt, viol_active, train_all, base_cnt, &bidx)) {
            obstruction = true; base_unblocked_scars = bs_mask_count(viol_active, CEGAR_SAMPLE_WORDS);
            if (base_unblocked_scars == 0U) base_unblocked_scars = 1U;
            break;
        }
        g_cg_chosen[base_cnt++] = g_cg_cands[bidx];
        base_atom_bits += g_cg_cands[bidx].mdl_cost;
        for (uint32_t w = 0U; w < CEGAR_SAMPLE_WORDS; ++w) viol_active[w] &= g_cg_cand_masks[bidx][w];
    }

    uint32_t mdl_before = base_atom_bits + (base_unblocked_scars * BASIS_MDL_SCAR_W);
    if (obstruction) {
        seed_buf_puts(log_out, "BASIS_OBSTRUCTION prop="); seed_buf_puts(log_out, target_name);
        seed_buf_puts(log_out, " base_atoms="); seed_buf_put_u64(log_out, (uint64_t)base_cnt);
        seed_buf_puts(log_out, " base_unblocked_scars="); seed_buf_put_u64(log_out, (uint64_t)base_unblocked_scars);
        seed_buf_puts(log_out, " base_mdl_bits="); seed_buf_put_u64(log_out, (uint64_t)mdl_before);
        seed_buf_putc(log_out, '\n');
    }

    uint32_t lcand_cnt = bs_build_lift_cands(&g_cg_unit, fn, sample_cnt, scar_cnt);
    uint32_t ranked = bs_rank_lift_cands(lcand_cnt, sample_cnt, viol_all, train_all);
    bool have_lift = false;
    uint32_t chosen_lift_idx = 0U, mdl_after = mdl_before;
    char gexpr[2048]; gexpr[0] = '\0';
    bool has_imports = (g_cg_unit.import_count > 0U);
    for (uint32_t ri = 0U; ri < ranked && ri < 24U; ++ri) {
        uint32_t ci = g_bs_lift_order[ri];
        if (g_bs_lift_unblk[ci] > 0U) break;
        if (base_proved && g_bs_lift_cands[ci].mdl_cost >= mdl_before) continue;
        seed_buf_t gb; seed_buf_init(&gb, gexpr, sizeof(gexpr));
        bs_fmt_lift_expr(&g_bs_lift_cands[ci], &g_cg_unit, fn, false, &gb);
        if (gb.overflow) continue;
        if (!bs_verify_rewritten_unsat(g_cg_src, slen, target_name, gexpr, has_imports)) continue;
        if (!bs_verify_guard_sat_smt(&g_cg_unit, fn, gexpr)) continue;
        have_lift = true; chosen_lift_idx = ci; mdl_after = g_bs_lift_cands[ci].mdl_cost; break;
    }

    bool use_base = false;
    if (!have_lift) {
        if (!base_proved) {
            seed_buf_puts(log_out, "BASIS_LIFT_FAIL prop="); seed_buf_puts(log_out, target_name);
            seed_buf_puts(log_out, " reason=no_sound_lifted_basis\n"); return 2;
        }
        use_base = true;
        seed_buf_t gb; seed_buf_init(&gb, gexpr, sizeof(gexpr));
        cg_fmt_conj_seed(g_cg_chosen, base_cnt, &g_cg_unit, fn, &gb);
        mdl_after = mdl_before;
    }

    uint64_t benign_witness[SEED_MAX_PARAMS] = {0};
    bool has_benign = false;
    for (uint32_t si = 0U; si < sample_cnt && si < CEGAR_MAX_SAMPLES; ++si) {
        if (!g_cg_sample_pass[si]) continue;
        bool ok = true;
        if (!use_base) ok = bs_eval_lift(&g_bs_lift_cands[chosen_lift_idx], g_cg_samples[si]);
        else {
            for (uint32_t gi = 0U; gi < base_cnt && gi < BASIS_MAX_BASE_ROUNDS; ++gi) {
                if (!cg_eval_atom(&g_cg_chosen[gi], g_cg_samples[si])) { ok = false; break; }
            }
        }
        if (ok) {
            for (uint32_t p = 0U; p < np; ++p) benign_witness[p] = g_cg_samples[si][p];
            has_benign = true; break;
        }
    }
    if (!has_benign) {
        seed_buf_puts(log_out, "BASIS_LIFT_FAIL prop="); seed_buf_puts(log_out, target_name);
        seed_buf_puts(log_out, " reason=no_benign_witness\n"); return 2;
    }
    if (out_path) {
        seed_buf_t ob; seed_buf_init(&ob, g_cg_out, sizeof(g_cg_out));
        if (!cg_rewrite_prop_source(g_cg_src, slen, target_name, gexpr, &ob) ||
            !cg_write_file(out_path, g_cg_out, ob.len)) {
            seed_buf_puts(log_out, "BASIS_LIFT_FAIL reason=rewrite_write_failed\n"); return 2;
        }
    }
    if (cert_path) {
        seed_buf_t cb; seed_buf_init(&cb, g_cg_cert, sizeof(g_cg_cert));
        bs_emit_lean_cert(&g_cg_unit, fn, target_name, have_lift ? &g_bs_lift_cands[chosen_lift_idx] : NULL,
                          use_base, base_cnt, scar_cnt, benign_witness, mdl_before, mdl_after, &cb);
        if (cb.overflow || !cg_write_file(cert_path, g_cg_cert, cb.len)) {
            seed_buf_puts(log_out, "BASIS_LIFT_FAIL reason=cert_write_failed\n"); return 2;
        }
    }
    if (scar_cnt > 0U && !obstruction) {
        seed_buf_puts(log_out, "BASIS_SCAR prop="); seed_buf_puts(log_out, target_name);
        seed_buf_puts(log_out, " cx=(");
        for (uint32_t p = 0U; p < np; ++p) {
            if (p > 0U) seed_buf_putc(log_out, ',');
            cg_put_u64_hex(g_cg_scars[0][p], log_out);
        }
        seed_buf_puts(log_out, ")\n");
    }
    seed_buf_puts(log_out, "BASIS_LIFT_OK prop="); seed_buf_puts(log_out, target_name);
    seed_buf_puts(log_out, " obstruction="); seed_buf_puts(log_out, obstruction ? "1" : "0");
    seed_buf_puts(log_out, " lifted=\""); seed_buf_puts(log_out, gexpr);
    seed_buf_puts(log_out, "\" mdl_before="); seed_buf_put_u64(log_out, (uint64_t)mdl_before);
    seed_buf_puts(log_out, " mdl_after="); seed_buf_put_u64(log_out, (uint64_t)mdl_after);
    seed_buf_puts(log_out, " anti_vacuity=SAT\n");
    return 0;
}

int seed_basis_cli_main(uint32_t argc, char **argv) {
    if (argc < 2U) {
        puts("Usage: seed basis <in.seed> [--prop <name>] [-o <out.seed>] [--lean-cert <c.lean>]");
        return 1;
    }
    const char *in_path = argv[1];
    const char *prop_name = NULL, *out_path = NULL, *cert_path = NULL;
    for (uint32_t i = 2U; i < argc; ++i) {
        if (seed_streq(argv[i], "--prop") && i + 1U < argc) prop_name = argv[++i];
        else if (seed_streq(argv[i], "-o") && i + 1U < argc) out_path = argv[++i];
        else if (seed_streq(argv[i], "--lean-cert") && i + 1U < argc) cert_path = argv[++i];
    }
    seed_buf_t lb; seed_buf_init(&lb, g_cg_log, sizeof(g_cg_log));
    int rc = bs_run(in_path, prop_name, out_path, cert_path, &lb);
    fputs(g_cg_log, stdout);
    return rc;
}
