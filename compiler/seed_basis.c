/* SPDX-License-Identifier: MIT */
#include <stdio.h>

#include "seed_common.h"

/* ============================================================================
 * SEED_BASIS — Obstruction-Driven Automatic Basis Discovery (Seed v4.0, P5)
 * ============================================================================
 * Replaces a closed axis-aligned CEGAR candidate pool with:
 *   1. Concrete sample seeding via `seed_interp_eval_prop` + Z3 scar extraction
 *      via `seed_smt_prove_prop_guarded`.
 *   2. Base-Basis (1-variable axis-aligned bounds only) bitmask scoring to
 *      detect & quantify geometric obstruction (`BASIS_OBSTRUCTION`).
 *   3. Lifted feature synthesis psi(p0, p1):
 *        - parity:    `((p0 ^ p1) & 1) == 0`
 *        - diff-eq:   `(p0 == p1)`
 *        - diag-sum:  `((p0 wrap+ p1) <= B) && ((p0 wrap+ p1) >= p0)`
 *        - norm-le:   `(p0 <= S) && (p1 <= S) && (((p0 wrap* p0) wrap+ (p1 wrap* p1)) <= R)`
 *      with MDL comparison (`mdl_before -> mdl_after`), in-memory `.seed`
 *      rewrite, universal Z3 QF_BV proof (`guards=NULL`), anti-vacuity SAT
 *      proof, optional `-o <out.seed>` and Pure-Init Lean 4 `--lean-cert`.
 *
 * Strictly zero heap, zero float/double, zero network, NSW-0 clean.
 * ============================================================================ */

#define BASIS_MAX_SAMPLES    256U
#define BASIS_SAMPLE_WORDS   4U
#define BASIS_MAX_SCARS      16U
#define BASIS_MAX_BASE_CANDS 512U
#define BASIS_MAX_BASE_ROUNDS 6U
#define BASIS_MAX_LIFT_CANDS 256U
#define BASIS_MDL_SCAR_W     64U
#define BASIS_NORM_SAFE_S    UINT64_C(0xB504F333) /* floor(sqrt(2^63 - 1)) */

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

static seed_unit_t g_bs_unit;
static seed_unit_t g_bs_unit2;
static char g_bs_src[SEED_MAX_SRC];
static char g_bs_out[SEED_MAX_SRC];
static char g_bs_probe[4096];
static char g_bs_cert[SEED_MAX_SRC];
static char g_bs_log[32768];
static uint64_t g_bs_samples[BASIS_MAX_SAMPLES][SEED_MAX_PARAMS];
static uint8_t g_bs_sample_pass[BASIS_MAX_SAMPLES];
static uint64_t g_bs_scars[BASIS_MAX_SCARS][SEED_MAX_PARAMS];
static seed_cegar_atom_t g_bs_base_cands[BASIS_MAX_BASE_CANDS];
static uint64_t g_bs_base_masks[BASIS_MAX_BASE_CANDS][BASIS_SAMPLE_WORDS];
static seed_cegar_atom_t g_bs_base_chosen[BASIS_MAX_BASE_ROUNDS];
static bs_lift_t g_bs_lift_cands[BASIS_MAX_LIFT_CANDS];
static uint64_t g_bs_lift_masks[BASIS_MAX_LIFT_CANDS][BASIS_SAMPLE_WORDS];
static uint32_t g_bs_lift_order[BASIS_MAX_LIFT_CANDS];
static uint32_t g_bs_lift_unblk[BASIS_MAX_LIFT_CANDS];
static uint32_t g_bs_lift_kept[BASIS_MAX_LIFT_CANDS];

static uint32_t bs_popcnt64(uint64_t x) {
    x = x - ((x >> 1U) & UINT64_C(0x5555555555555555));
    x = (x & UINT64_C(0x3333333333333333)) + ((x >> 2U) & UINT64_C(0x3333333333333333));
    x = (x + (x >> 4U)) & UINT64_C(0x0F0F0F0F0F0F0F0F);
    return (uint32_t)((x * UINT64_C(0x0101010101010101)) >> 56U);
}

static uint64_t bs_isqrt64(uint64_t n) {
    uint64_t res = UINT64_C(0);
    uint64_t bit = UINT64_C(1) << 62U;
    while (bit > n) {
        bit >>= 2U;
    }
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

static uint64_t bs_rng(uint64_t *s) {
    *s = *s + UINT64_C(0x9E3779B97F4A7C15);
    uint64_t z = *s;
    z = (z ^ (z >> 30U)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27U)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31U);
}

static void bs_mask_set(uint64_t *words, uint32_t idx) {
    if (idx < BASIS_MAX_SAMPLES) {
        words[idx >> 6U] |= (UINT64_C(1) << (idx & 63U));
    }
}

static uint32_t bs_mask_count(const uint64_t *words, uint32_t nwords) {
    uint32_t tot = 0U;
    for (uint32_t i = 0U; i < nwords && i < BASIS_SAMPLE_WORDS; ++i) {
        tot += bs_popcnt64(words[i]);
    }
    return tot;
}

static bool bs_param_is_signed(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t pi) {
    if (!u || !fn || pi >= fn->param_count) {
        return false;
    }
    uint16_t sl = fn->params[pi].slot_idx;
    if (sl >= u->slot_count) {
        return false;
    }
    uint8_t tk = u->slots[sl].type_kind;
    return tk == (uint8_t)SEED_TY_I8 || tk == (uint8_t)SEED_TY_I16 ||
           tk == (uint8_t)SEED_TY_I32 || tk == (uint8_t)SEED_TY_I64 ||
           tk == (uint8_t)SEED_TY_SCALED;
}

static void bs_put_u64_hex(uint64_t v, seed_buf_t *out) {
    static const char kHex[17] = "0123456789ABCDEF";
    seed_buf_puts(out, "0x");
    bool started = false;
    for (uint32_t i = 0U; i < 16U; ++i) {
        uint32_t sh = (15U - i) * 4U;
        uint32_t d = (uint32_t)((v >> sh) & UINT64_C(0xF));
        if (d != 0U || started || i == 15U) {
            started = true;
            seed_buf_putc(out, kHex[d]);
        }
    }
}

static void bs_put_i64_lean(uint64_t v, seed_buf_t *out) {
    if ((v & UINT64_C(0x8000000000000000)) != UINT64_C(0)) {
        uint64_t mag = UINT64_C(0) - v;
        seed_buf_puts(out, "(-");
        seed_buf_put_u64(out, mag);
        seed_buf_putc(out, ')');
    } else {
        seed_buf_put_u64(out, v);
    }
}

static bool bs_sample_exists(uint32_t sample_cnt, const uint64_t *vals, uint32_t np) {
    for (uint32_t i = 0U; i < sample_cnt && i < BASIS_MAX_SAMPLES; ++i) {
        bool eq = true;
        for (uint32_t p = 0U; p < np && p < SEED_MAX_PARAMS; ++p) {
            if (g_bs_samples[i][p] != vals[p]) {
                eq = false;
                break;
            }
        }
        if (eq) {
            return true;
        }
    }
    return false;
}

static bool bs_add_sample(const seed_unit_t *u, uint32_t prop_fi, uint32_t np,
                          const uint64_t *vals, uint32_t *sample_cnt,
                          uint64_t *train_mask, uint64_t *viol_mask,
                          bool force_viol, bool *out_passed) {
    if (*sample_cnt >= BASIS_MAX_SAMPLES) {
        return false;
    }
    if (bs_sample_exists(*sample_cnt, vals, np)) {
        return false;
    }
    bool passed = false;
    bool ok = seed_interp_eval_prop(u, prop_fi, vals, np, &passed);
    if (!ok) {
        if (!force_viol) {
            return false;
        }
        passed = false;
    }
    if (force_viol) {
        passed = false;
    }
    uint32_t idx = *sample_cnt;
    for (uint32_t p = 0U; p < np && p < SEED_MAX_PARAMS; ++p) {
        g_bs_samples[idx][p] = vals[p];
    }
    g_bs_sample_pass[idx] = passed ? 1U : 0U;
    if (passed) {
        bs_mask_set(train_mask, idx);
    } else {
        bs_mask_set(viol_mask, idx);
    }
    (*sample_cnt)++;
    if (out_passed) {
        *out_passed = passed;
    }
    return true;
}

/* --- Base-Basis (1-variable axis-aligned bounds only) --- */

static bool bs_atom_eq(const seed_cegar_atom_t *a, const seed_cegar_atom_t *b) {
    return a->op == b->op && a->p0 == b->p0 && a->is_signed == b->is_signed &&
           a->imm == b->imm;
}

static bool bs_eval_base_atom(const seed_cegar_atom_t *a, const uint64_t *vals) {
    uint64_t v0 = vals[a->p0];
    switch ((seed_cegar_op_t)a->op) {
    case SEED_CG_NEQ_CONST:
        return v0 != a->imm;
    case SEED_CG_GT_CONST:
        if (a->is_signed) {
            return ((int64_t)v0) > ((int64_t)a->imm);
        }
        return v0 > a->imm;
    case SEED_CG_GE_CONST:
        if (a->is_signed) {
            return ((int64_t)v0) >= ((int64_t)a->imm);
        }
        return v0 >= a->imm;
    case SEED_CG_LT_CONST:
        if (a->is_signed) {
            return ((int64_t)v0) < ((int64_t)a->imm);
        }
        return v0 < a->imm;
    case SEED_CG_LE_CONST:
        if (a->is_signed) {
            return ((int64_t)v0) <= ((int64_t)a->imm);
        }
        return v0 <= a->imm;
    default:
        return true;
    }
}

static void bs_push_base_cand(uint32_t *cnt, uint8_t op, uint8_t p0, uint8_t is_signed,
                              uint32_t mdl, uint64_t imm) {
    if (*cnt >= BASIS_MAX_BASE_CANDS) {
        return;
    }
    seed_cegar_atom_t a;
    a.op = op;
    a.p0 = p0;
    a.p1 = p0;
    a.is_signed = is_signed;
    a.mdl_cost = mdl;
    a.imm = imm;
    for (uint32_t i = 0U; i < *cnt; ++i) {
        if (bs_atom_eq(&g_bs_base_cands[i], &a)) {
            return;
        }
    }
    g_bs_base_cands[*cnt] = a;
    (*cnt)++;
}

static uint32_t bs_build_base_cands(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                    uint32_t sample_cnt, uint32_t scar_cnt) {
    uint32_t cnt = 0U;
    uint32_t np = fn->param_count;
    if (np > SEED_MAX_PARAMS) {
        np = SEED_MAX_PARAMS;
    }
    static const uint64_t kUBounds[10] = {
        UINT64_C(0), UINT64_C(1), UINT64_C(2), UINT64_C(4), UINT64_C(8),
        UINT64_C(16), UINT64_C(32), UINT64_C(255), UINT64_C(65535),
        UINT64_C(0xFFFFFFFF)
    };
    for (uint32_t p = 0U; p < np; ++p) {
        bool sgn = bs_param_is_signed(u, fn, p);
        uint8_t ps = sgn ? 1U : 0U;
        if (sgn) {
            bs_push_base_cand(&cnt, (uint8_t)SEED_CG_GE_CONST, (uint8_t)p, ps, 16U, UINT64_C(0));
            bs_push_base_cand(&cnt, (uint8_t)SEED_CG_GT_CONST, (uint8_t)p, ps, 16U, UINT64_C(0));
        }
        for (uint32_t k = 0U; k < 10U; ++k) {
            bs_push_base_cand(&cnt, (uint8_t)SEED_CG_LE_CONST, (uint8_t)p, ps, 16U, kUBounds[k]);
            if (kUBounds[k] > UINT64_C(0)) {
                bs_push_base_cand(&cnt, (uint8_t)SEED_CG_LT_CONST, (uint8_t)p, ps, 16U,
                                  kUBounds[k]);
            }
        }
        /* Bounds from observed benign maxima */
        uint64_t max_b = UINT64_C(0);
        bool have_b = false;
        for (uint32_t si = 0U; si < sample_cnt && si < BASIS_MAX_SAMPLES; ++si) {
            if (!g_bs_sample_pass[si]) {
                continue;
            }
            uint64_t v = g_bs_samples[si][p];
            if (!have_b || (!sgn && v > max_b) || (sgn && ((int64_t)v) > ((int64_t)max_b))) {
                max_b = v;
                have_b = true;
            }
        }
        if (have_b) {
            bs_push_base_cand(&cnt, (uint8_t)SEED_CG_LE_CONST, (uint8_t)p, ps, 16U, max_b);
        }
        /* Bounds from Z3 scars */
        for (uint32_t si = 0U; si < scar_cnt && si < BASIS_MAX_SCARS; ++si) {
            uint64_t sv = g_bs_scars[si][p];
            bs_push_base_cand(&cnt, (uint8_t)SEED_CG_NEQ_CONST, (uint8_t)p, ps, 18U, sv);
            if (!sgn && sv > UINT64_C(0)) {
                bs_push_base_cand(&cnt, (uint8_t)SEED_CG_LT_CONST, (uint8_t)p, ps, 16U, sv);
                bs_push_base_cand(&cnt, (uint8_t)SEED_CG_LE_CONST, (uint8_t)p, ps, 16U,
                                  sv - UINT64_C(1));
            }
            bs_push_base_cand(&cnt, (uint8_t)SEED_CG_GT_CONST, (uint8_t)p, ps, 16U, sv);
            bs_push_base_cand(&cnt, (uint8_t)SEED_CG_GE_CONST, (uint8_t)p, ps, 16U, sv);
            if (sgn && ((int64_t)sv) > 0) {
                bs_push_base_cand(&cnt, (uint8_t)SEED_CG_LT_CONST, (uint8_t)p, ps, 16U, sv);
            }
        }
    }
    return cnt;
}

static void bs_fmt_base_atom_seed(const seed_cegar_atom_t *a, const seed_unit_t *u,
                                  const seed_fn_decl_t *fn, seed_buf_t *out) {
    char p0[SEED_MAX_IDENT];
    seed_sym_read(u, fn->params[a->p0].name_sym, p0, sizeof(p0));
    seed_buf_putc(out, '(');
    seed_buf_puts(out, p0);
    switch ((seed_cegar_op_t)a->op) {
    case SEED_CG_NEQ_CONST: seed_buf_puts(out, " != "); break;
    case SEED_CG_GT_CONST:  seed_buf_puts(out, " > ");  break;
    case SEED_CG_GE_CONST:  seed_buf_puts(out, " >= "); break;
    case SEED_CG_LT_CONST:  seed_buf_puts(out, " < ");  break;
    case SEED_CG_LE_CONST:  seed_buf_puts(out, " <= "); break;
    default:                seed_buf_puts(out, " == "); break;
    }
    if (a->is_signed) {
        seed_buf_put_i64(out, (int64_t)a->imm);
    } else {
        seed_buf_put_u64(out, a->imm);
    }
    seed_buf_putc(out, ')');
}

static bool bs_select_base_atom(uint32_t cand_cnt, uint32_t sample_cnt,
                                const uint64_t *viol_active, const uint64_t *train_all,
                                uint32_t chosen_cnt, uint32_t *out_idx,
                                uint32_t *out_vb) {
    uint32_t nwords = (sample_cnt + 63U) >> 6U;
    if (nwords > BASIS_SAMPLE_WORDS) {
        nwords = BASIS_SAMPLE_WORDS;
    }
    uint32_t total_train = bs_mask_count(train_all, nwords);
    bool found = false;
    uint32_t best_idx = 0U;
    uint32_t best_vb = 0U;
    uint32_t best_mdl = UINT32_C(0xFFFFFFFF);

    for (uint32_t ci = 0U; ci < cand_cnt && ci < BASIS_MAX_BASE_CANDS; ++ci) {
        bool dup = false;
        for (uint32_t gi = 0U; gi < chosen_cnt && gi < BASIS_MAX_BASE_ROUNDS; ++gi) {
            if (bs_atom_eq(&g_bs_base_cands[ci], &g_bs_base_chosen[gi])) {
                dup = true;
                break;
            }
        }
        if (dup) {
            continue;
        }
        for (uint32_t w = 0U; w < BASIS_SAMPLE_WORDS; ++w) {
            g_bs_base_masks[ci][w] = UINT64_C(0);
        }
        for (uint32_t si = 0U; si < sample_cnt && si < BASIS_MAX_SAMPLES; ++si) {
            if (bs_eval_base_atom(&g_bs_base_cands[ci], g_bs_samples[si])) {
                bs_mask_set(g_bs_base_masks[ci], si);
            }
        }
        uint32_t vb = 0U;
        uint32_t tk = 0U;
        for (uint32_t w = 0U; w < nwords; ++w) {
            uint64_t p = g_bs_base_masks[ci][w];
            vb += bs_popcnt64((~p) & viol_active[w]);
            tk += bs_popcnt64(p & train_all[w]);
        }
        /* Strictly preserve all benign witnesses */
        if (vb == 0U || tk != total_train) {
            continue;
        }
        uint32_t mdl = g_bs_base_cands[ci].mdl_cost;
        if (!found || vb > best_vb || (vb == best_vb && mdl < best_mdl)) {
            found = true;
            best_idx = ci;
            best_vb = vb;
            best_mdl = mdl;
        }
    }
    if (!found) {
        return false;
    }
    *out_idx = best_idx;
    *out_vb = best_vb;
    return true;
}

/* --- Lifted Basis Feature Synthesis --- */

static bool bs_lift_eq(const bs_lift_t *a, const bs_lift_t *b) {
    return a->kind == b->kind && a->p0 == b->p0 && a->p1 == b->p1 &&
           a->is_signed == b->is_signed && a->bound == b->bound &&
           a->scale == b->scale;
}

static bool bs_eval_lift(const bs_lift_t *f, const uint64_t *vals) {
    uint64_t v0 = vals[f->p0];
    uint64_t v1 = vals[f->p1];
    switch ((bs_lift_kind_t)f->kind) {
    case BS_LIFT_PARITY:
        return (((v0 ^ v1) & UINT64_C(1)) == UINT64_C(0));
    case BS_LIFT_DIFF_EQ:
        return v0 == v1;
    case BS_LIFT_DIAG_SUM: {
        if (f->is_signed) {
            if (((int64_t)v0) < 0 || ((int64_t)v1) < 0) {
                return false;
            }
        }
        uint64_t s = v0 + v1;
        return (s <= f->bound) && (s >= v0);
    }
    case BS_LIFT_NORM_LE: {
        if (f->is_signed) {
            if (((int64_t)v0) < 0 || ((int64_t)v1) < 0) {
                return false;
            }
        }
        if (v0 > f->scale || v1 > f->scale) {
            return false;
        }
        uint64_t r2 = (v0 * v0) + (v1 * v1);
        return r2 <= f->bound;
    }
    default:
        return false;
    }
}

static void bs_push_lift_cand(uint32_t *cnt, uint8_t kind, uint8_t p0, uint8_t p1,
                              uint8_t is_signed, uint32_t mdl, uint64_t bound,
                              uint64_t scale) {
    if (*cnt >= BASIS_MAX_LIFT_CANDS) {
        return;
    }
    bs_lift_t f;
    f.kind = kind;
    f.p0 = p0;
    f.p1 = p1;
    f.is_signed = is_signed;
    f.mdl_cost = mdl;
    f.bound = bound;
    f.scale = scale;
    for (uint32_t i = 0U; i < *cnt; ++i) {
        if (bs_lift_eq(&g_bs_lift_cands[i], &f)) {
            return;
        }
    }
    g_bs_lift_cands[*cnt] = f;
    (*cnt)++;
}

static uint64_t bs_norm_safe_scale(uint64_t r) {
    uint64_t s = bs_isqrt64(r);
    if (s > BASIS_NORM_SAFE_S) {
        s = BASIS_NORM_SAFE_S;
    }
    return s;
}

static uint32_t bs_build_lift_cands(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                    uint32_t sample_cnt, uint32_t scar_cnt) {
    uint32_t cnt = 0U;
    uint32_t np = fn->param_count;
    if (np > SEED_MAX_PARAMS) {
        np = SEED_MAX_PARAMS;
    }
    static const uint64_t kDiagBounds[12] = {
        UINT64_C(2), UINT64_C(4), UINT64_C(8), UINT64_C(10), UINT64_C(16),
        UINT64_C(32), UINT64_C(64), UINT64_C(128), UINT64_C(255), UINT64_C(256),
        UINT64_C(1024), UINT64_C(65535)
    };
    static const uint64_t kNormBounds[13] = {
        UINT64_C(1), UINT64_C(2), UINT64_C(4), UINT64_C(8), UINT64_C(9),
        UINT64_C(16), UINT64_C(25), UINT64_C(32), UINT64_C(64), UINT64_C(100),
        UINT64_C(128), UINT64_C(256), UINT64_C(1024)
    };

    for (uint32_t p0 = 0U; p0 < np; ++p0) {
        for (uint32_t p1 = p0 + 1U; p1 < np; ++p1) {
            bool sgn = bs_param_is_signed(u, fn, p0) || bs_param_is_signed(u, fn, p1);
            uint8_t ps = sgn ? 1U : 0U;
            uint32_t sgn_extra = sgn ? 8U : 0U;

            bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_PARITY, (uint8_t)p0, (uint8_t)p1,
                              ps, 10U, UINT64_C(0), UINT64_C(0));
            bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_DIFF_EQ, (uint8_t)p0, (uint8_t)p1,
                              ps, 10U, UINT64_C(0), UINT64_C(0));

            uint64_t max_b_sum = UINT64_C(0);
            bool have_b_sum = false;
            uint64_t min_v_sum = UINT64_C(0);
            bool have_v_sum = false;
            uint64_t max_b_r2 = UINT64_C(0);
            bool have_b_r2 = false;
            uint64_t min_v_r2 = UINT64_C(0);
            bool have_v_r2 = false;

            for (uint32_t si = 0U; si < sample_cnt && si < BASIS_MAX_SAMPLES; ++si) {
                uint64_t v0 = g_bs_samples[si][p0];
                uint64_t v1 = g_bs_samples[si][p1];
                if (sgn && (((int64_t)v0) < 0 || ((int64_t)v1) < 0)) {
                    continue;
                }
                uint64_t sum = v0 + v1;
                if (sum >= v0) {
                    if (g_bs_sample_pass[si]) {
                        if (!have_b_sum || sum > max_b_sum) {
                            max_b_sum = sum;
                            have_b_sum = true;
                        }
                    } else {
                        if (!have_v_sum || sum < min_v_sum) {
                            min_v_sum = sum;
                            have_v_sum = true;
                        }
                    }
                }
                if (v0 <= BASIS_NORM_SAFE_S && v1 <= BASIS_NORM_SAFE_S) {
                    uint64_t r2 = (v0 * v0) + (v1 * v1);
                    if (g_bs_sample_pass[si]) {
                        if (!have_b_r2 || r2 > max_b_r2) {
                            max_b_r2 = r2;
                            have_b_r2 = true;
                        }
                    } else {
                        if (!have_v_r2 || r2 < min_v_r2) {
                            min_v_r2 = r2;
                            have_v_r2 = true;
                        }
                    }
                }
            }

            if (have_b_sum) {
                bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_DIAG_SUM, (uint8_t)p0, (uint8_t)p1,
                                  ps, 14U + sgn_extra, max_b_sum, UINT64_C(0));
            }
            if (have_v_sum && min_v_sum > UINT64_C(0)) {
                bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_DIAG_SUM, (uint8_t)p0, (uint8_t)p1,
                                  ps, 14U + sgn_extra, min_v_sum - UINT64_C(1), UINT64_C(0));
            }
            for (uint32_t k = 0U; k < 12U; ++k) {
                bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_DIAG_SUM, (uint8_t)p0, (uint8_t)p1,
                                  ps, 14U + sgn_extra, kDiagBounds[k], UINT64_C(0));
            }
            for (uint32_t si = 0U; si < scar_cnt && si < BASIS_MAX_SCARS; ++si) {
                uint64_t v0 = g_bs_scars[si][p0];
                uint64_t v1 = g_bs_scars[si][p1];
                if (sgn && (((int64_t)v0) < 0 || ((int64_t)v1) < 0)) {
                    continue;
                }
                uint64_t sum = v0 + v1;
                if (sum >= v0 && sum > UINT64_C(0)) {
                    bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_DIAG_SUM, (uint8_t)p0, (uint8_t)p1,
                                      ps, 14U + sgn_extra, sum - UINT64_C(1), UINT64_C(0));
                }
            }

            if (have_b_r2) {
                uint64_t sc = bs_norm_safe_scale(max_b_r2);
                bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_NORM_LE, (uint8_t)p0, (uint8_t)p1,
                                  ps, 18U + sgn_extra, max_b_r2, sc);
            }
            if (have_v_r2 && min_v_r2 > UINT64_C(0)) {
                uint64_t r = min_v_r2 - UINT64_C(1);
                uint64_t sc = bs_norm_safe_scale(r);
                bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_NORM_LE, (uint8_t)p0, (uint8_t)p1,
                                  ps, 18U + sgn_extra, r, sc);
            }
            for (uint32_t k = 0U; k < 13U; ++k) {
                uint64_t r = kNormBounds[k];
                uint64_t sc = bs_norm_safe_scale(r);
                bs_push_lift_cand(&cnt, (uint8_t)BS_LIFT_NORM_LE, (uint8_t)p0, (uint8_t)p1,
                                  ps, 18U + sgn_extra, r, sc);
            }
        }
    }
    return cnt;
}

static void bs_fmt_lift_seed(const bs_lift_t *f, const seed_unit_t *u,
                             const seed_fn_decl_t *fn, seed_buf_t *out) {
    char p0[SEED_MAX_IDENT];
    char p1[SEED_MAX_IDENT];
    seed_sym_read(u, fn->params[f->p0].name_sym, p0, sizeof(p0));
    seed_sym_read(u, fn->params[f->p1].name_sym, p1, sizeof(p1));
    switch ((bs_lift_kind_t)f->kind) {
    case BS_LIFT_PARITY:
        seed_buf_puts(out, "((");
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " ^ ");
        seed_buf_puts(out, p1);
        seed_buf_puts(out, ") & 1) == 0");
        break;
    case BS_LIFT_DIFF_EQ:
        seed_buf_putc(out, '(');
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " == ");
        seed_buf_puts(out, p1);
        seed_buf_putc(out, ')');
        break;
    case BS_LIFT_DIAG_SUM:
        if (f->is_signed) {
            seed_buf_putc(out, '(');
            seed_buf_puts(out, p0);
            seed_buf_puts(out, " >= 0) && (");
            seed_buf_puts(out, p1);
            seed_buf_puts(out, " >= 0) && ");
        }
        seed_buf_puts(out, "((");
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " wrap+ ");
        seed_buf_puts(out, p1);
        seed_buf_puts(out, ") <= ");
        seed_buf_put_u64(out, f->bound);
        seed_buf_puts(out, ") && ((");
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " wrap+ ");
        seed_buf_puts(out, p1);
        seed_buf_puts(out, ") >= ");
        seed_buf_puts(out, p0);
        seed_buf_putc(out, ')');
        break;
    case BS_LIFT_NORM_LE:
        if (f->is_signed) {
            seed_buf_putc(out, '(');
            seed_buf_puts(out, p0);
            seed_buf_puts(out, " >= 0) && (");
            seed_buf_puts(out, p1);
            seed_buf_puts(out, " >= 0) && ");
        }
        seed_buf_putc(out, '(');
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " <= ");
        seed_buf_put_u64(out, f->scale);
        seed_buf_puts(out, ") && (");
        seed_buf_puts(out, p1);
        seed_buf_puts(out, " <= ");
        seed_buf_put_u64(out, f->scale);
        seed_buf_puts(out, ") && (((");
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " wrap* ");
        seed_buf_puts(out, p0);
        seed_buf_puts(out, ") wrap+ (");
        seed_buf_puts(out, p1);
        seed_buf_puts(out, " wrap* ");
        seed_buf_puts(out, p1);
        seed_buf_puts(out, ")) <= ");
        seed_buf_put_u64(out, f->bound);
        seed_buf_putc(out, ')');
        break;
    default:
        seed_buf_puts(out, "false");
        break;
    }
}

static void bs_fmt_lift_lean(const bs_lift_t *f, const seed_unit_t *u,
                             const seed_fn_decl_t *fn, seed_buf_t *out) {
    char p0[SEED_MAX_IDENT];
    char p1[SEED_MAX_IDENT];
    seed_sym_read(u, fn->params[f->p0].name_sym, p0, sizeof(p0));
    seed_sym_read(u, fn->params[f->p1].name_sym, p1, sizeof(p1));
    switch ((bs_lift_kind_t)f->kind) {
    case BS_LIFT_PARITY:
        seed_buf_puts(out, "(((");
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " ^^^ ");
        seed_buf_puts(out, p1);
        seed_buf_puts(out, ") &&& 1) == 0)");
        break;
    case BS_LIFT_DIFF_EQ:
        seed_buf_putc(out, '(');
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " == ");
        seed_buf_puts(out, p1);
        seed_buf_putc(out, ')');
        break;
    case BS_LIFT_DIAG_SUM:
        if (f->is_signed) {
            seed_buf_putc(out, '(');
            seed_buf_puts(out, p0);
            seed_buf_puts(out, " >= 0) && (");
            seed_buf_puts(out, p1);
            seed_buf_puts(out, " >= 0) && ");
        }
        seed_buf_puts(out, "((((");
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " + ");
        seed_buf_puts(out, p1);
        seed_buf_puts(out, ") % 18446744073709551616) <= ");
        seed_buf_put_u64(out, f->bound);
        seed_buf_puts(out, ") && (((");
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " + ");
        seed_buf_puts(out, p1);
        seed_buf_puts(out, ") % 18446744073709551616) >= ");
        seed_buf_puts(out, p0);
        seed_buf_puts(out, "))");
        break;
    case BS_LIFT_NORM_LE:
        if (f->is_signed) {
            seed_buf_putc(out, '(');
            seed_buf_puts(out, p0);
            seed_buf_puts(out, " >= 0) && (");
            seed_buf_puts(out, p1);
            seed_buf_puts(out, " >= 0) && ");
        }
        seed_buf_putc(out, '(');
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " <= ");
        seed_buf_put_u64(out, f->scale);
        seed_buf_puts(out, ") && (");
        seed_buf_puts(out, p1);
        seed_buf_puts(out, " <= ");
        seed_buf_put_u64(out, f->scale);
        seed_buf_puts(out, ") && (((((");
        seed_buf_puts(out, p0);
        seed_buf_puts(out, " * ");
        seed_buf_puts(out, p0);
        seed_buf_puts(out, ") % 18446744073709551616) + ((");
        seed_buf_puts(out, p1);
        seed_buf_puts(out, " * ");
        seed_buf_puts(out, p1);
        seed_buf_puts(out, ") % 18446744073709551616)) % 18446744073709551616) <= ");
        seed_buf_put_u64(out, f->bound);
        seed_buf_putc(out, ')');
        break;
    default:
        seed_buf_puts(out, "false");
        break;
    }
}

static bool bs_lift_better(uint32_t a, uint32_t b) {
    if (g_bs_lift_unblk[a] != g_bs_lift_unblk[b]) {
        return g_bs_lift_unblk[a] < g_bs_lift_unblk[b];
    }
    if (g_bs_lift_kept[a] != g_bs_lift_kept[b]) {
        return g_bs_lift_kept[a] > g_bs_lift_kept[b];
    }
    return g_bs_lift_cands[a].mdl_cost < g_bs_lift_cands[b].mdl_cost;
}

static uint32_t bs_rank_lift_cands(uint32_t cand_cnt, uint32_t sample_cnt,
                                   const uint64_t *viol_all, const uint64_t *train_all) {
    uint32_t nwords = (sample_cnt + 63U) >> 6U;
    if (nwords > BASIS_SAMPLE_WORDS) {
        nwords = BASIS_SAMPLE_WORDS;
    }
    uint32_t total_viol = bs_mask_count(viol_all, nwords);
    uint32_t ranked = 0U;

    for (uint32_t ci = 0U; ci < cand_cnt && ci < BASIS_MAX_LIFT_CANDS; ++ci) {
        for (uint32_t w = 0U; w < BASIS_SAMPLE_WORDS; ++w) {
            g_bs_lift_masks[ci][w] = UINT64_C(0);
        }
        for (uint32_t si = 0U; si < sample_cnt && si < BASIS_MAX_SAMPLES; ++si) {
            if (bs_eval_lift(&g_bs_lift_cands[ci], g_bs_samples[si])) {
                bs_mask_set(g_bs_lift_masks[ci], si);
            }
        }
        uint32_t vb = 0U;
        uint32_t tk = 0U;
        for (uint32_t w = 0U; w < nwords; ++w) {
            uint64_t p = g_bs_lift_masks[ci][w];
            vb += bs_popcnt64((~p) & viol_all[w]);
            tk += bs_popcnt64(p & train_all[w]);
        }
        if (tk == 0U) {
            continue;
        }
        uint32_t unblk = (total_viol >= vb) ? (total_viol - vb) : 0U;
        g_bs_lift_unblk[ci] = unblk;
        g_bs_lift_kept[ci] = tk;
        g_bs_lift_order[ranked++] = ci;
    }
    /* Stable insertion sort by (unblocked asc, train_kept desc, mdl asc) */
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

/* --- Source Rewriting & File IO --- */

static bool bs_rewrite_prop_source(const char *src, size_t len, const char *prop_name,
                                   const char *guard_expr, seed_buf_t *out) {
    size_t plen = seed_strlen(prop_name);
    size_t pos = 0U;
    size_t open_brace = 0U;
    size_t close_brace = 0U;
    bool found = false;

    while (pos + 10U < len) {
        if (src[pos] == '/' && src[pos + 1U] == '/') {
            while (pos < len && src[pos] != '\n') {
                pos++;
            }
            continue;
        }
        if (pos + 8U < len &&
            src[pos] == 'p' && src[pos + 1U] == 'r' && src[pos + 2U] == 'o' &&
            src[pos + 3U] == 'p' && src[pos + 4U] == 'e' && src[pos + 5U] == 'r' &&
            src[pos + 6U] == 't' && src[pos + 7U] == 'y' &&
            (src[pos + 8U] == ' ' || src[pos + 8U] == '\t')) {
            size_t j = pos + 8U;
            while (j < len && (src[j] == ' ' || src[j] == '\t')) {
                j++;
            }
            if (j < len && src[j] == '"') {
                j++;
                size_t ns = j;
                while (j < len && src[j] != '"') {
                    j++;
                }
                if (j - ns == plen) {
                    bool eq = true;
                    for (size_t k = 0U; k < plen; ++k) {
                        if (src[ns + k] != prop_name[k]) {
                            eq = false;
                            break;
                        }
                    }
                    if (eq) {
                        while (j < len && src[j] != '{') {
                            j++;
                        }
                        if (j < len) {
                            open_brace = j;
                            uint32_t depth = 1U;
                            j++;
                            bool instr = false;
                            while (j < len && depth > 0U) {
                                if (instr) {
                                    if (src[j] == '\\' && j + 1U < len) {
                                        j += 2U;
                                        continue;
                                    }
                                    if (src[j] == '"') {
                                        instr = false;
                                    }
                                } else if (src[j] == '/' && j + 1U < len && src[j + 1U] == '/') {
                                    while (j < len && src[j] != '\n') {
                                        j++;
                                    }
                                    continue;
                                } else if (src[j] == '"') {
                                    instr = true;
                                } else if (src[j] == '{') {
                                    depth++;
                                } else if (src[j] == '}') {
                                    depth--;
                                    if (depth == 0U) {
                                        close_brace = j;
                                        found = true;
                                        break;
                                    }
                                }
                                j++;
                            }
                        }
                    }
                }
            }
            if (found) {
                break;
            }
        }
        pos++;
    }
    if (!found) {
        return false;
    }
    for (size_t i = 0U; i <= open_brace; ++i) {
        seed_buf_putc(out, src[i]);
    }
    seed_buf_puts(out, "\n    if ");
    seed_buf_puts(out, guard_expr);
    seed_buf_puts(out, " {\n");
    for (size_t i = open_brace + 1U; i < close_brace; ++i) {
        if (src[i] == '\n') {
            seed_buf_putc(out, '\n');
            if (i + 1U < close_brace && src[i + 1U] != '\n') {
                seed_buf_puts(out, "    ");
            }
        } else {
            seed_buf_putc(out, src[i]);
        }
    }
    seed_buf_puts(out, "\n    }\n");
    for (size_t i = close_brace; i < len; ++i) {
        seed_buf_putc(out, src[i]);
    }
    return !out->overflow;
}

static size_t bs_read_file(const char *path, char *buf, size_t cap) {
    if (!path || !buf || cap < 2U) {
        return 0U;
    }
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        return 0U;
    }
    size_t n = fread(buf, 1U, cap - 1U, fp);
    fclose(fp);
    buf[n] = '\0';
    return n;
}

static bool bs_write_file(const char *path, const char *data, size_t len) {
    if (!path || !data) {
        return false;
    }
    FILE *fp = fopen(path, "wb");
    if (!fp) {
        return false;
    }
    size_t w = fwrite(data, 1U, len, fp);
    fclose(fp);
    return w == len;
}

static bool bs_slot_type_name(const seed_unit_t *u, uint16_t sl, char *dst, size_t cap) {
    if (!u || sl >= u->slot_count) {
        return false;
    }
    switch ((seed_ty_kind_t)u->slots[sl].type_kind) {
    case SEED_TY_U8:   seed_strcpy_s(dst, cap, "u8");  return true;
    case SEED_TY_I8:   seed_strcpy_s(dst, cap, "i8");  return true;
    case SEED_TY_U16:  seed_strcpy_s(dst, cap, "u16"); return true;
    case SEED_TY_I16:  seed_strcpy_s(dst, cap, "i16"); return true;
    case SEED_TY_U32:  seed_strcpy_s(dst, cap, "u32"); return true;
    case SEED_TY_I32:  seed_strcpy_s(dst, cap, "i32"); return true;
    case SEED_TY_U64:  seed_strcpy_s(dst, cap, "u64"); return true;
    case SEED_TY_I64:  seed_strcpy_s(dst, cap, "i64"); return true;
    default:           return false;
    }
}

static bool bs_verify_guard_sat_smt(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                    const char *guard_expr) {
    seed_buf_t pb;
    seed_buf_init(&pb, g_bs_probe, sizeof(g_bs_probe));
    seed_buf_puts(&pb, "namespace bs_sat_probe\nproperty \"probe\" (");
    for (uint32_t pi = 0U; pi < fn->param_count && pi < SEED_MAX_PARAMS; ++pi) {
        if (pi > 0U) {
            seed_buf_puts(&pb, ", ");
        }
        char pn[SEED_MAX_IDENT];
        char tn[16];
        seed_sym_read(u, fn->params[pi].name_sym, pn, sizeof(pn));
        if (!bs_slot_type_name(u, (uint16_t)fn->params[pi].slot_idx, tn, sizeof(tn))) {
            return false;
        }
        seed_buf_puts(&pb, pn);
        seed_buf_puts(&pb, ": ");
        seed_buf_puts(&pb, tn);
    }
    seed_buf_puts(&pb, ") {\n    if ");
    seed_buf_puts(&pb, guard_expr);
    seed_buf_puts(&pb, " {\n        assert_eq(0, 1)\n    }\n}\n");
    if (pb.overflow) {
        return false;
    }
    seed_memset_s(&g_bs_unit2, 0U, sizeof(g_bs_unit2));
    if (!seed_parse_source(&g_bs_unit2, g_bs_probe, pb.len) || g_bs_unit2.diag_count > 0U ||
        !seed_air_check_and_erase(&g_bs_unit2) || g_bs_unit2.diag_count > 0U) {
        return false;
    }
    for (uint32_t fi = 0U; fi < g_bs_unit2.fn_count; ++fi) {
        if (!g_bs_unit2.fns[fi].is_prop) {
            continue;
        }
        seed_smt_prop_res_t res;
        /* `if G { assert_eq(0, 1) }` is REFUTED (1) iff exists x such that G(x). */
        return seed_smt_prove_prop_guarded(&g_bs_unit2, fi, NULL, 0U, &res) == 1;
    }
    return false;
}

static void bs_emit_lean_cert(const seed_unit_t *u, const seed_fn_decl_t *fn,
                              const char *prop_name, const bs_lift_t *lift,
                              bool use_base, uint32_t base_cnt,
                              uint32_t scar_cnt, const uint64_t *benign_vals,
                              uint32_t mdl_before, uint32_t mdl_after,
                              seed_buf_t *out) {
    seed_buf_puts(out, "/- SPDX-License-Identifier: MIT -/\n");
    seed_buf_puts(out, "/- Auto-generated Pure-Init Lean 4 Basis-Lift Certificate (Seed v4.0) -/\n");
    seed_buf_puts(out, "namespace SeedBasisLiftCert_");
    seed_buf_puts(out, prop_name);
    seed_buf_puts(out, "\n\ndef liftedGuard");
    for (uint32_t pi = 0U; pi < fn->param_count && pi < SEED_MAX_PARAMS; ++pi) {
        char pn[SEED_MAX_IDENT];
        seed_sym_read(u, fn->params[pi].name_sym, pn, sizeof(pn));
        seed_buf_puts(out, " (");
        seed_buf_puts(out, pn);
        seed_buf_puts(out, bs_param_is_signed(u, fn, pi) ? " : Int)" : " : Nat)");
    }
    seed_buf_puts(out, " : Bool :=\n  ");
    if (!use_base && lift) {
        bs_fmt_lift_lean(lift, u, fn, out);
    } else if (base_cnt == 0U) {
        seed_buf_puts(out, "true");
    } else {
        for (uint32_t i = 0U; i < base_cnt && i < BASIS_MAX_BASE_ROUNDS; ++i) {
            if (i > 0U) {
                seed_buf_puts(out, " && ");
            }
            char pn[SEED_MAX_IDENT];
            seed_sym_read(u, fn->params[g_bs_base_chosen[i].p0].name_sym, pn, sizeof(pn));
            seed_buf_putc(out, '(');
            seed_buf_puts(out, pn);
            switch ((seed_cegar_op_t)g_bs_base_chosen[i].op) {
            case SEED_CG_NEQ_CONST: seed_buf_puts(out, " != "); break;
            case SEED_CG_GT_CONST:  seed_buf_puts(out, " > ");  break;
            case SEED_CG_GE_CONST:  seed_buf_puts(out, " >= "); break;
            case SEED_CG_LT_CONST:  seed_buf_puts(out, " < ");  break;
            case SEED_CG_LE_CONST:  seed_buf_puts(out, " <= "); break;
            default:                seed_buf_puts(out, " == "); break;
            }
            if (g_bs_base_chosen[i].is_signed) {
                bs_put_i64_lean(g_bs_base_chosen[i].imm, out);
            } else {
                seed_buf_put_u64(out, g_bs_base_chosen[i].imm);
            }
            seed_buf_putc(out, ')');
        }
    }
    seed_buf_puts(out, "\n\n");

    uint32_t max_emit = (scar_cnt > 8U) ? 8U : scar_cnt;
    for (uint32_t si = 0U; si < max_emit; ++si) {
        seed_buf_puts(out, "theorem scar_");
        seed_buf_put_u64(out, (uint64_t)si);
        seed_buf_puts(out, "_blocked : liftedGuard");
        for (uint32_t pi = 0U; pi < fn->param_count && pi < SEED_MAX_PARAMS; ++pi) {
            seed_buf_putc(out, ' ');
            if (bs_param_is_signed(u, fn, pi)) {
                bs_put_i64_lean(g_bs_scars[si][pi], out);
            } else {
                seed_buf_put_u64(out, g_bs_scars[si][pi]);
            }
        }
        seed_buf_puts(out, " = false := by decide\n");
    }
    if (benign_vals) {
        seed_buf_puts(out, "theorem benign_witness_kept : liftedGuard");
        for (uint32_t pi = 0U; pi < fn->param_count && pi < SEED_MAX_PARAMS; ++pi) {
            seed_buf_putc(out, ' ');
            if (bs_param_is_signed(u, fn, pi)) {
                bs_put_i64_lean(benign_vals[pi], out);
            } else {
                seed_buf_put_u64(out, benign_vals[pi]);
            }
        }
        seed_buf_puts(out, " = true := by decide\n");
    }
    if (mdl_after < mdl_before) {
        seed_buf_puts(out, "theorem mdl_strict_drop : ");
        seed_buf_put_u64(out, (uint64_t)mdl_after);
        seed_buf_puts(out, " < ");
        seed_buf_put_u64(out, (uint64_t)mdl_before);
        seed_buf_puts(out, " := by decide\n");
    } else {
        seed_buf_puts(out, "theorem mdl_non_increase : ");
        seed_buf_put_u64(out, (uint64_t)mdl_after);
        seed_buf_puts(out, " <= ");
        seed_buf_put_u64(out, (uint64_t)mdl_before);
        seed_buf_puts(out, " := by decide\n");
    }
    seed_buf_puts(out, "\nend SeedBasisLiftCert_");
    seed_buf_puts(out, prop_name);
    seed_buf_putc(out, '\n');
}

static bool bs_verify_rewritten_unsat(const char *src, size_t slen, const char *prop_name,
                                      const char *guard_expr, bool has_imports) {
    seed_buf_t ob;
    seed_buf_init(&ob, g_bs_out, sizeof(g_bs_out));
    if (!bs_rewrite_prop_source(src, slen, prop_name, guard_expr, &ob)) {
        return false;
    }
    seed_memset_s(&g_bs_unit2, 0U, sizeof(g_bs_unit2));
    if (has_imports) {
        const char *tmp = "/tmp/seed_basis_verify.seed";
        if (!bs_write_file(tmp, g_bs_out, ob.len)) {
            return false;
        }
        if (!seed_parse_file_with_imports(&g_bs_unit2, tmp) || g_bs_unit2.diag_count > 0U ||
            !seed_air_check_and_erase(&g_bs_unit2) || g_bs_unit2.diag_count > 0U) {
            return false;
        }
    } else {
        if (!seed_parse_source(&g_bs_unit2, g_bs_out, ob.len) || g_bs_unit2.diag_count > 0U ||
            !seed_air_check_and_erase(&g_bs_unit2) || g_bs_unit2.diag_count > 0U) {
            return false;
        }
    }
    for (uint32_t fi = 0U; fi < g_bs_unit2.fn_count; ++fi) {
        if (!g_bs_unit2.fns[fi].is_prop) {
            continue;
        }
        char pn[SEED_MAX_IDENT];
        seed_sym_read(&g_bs_unit2, g_bs_unit2.fns[fi].recv_sym, pn, sizeof(pn));
        if (!seed_streq(pn, prop_name)) {
            continue;
        }
        seed_smt_prop_res_t res;
        return seed_smt_prove_prop_guarded(&g_bs_unit2, fi, NULL, 0U, &res) == 0;
    }
    return false;
}

static int bs_run(const char *in_path, const char *prop_name, const char *out_path,
                  const char *cert_path, seed_buf_t *log_out) {
    if (!in_path || !log_out) {
        return 1;
    }
    size_t slen = bs_read_file(in_path, g_bs_src, sizeof(g_bs_src));
    if (slen == 0U) {
        seed_buf_puts(log_out, "BASIS_LIFT_FAIL reason=cannot_read_input\n");
        return 1;
    }
    seed_memset_s(&g_bs_unit, 0U, sizeof(g_bs_unit));
    if (!seed_parse_file_with_imports(&g_bs_unit, in_path) || g_bs_unit.diag_count > 0U ||
        !seed_air_check_and_erase(&g_bs_unit) || g_bs_unit.diag_count > 0U) {
        seed_diag_format_agent(&g_bs_unit, log_out);
        return 2;
    }

    int32_t prop_fi = -1;
    char target_name[SEED_MAX_IDENT];
    target_name[0] = '\0';
    for (uint32_t fi = 0U; fi < g_bs_unit.fn_count; ++fi) {
        if (!g_bs_unit.fns[fi].is_prop) {
            continue;
        }
        char pn[SEED_MAX_IDENT];
        seed_sym_read(&g_bs_unit, g_bs_unit.fns[fi].recv_sym, pn, sizeof(pn));
        if (!prop_name || seed_streq(pn, prop_name)) {
            prop_fi = (int32_t)fi;
            seed_strcpy_s(target_name, sizeof(target_name), pn);
            break;
        }
    }
    if (prop_fi < 0) {
        seed_buf_puts(log_out, "BASIS_LIFT_FAIL reason=property_not_found\n");
        return 2;
    }

    const seed_fn_decl_t *fn = &g_bs_unit.fns[(uint32_t)prop_fi];
    uint32_t np = fn->param_count;
    if (np > SEED_MAX_PARAMS) {
        np = SEED_MAX_PARAMS;
    }

    /* 1. Seed concrete sample pool via seed_interp_eval_prop */
    uint32_t sample_cnt = 0U;
    uint32_t scar_cnt = 0U;
    uint64_t train_all[BASIS_SAMPLE_WORDS] = {0};
    uint64_t viol_all[BASIS_SAMPLE_WORDS] = {0};
    uint64_t tmp_vals[SEED_MAX_PARAMS] = {0};

    /* Small Cartesian grid so geometric corners (0,0)/(1,1)/(0,1)/(1,0)/(2,0)/(0,2)/(2,2) appear */
    if (np >= 2U) {
        static const uint64_t kGrid[9] = {
            UINT64_C(0), UINT64_C(1), UINT64_C(2), UINT64_C(3), UINT64_C(4),
            UINT64_C(8), UINT64_C(16), UINT64_C(17), UINT64_C(255)
        };
        for (uint32_t i = 0U; i < 9U && sample_cnt < BASIS_MAX_SAMPLES - BASIS_MAX_SCARS; ++i) {
            for (uint32_t j = 0U; j < 9U && sample_cnt < BASIS_MAX_SAMPLES - BASIS_MAX_SCARS; ++j) {
                for (uint32_t p = 0U; p < np; ++p) {
                    tmp_vals[p] = UINT64_C(0);
                }
                tmp_vals[0] = kGrid[i];
                tmp_vals[1] = kGrid[j];
                (void)bs_add_sample(&g_bs_unit, (uint32_t)prop_fi, np, tmp_vals,
                                    &sample_cnt, train_all, viol_all, false, NULL);
            }
        }
    }

    uint64_t rng = UINT64_C(0xBA51500400000001);
    for (uint32_t k = 0U; k < 48U && sample_cnt < BASIS_MAX_SAMPLES - BASIS_MAX_SCARS; ++k) {
        for (uint32_t p = 0U; p < np; ++p) {
            uint64_t r = bs_rng(&rng);
            if (k < 24U) {
                tmp_vals[p] = r & UINT64_C(0x1F);
            } else {
                tmp_vals[p] = r & UINT64_C(0xFFFF);
            }
        }
        (void)bs_add_sample(&g_bs_unit, (uint32_t)prop_fi, np, tmp_vals,
                            &sample_cnt, train_all, viol_all, false, NULL);
    }

    /* 2. Run Base-Basis (axis-aligned 1-var bounds only) loop & detect obstruction */
    uint64_t viol_active[BASIS_SAMPLE_WORDS];
    for (uint32_t w = 0U; w < BASIS_SAMPLE_WORDS; ++w) {
        viol_active[w] = viol_all[w];
    }

    uint32_t base_cnt = 0U;
    uint32_t base_atom_bits = 0U;
    uint32_t base_unblocked_scars = 0U;
    bool base_proved = false;
    bool obstruction = false;

    for (uint32_t r = 0U; r <= BASIS_MAX_BASE_ROUNDS; ++r) {
        seed_smt_prop_res_t res;
        int32_t st = seed_smt_prove_prop_guarded(&g_bs_unit, (uint32_t)prop_fi,
                                                 g_bs_base_chosen, base_cnt, &res);
        if (st == 0) {
            if (seed_smt_guard_is_sat(&g_bs_unit, (uint32_t)prop_fi,
                                      g_bs_base_chosen, base_cnt)) {
                base_proved = true;
                break;
            }
            obstruction = true;
            base_unblocked_scars = 1U;
            break;
        }
        if (st != 1) {
            obstruction = true;
            base_unblocked_scars = bs_mask_count(viol_active, BASIS_SAMPLE_WORDS);
            if (base_unblocked_scars == 0U) {
                base_unblocked_scars = 1U;
            }
            break;
        }

        if (scar_cnt < BASIS_MAX_SCARS) {
            bool dup_scar = false;
            for (uint32_t si = 0U; si < scar_cnt; ++si) {
                bool eq = true;
                for (uint32_t p = 0U; p < np; ++p) {
                    if (g_bs_scars[si][p] != res.cx_vals[p]) {
                        eq = false;
                        break;
                    }
                }
                if (eq) {
                    dup_scar = true;
                    break;
                }
            }
            if (!dup_scar) {
                for (uint32_t p = 0U; p < np; ++p) {
                    g_bs_scars[scar_cnt][p] = res.cx_vals[p];
                }
                scar_cnt++;
            }
        }
        (void)bs_add_sample(&g_bs_unit, (uint32_t)prop_fi, np, res.cx_vals,
                            &sample_cnt, train_all, viol_all, true, NULL);
        /* Refresh active violations with latest scar */
        for (uint32_t si = 0U; si < sample_cnt && si < BASIS_MAX_SAMPLES; ++si) {
            if (g_bs_sample_pass[si]) {
                continue;
            }
            bool kept = true;
            for (uint32_t gi = 0U; gi < base_cnt && gi < BASIS_MAX_BASE_ROUNDS; ++gi) {
                if (!bs_eval_base_atom(&g_bs_base_chosen[gi], g_bs_samples[si])) {
                    kept = false;
                    break;
                }
            }
            if (kept) {
                bs_mask_set(viol_active, si);
            } else {
                viol_active[si >> 6U] &= ~(UINT64_C(1) << (si & 63U));
            }
        }

        if (r == BASIS_MAX_BASE_ROUNDS || base_cnt >= BASIS_MAX_BASE_ROUNDS) {
            obstruction = true;
            base_unblocked_scars = bs_mask_count(viol_active, BASIS_SAMPLE_WORDS);
            if (base_unblocked_scars == 0U) {
                base_unblocked_scars = 1U;
            }
            break;
        }

        uint32_t bcand_cnt = bs_build_base_cands(&g_bs_unit, fn, sample_cnt, scar_cnt);
        uint32_t bidx = 0U;
        uint32_t bvb = 0U;
        if (!bs_select_base_atom(bcand_cnt, sample_cnt, viol_active, train_all,
                                 base_cnt, &bidx, &bvb)) {
            obstruction = true;
            base_unblocked_scars = bs_mask_count(viol_active, BASIS_SAMPLE_WORDS);
            if (base_unblocked_scars == 0U) {
                base_unblocked_scars = 1U;
            }
            break;
        }
        g_bs_base_chosen[base_cnt] = g_bs_base_cands[bidx];
        base_atom_bits += g_bs_base_cands[bidx].mdl_cost;
        base_cnt++;
        for (uint32_t w = 0U; w < BASIS_SAMPLE_WORDS; ++w) {
            viol_active[w] &= g_bs_base_masks[bidx][w];
        }
    }

    uint32_t mdl_before = base_atom_bits + (base_unblocked_scars * BASIS_MDL_SCAR_W);
    if (obstruction) {
        seed_buf_puts(log_out, "BASIS_OBSTRUCTION prop=");
        seed_buf_puts(log_out, target_name);
        seed_buf_puts(log_out, " base_atoms=");
        seed_buf_put_u64(log_out, (uint64_t)base_cnt);
        seed_buf_puts(log_out, " base_unblocked_scars=");
        seed_buf_put_u64(log_out, (uint64_t)base_unblocked_scars);
        seed_buf_puts(log_out, " base_mdl_bits=");
        seed_buf_put_u64(log_out, (uint64_t)mdl_before);
        seed_buf_putc(log_out, '\n');
    }

    /* 3. Synthesize & rank lifted basis features psi(p0, p1) */
    uint32_t lcand_cnt = bs_build_lift_cands(&g_bs_unit, fn, sample_cnt, scar_cnt);
    uint32_t ranked = bs_rank_lift_cands(lcand_cnt, sample_cnt, viol_all, train_all);
    bool have_lift = false;
    uint32_t chosen_lift_idx = 0U;
    uint32_t mdl_after = mdl_before;
    char gexpr[2048];
    gexpr[0] = '\0';
    bool has_imports = (g_bs_unit.import_count > 0U);

    for (uint32_t ri = 0U; ri < ranked && ri < 24U; ++ri) {
        uint32_t ci = g_bs_lift_order[ri];
        if (g_bs_lift_unblk[ci] > 0U) {
            break;
        }
        /* If base already proved without obstruction, only switch if strictly lower MDL */
        if (base_proved && g_bs_lift_cands[ci].mdl_cost >= mdl_before) {
            continue;
        }
        seed_buf_t gb;
        seed_buf_init(&gb, gexpr, sizeof(gexpr));
        bs_fmt_lift_seed(&g_bs_lift_cands[ci], &g_bs_unit, fn, &gb);
        if (gb.overflow) {
            continue;
        }
        if (!bs_verify_rewritten_unsat(g_bs_src, slen, target_name, gexpr, has_imports)) {
            continue;
        }
        if (!bs_verify_guard_sat_smt(&g_bs_unit, fn, gexpr)) {
            continue;
        }
        have_lift = true;
        chosen_lift_idx = ci;
        mdl_after = g_bs_lift_cands[ci].mdl_cost;
        break;
    }

    bool use_base = false;
    if (!have_lift) {
        if (!base_proved) {
            seed_buf_puts(log_out, "BASIS_LIFT_FAIL prop=");
            seed_buf_puts(log_out, target_name);
            seed_buf_puts(log_out, " reason=no_sound_lifted_basis\n");
            return 2;
        }
        use_base = true;
        seed_buf_t gb;
        seed_buf_init(&gb, gexpr, sizeof(gexpr));
        for (uint32_t i = 0U; i < base_cnt && i < BASIS_MAX_BASE_ROUNDS; ++i) {
            if (i > 0U) {
                seed_buf_puts(&gb, " && ");
            }
            bs_fmt_base_atom_seed(&g_bs_base_chosen[i], &g_bs_unit, fn, &gb);
        }
        mdl_after = mdl_before;
    }

    /* Confirm concrete benign witness satisfying chosen guard */
    uint64_t benign_witness[SEED_MAX_PARAMS] = {0};
    bool has_benign = false;
    for (uint32_t si = 0U; si < sample_cnt && si < BASIS_MAX_SAMPLES; ++si) {
        if (!g_bs_sample_pass[si]) {
            continue;
        }
        bool ok = true;
        if (!use_base) {
            ok = bs_eval_lift(&g_bs_lift_cands[chosen_lift_idx], g_bs_samples[si]);
        } else {
            for (uint32_t gi = 0U; gi < base_cnt && gi < BASIS_MAX_BASE_ROUNDS; ++gi) {
                if (!bs_eval_base_atom(&g_bs_base_chosen[gi], g_bs_samples[si])) {
                    ok = false;
                    break;
                }
            }
        }
        if (ok) {
            for (uint32_t p = 0U; p < np; ++p) {
                benign_witness[p] = g_bs_samples[si][p];
            }
            has_benign = true;
            break;
        }
    }
    if (!has_benign) {
        seed_buf_puts(log_out, "BASIS_LIFT_FAIL prop=");
        seed_buf_puts(log_out, target_name);
        seed_buf_puts(log_out, " reason=no_benign_witness\n");
        return 2;
    }

    if (out_path) {
        seed_buf_t ob;
        seed_buf_init(&ob, g_bs_out, sizeof(g_bs_out));
        if (!bs_rewrite_prop_source(g_bs_src, slen, target_name, gexpr, &ob) ||
            !bs_write_file(out_path, g_bs_out, ob.len)) {
            seed_buf_puts(log_out, "BASIS_LIFT_FAIL reason=rewrite_write_failed\n");
            return 2;
        }
    }

    if (cert_path) {
        seed_buf_t cb;
        seed_buf_init(&cb, g_bs_cert, sizeof(g_bs_cert));
        bs_emit_lean_cert(&g_bs_unit, fn, target_name,
                          have_lift ? &g_bs_lift_cands[chosen_lift_idx] : NULL,
                          use_base, base_cnt, scar_cnt, benign_witness,
                          mdl_before, mdl_after, &cb);
        if (cb.overflow || !bs_write_file(cert_path, g_bs_cert, cb.len)) {
            seed_buf_puts(log_out, "BASIS_LIFT_FAIL reason=cert_write_failed\n");
            return 2;
        }
    }

    /* Emit scar summary only if any were recorded */
    if (scar_cnt > 0U && !obstruction) {
        seed_buf_puts(log_out, "BASIS_SCAR prop=");
        seed_buf_puts(log_out, target_name);
        seed_buf_puts(log_out, " cx=(");
        for (uint32_t p = 0U; p < np; ++p) {
            if (p > 0U) {
                seed_buf_putc(log_out, ',');
            }
            bs_put_u64_hex(g_bs_scars[0][p], log_out);
        }
        seed_buf_puts(log_out, ")\n");
    }

    seed_buf_puts(log_out, "BASIS_LIFT_OK prop=");
    seed_buf_puts(log_out, target_name);
    seed_buf_puts(log_out, " obstruction=");
    seed_buf_puts(log_out, obstruction ? "1" : "0");
    seed_buf_puts(log_out, " lifted=\"");
    seed_buf_puts(log_out, gexpr);
    seed_buf_puts(log_out, "\" mdl_before=");
    seed_buf_put_u64(log_out, (uint64_t)mdl_before);
    seed_buf_puts(log_out, " mdl_after=");
    seed_buf_put_u64(log_out, (uint64_t)mdl_after);
    seed_buf_puts(log_out, " anti_vacuity=SAT\n");
    return 0;
}

int seed_basis_cli_main(uint32_t argc, char **argv) {
    if (argc < 2U) {
        puts("Usage: seed basis <in.seed> [--prop <name>] [-o <out.seed>] [--lean-cert <c.lean>]");
        return 1;
    }
    const char *in_path = argv[1];
    const char *prop_name = NULL;
    const char *out_path = NULL;
    const char *cert_path = NULL;

    for (uint32_t i = 2U; i < argc; ++i) {
        if (seed_streq(argv[i], "--prop") && i + 1U < argc) {
            prop_name = argv[++i];
        } else if (seed_streq(argv[i], "-o") && i + 1U < argc) {
            out_path = argv[++i];
        } else if (seed_streq(argv[i], "--lean-cert") && i + 1U < argc) {
            cert_path = argv[++i];
        }
    }

    seed_buf_t lb;
    seed_buf_init(&lb, g_bs_log, sizeof(g_bs_log));
    int rc = bs_run(in_path, prop_name, out_path, cert_path, &lb);
    fputs(g_bs_log, stdout);
    return rc;
}
