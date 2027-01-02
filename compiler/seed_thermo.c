/* SPDX-License-Identifier: MIT */
#include <stdio.h>

#include "seed_common.h"

/* ============================================================================
 * SEED_THERMO — Landauer Erasure Ledger & Holographic Scale Analyzer (v5.1.0)
 * ============================================================================
 * Zero-heap Pure-C17 front-end for:
 *   1. `seed thermo <in.seed> [--prove] [--strict]`
 *      Reports per-function Landauer erased bit budget, dirty dropped locals
 *      (including Arena<N> at 8*N bits), verified clean ancillas, and optional
 *      universal Z3 QF_BV proof of `uncompute(anc) == 0`.
 *   2. `seed holo <in.seed> [--stratify-out <out.seed>] [--strict]`
 *      Reports per-function bounded holographic scale geometry (depth L,
 *      branching factor b, leaves b^(L-1), internal nodes, erasure horizon,
 *      Bekenstein stack bound, coupled Landauer bits) and optionally emits the
 *      acyclic Page-Wootters stratified `.seed` unit.
 * ============================================================================ */

static seed_unit_t g_th_unit;
static char g_th_buf[SEED_MAX_SRC];

static uint64_t th_pow_sat_u64(uint64_t base, uint32_t exp) {
    uint64_t acc = UINT64_C(1);
    for (uint32_t i = 0U; i < exp; ++i) {
        if (base != UINT64_C(0) && acc > (UINT64_C(0xFFFFFFFFFFFFFFFF) / base)) {
            return UINT64_C(0xFFFFFFFFFFFFFFFF);
        }
        acc *= base;
    }
    return acc;
}

static bool th_load_unit(const char *path, seed_buf_t *out) {
    if (!seed_parse_file_with_imports(&g_th_unit, path)) {
        if (g_th_unit.diag_count > 0U) {
            seed_diag_format_agent(&g_th_unit, out);
        } else {
            seed_buf_puts(out, "E0100 io:0 cannot read ");
            seed_buf_puts(out, path ? path : "");
            seed_buf_putc(out, '\n');
        }
        return false;
    }
    (void)seed_air_check_and_erase(&g_th_unit);
    if (g_th_unit.diag_count > 0U) {
        seed_diag_format_agent(&g_th_unit, out);
        return false;
    }
    return true;
}

bool seed_thermo_to_buf(const char *path, bool prove_smt, bool strict, seed_buf_t *out,
                        bool *ok_out) {
    if (!path || !out || !ok_out) return false;
    *ok_out = false;
    if (!th_load_unit(path, out)) {
        return true;
    }

    uint32_t fns = 0U;
    uint32_t rev_fns = 0U;
    uint64_t total_erase = UINT64_C(0);
    uint32_t exceeded = 0U;

    for (uint32_t fi = 0U; fi < g_th_unit.fn_count; ++fi) {
        const seed_fn_decl_t *fn = &g_th_unit.fns[fi];
        if (fn->is_test || fn->is_prop) continue;
        fns++;
        if (fn->erase_used == 0U) rev_fns++;
        total_erase += (uint64_t)fn->erase_used;

        bool has_cap = (fn->effect_mask & SEED_EFF_ERASE) != 0U;
        bool over = has_cap && (fn->erase_used > fn->erase_cap);
        if (over) exceeded++;
        char fname[SEED_MAX_IDENT];
        seed_sym_read(&g_th_unit, fn->name_sym, fname, sizeof(fname));
        seed_buf_puts(out, "THERMO_FN fn=");
        seed_buf_puts(out, fname);
        seed_buf_puts(out, " erase_bits=");
        seed_buf_put_u64(out, (uint64_t)fn->erase_used);
        seed_buf_puts(out, " cap=");
        if (has_cap) {
            seed_buf_put_u64(out, (uint64_t)fn->erase_cap);
        } else {
            seed_buf_puts(out, "unbounded");
        }
        seed_buf_puts(out, " dirty=");
        seed_buf_put_u64(out, (uint64_t)fn->dirty_locals);
        seed_buf_puts(out, " clean_anc=");
        seed_buf_put_u64(out, (uint64_t)fn->clean_ancillas);
        seed_buf_puts(out, " status=");
        if (over) seed_buf_puts(out, "EXCEEDED\n");
        else if (fn->erase_used == 0U) seed_buf_puts(out, "REVERSIBLE\n");
        else seed_buf_puts(out, "BOUNDED\n");
    }

    uint32_t smt_proved = 0U;
    uint32_t smt_failed = 0U;
    if (prove_smt) {
        if (!seed_air_stratify_scale(&g_th_unit)) {
            seed_diag_format_agent(&g_th_unit, out);
            return true;
        }
        int sr = seed_smt_prove_uncomputes(&g_th_unit, &smt_proved, &smt_failed, out);
        if (sr < 0 && strict) {
            seed_buf_puts(out, "THERMO_SMT_ERR z3 unavailable or lifted failed\n");
            return true;
        }
        seed_buf_puts(out, "THERMO_SMT proved=");
        seed_buf_put_u64(out, (uint64_t)smt_proved);
        seed_buf_puts(out, " failed=");
        seed_buf_put_u64(out, (uint64_t)smt_failed);
        seed_buf_putc(out, '\n');
    }

    bool ok = (exceeded == 0U) && (smt_failed == 0U) && (!strict || (fns == 0U || exceeded == 0U));
    *ok_out = ok;
    seed_buf_puts(out, ok ? "THERMO_OK fns=" : "THERMO_FAIL fns=");
    seed_buf_put_u64(out, (uint64_t)fns);
    seed_buf_puts(out, " reversible=");
    seed_buf_put_u64(out, (uint64_t)rev_fns);
    seed_buf_puts(out, " total_erase_bits=");
    seed_buf_put_u64(out, total_erase);
    seed_buf_putc(out, '\n');
    return true;
}

bool seed_holo_to_buf(const char *path, bool strict, seed_buf_t *out, bool *ok_out) {
    if (!path || !out || !ok_out) return false;
    *ok_out = false;
    if (!th_load_unit(path, out)) {
        return true;
    }

    uint32_t holo_fns = 0U;
    for (uint32_t fi = 0U; fi < g_th_unit.fn_count; ++fi) {
        const seed_fn_decl_t *fn = &g_th_unit.fns[fi];
        if ((fn->effect_mask & SEED_EFF_SCALE) == 0U) continue;
        holo_fns++;
        char fname[SEED_MAX_IDENT];
        seed_sym_read(&g_th_unit, fn->name_sym, fname, sizeof(fname));
        uint32_t L = (uint32_t)fn->scale_depth_max;
        uint32_t b = (uint32_t)fn->scale_branch_factor;
        uint64_t horizon = (b >= 3U && L >= 1U) ? th_pow_sat_u64((uint64_t)(b - 1U), L - 1U)
                                                : UINT64_C(1);
        seed_buf_puts(out, "HOLO_FN fn=");
        seed_buf_puts(out, fname);
        seed_buf_puts(out, " depth=");
        seed_buf_put_u64(out, (uint64_t)L);
        seed_buf_puts(out, " branch=");
        seed_buf_put_u64(out, (uint64_t)b);
        seed_buf_puts(out, " leaves=");
        seed_buf_put_u64(out, (uint64_t)fn->holo_leaves);
        seed_buf_puts(out, " internal=");
        seed_buf_put_u64(out, (uint64_t)fn->holo_internal_nodes);
        seed_buf_puts(out, " horizon=");
        seed_buf_put_u64(out, horizon);
        seed_buf_puts(out, " stack_est=");
        seed_buf_put_u64(out, (uint64_t)fn->stack_est);
        seed_buf_puts(out, " erase_bits=");
        seed_buf_put_u64(out, (uint64_t)fn->erase_used);
        seed_buf_putc(out, '\n');
    }

    if (strict && holo_fns == 0U) {
        seed_buf_puts(out, "HOLO_FAIL no Scale(L) functions found\n");
        return true;
    }
    *ok_out = true;
    seed_buf_puts(out, "HOLO_OK fns=");
    seed_buf_put_u64(out, (uint64_t)holo_fns);
    seed_buf_putc(out, '\n');
    return true;
}

int seed_thermo_cli_main(uint32_t argc, char **argv) {
    const char *path = NULL;
    bool prove_smt = false;
    bool strict = false;
    for (uint32_t i = 1U; i < argc; ++i) {
        if (seed_streq(argv[i], "--prove")) prove_smt = true;
        else if (seed_streq(argv[i], "--strict")) strict = true;
        else if (!path && argv[i][0] != '-') path = argv[i];
    }
    if (!path) {
        puts("Usage: seed thermo <in.seed> [--prove] [--strict]");
        return 1;
    }
    seed_buf_t out;
    seed_buf_init(&out, g_th_buf, sizeof(g_th_buf));
    bool ok = false;
    (void)seed_thermo_to_buf(path, prove_smt, strict, &out, &ok);
    fputs(g_th_buf, stdout);
    return ok ? 0 : 2;
}

int seed_holo_cli_main(uint32_t argc, char **argv) {
    const char *path = NULL;
    const char *strat_out = NULL;
    bool strict = false;
    for (uint32_t i = 1U; i < argc; ++i) {
        if (seed_streq(argv[i], "--strict")) strict = true;
        else if (seed_streq(argv[i], "--stratify-out") && i + 1U < argc) strat_out = argv[++i];
        else if (!path && argv[i][0] != '-') path = argv[i];
    }
    if (!path) {
        puts("Usage: seed holo <in.seed> [--stratify-out <out.seed>] [--strict]");
        return 1;
    }
    seed_buf_t out;
    seed_buf_init(&out, g_th_buf, sizeof(g_th_buf));
    bool ok = false;
    (void)seed_holo_to_buf(path, strict, &out, &ok);
    fputs(g_th_buf, stdout);
    if (!ok) return 2;

    if (strat_out) {
        if (!seed_air_stratify_scale(&g_th_unit)) {
            seed_buf_init(&out, g_th_buf, sizeof(g_th_buf));
            seed_diag_format_agent(&g_th_unit, &out);
            fputs(g_th_buf, stderr);
            return 2;
        }
        seed_buf_init(&out, g_th_buf, sizeof(g_th_buf));
        if (!seed_lens_emit_seed(&g_th_unit, &out) || out.overflow) {
            fputs("E0100 holo:0 stratify emit failed\n", stderr);
            return 2;
        }
        FILE *fp = fopen(strat_out, "wb");
        if (!fp) {
            fprintf(stderr, "E0100 holo:0 cannot write %s\n", strat_out);
            return 1;
        }
        size_t w = fwrite(g_th_buf, 1U, out.len, fp);
        fclose(fp);
        if (w != out.len) return 1;
        printf("HOLO_STRATIFIED file=%s fns=%u\n", strat_out, g_th_unit.fn_count);
    }
    return 0;
}
