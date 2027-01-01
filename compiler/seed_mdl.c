/* SPDX-License-Identifier: MIT */
#include <stdio.h>

#include "seed_common.h"

/* ============================================================================
 * SEED_MDL — INFO Three-Fiber Structural alpha-MDL & KT Bit Analyzer (v0.5)
 * ============================================================================
 * Zero-heap, zero-float, zero-division (pure GPR integer log2_q16).
 * Grounds `INFO/Info/Coding.lean` and `INFO/Info/ProofMDL.lean` directly inside
 * the Seed compiler for single-module complexity and pairwise alpha-NCD /
 * Joint Delta-MDL refactoring analysis.
 * ============================================================================ */

static seed_unit_t g_mdl_a;
static seed_unit_t g_mdl_b;
static char g_mdl_src[SEED_MAX_SRC];
static uint8_t g_mdl_bin[SEED_MAX_SRC];

/* Pure-GPR Q8 log2(x) approximation (x >= 1): integer floor + linear frac */
static uint64_t mdl_log2_q8(uint64_t x) {
    if (x <= UINT64_C(1)) return UINT64_C(0);
    uint64_t bit = UINT64_C(63);
    while (bit > UINT64_C(0) && ((x >> bit) & UINT64_C(1)) == UINT64_C(0)) {
        bit--;
    }
    uint64_t rem = x - (UINT64_C(1) << bit);
    uint64_t frac = (bit >= UINT64_C(8)) ? (rem >> (bit - UINT64_C(8)))
                                         : (rem << (UINT64_C(8) - bit));
    return (bit << UINT64_C(8)) + frac;
}

/* Estimate KT / empirical self-information bits over Skeleton opcodes */
static uint64_t mdl_kt_bits(const seed_unit_t *u) {
    uint64_t hist[128];
    seed_memset_s(hist, 0U, sizeof(hist));
    uint64_t total = UINT64_C(0);
    for (uint32_t i = 1U; i < u->skel_count; ++i) {
        uint32_t op = (uint32_t)u->skel[i].op;
        if (op < 128U) {
            hist[op]++;
            total++;
        }
    }
    if (total == UINT64_C(0)) return UINT64_C(0);
    uint64_t log_tot = mdl_log2_q8(total);
    uint64_t bits_q8 = UINT64_C(0);
    for (uint32_t op = 0U; op < 128U; ++op) {
        if (hist[op] == UINT64_C(0)) continue;
        uint64_t log_c = mdl_log2_q8(hist[op]);
        uint64_t delta = (log_tot >= log_c) ? (log_tot - log_c) : UINT64_C(0);
        bits_q8 += hist[op] * delta;
    }
    /* Add KT model overhead: (k - 1)/2 * log2(N) */
    uint64_t active = UINT64_C(0);
    for (uint32_t op = 0U; op < 128U; ++op) {
        if (hist[op] > UINT64_C(0)) active++;
    }
    if (active > UINT64_C(1)) {
        bits_q8 += ((active - UINT64_C(1)) * log_tot) >> UINT64_C(1);
    }
    return (bits_q8 + UINT64_C(255)) >> UINT64_C(8);
}

static uint32_t mdl_total_magic(const seed_unit_t *u) {
    uint32_t m = 0U;
    for (uint32_t i = 0U; i < u->fn_count; ++i) {
        m += (uint32_t)u->fns[i].magic_used;
    }
    return m;
}

static bool mdl_load_unit(const char *path, seed_unit_t *u, size_t *out_sdgc) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return false;
    size_t n = fread(g_mdl_src, 1U, sizeof(g_mdl_src) - 1U, fp);
    fclose(fp);
    if (n == 0U) return false;
    g_mdl_src[n] = '\0';
    (void)seed_parse_source(u, g_mdl_src, n);
    (void)seed_air_check_and_erase(u);
    if (u->diag_count > 0U) return false;
    *out_sdgc = seed_sdag_encode_col_full(u, g_mdl_bin, sizeof(g_mdl_bin), true, true);
    return *out_sdgc > 0U;
}

/* Hash 3-node local skeleton motifs (alpha-invariant structural fingerprint) */
static uint64_t mdl_motif_hash(const seed_unit_t *u, uint32_t i) {
    uint64_t h = UINT64_C(0xCBF29CE484222325);
    const seed_skel_node_t *n = &u->skel[i];
    h = (h ^ (uint64_t)n->op) * UINT64_C(0x100000001B3);
    if (n->op == SEED_OP_CONST) {
        h = (h ^ (uint64_t)n->a) * UINT64_C(0x100000001B3);
        h = (h ^ (uint64_t)n->b) * UINT64_C(0x100000001B3);
    } else if (n->op == SEED_OP_BVAR) {
        h = (h ^ (uint64_t)(n->a & 31U)) * UINT64_C(0x100000001B3);
    } else {
        uint8_t opa = (n->a > 0U && n->a < u->skel_count) ? u->skel[n->a].op : 0U;
        uint8_t opb = (n->b > 0U && n->b < u->skel_count) ? u->skel[n->b].op : 0U;
        h = (h ^ (uint64_t)opa) * UINT64_C(0x100000001B3);
        h = (h ^ (uint64_t)opb) * UINT64_C(0x100000001B3);
    }
    return h;
}

static uint64_t mdl_u64_div_approx(uint64_t num, uint64_t den) {
    if (den == UINT64_C(0)) return UINT64_C(0);
    /* Shift-subtract integer division (zero hardware div instruction) */
    uint64_t q = UINT64_C(0);
    uint64_t r = num;
    for (uint32_t k = 0U; k < 32U; ++k) {
        uint32_t sh = 31U - k;
        uint64_t d = den << sh;
        if ((d >> sh) == den && r >= d) {
            r -= d;
            q |= (UINT64_C(1) << sh);
        }
    }
    return q;
}

int seed_mdl_cli_main(uint32_t argc, char **argv) {
    uint64_t uargc = (uint64_t)argc;
    if (uargc < UINT64_C(2) || uargc > UINT64_C(64)) {
        puts("Usage: seed mdl <a.seed> [b.seed]");
        return 1;
    }
    size_t sdgc_a = 0U;
    if (!mdl_load_unit(argv[1], &g_mdl_a, &sdgc_a)) {
        printf("E0100 mdl:0 failed to load/check %s\n", argv[1]);
        return 2;
    }
    uint64_t kt_a = mdl_kt_bits(&g_mdl_a);
    uint32_t mag_a = mdl_total_magic(&g_mdl_a);
    if (uargc == UINT64_C(2)) {
        printf("MDL file=%s sdgc=%zu skel=%u slot=%u sym=%u kt_bits=%llu unfold_rank=%u magic=%u abi=0x%016llX\n",
               argv[1], sdgc_a, g_mdl_a.skel_count, g_mdl_a.slot_count, g_mdl_a.sym_bytes,
               (unsigned long long)kt_a, g_mdl_a.unfold_rank, mag_a,
               (unsigned long long)g_mdl_a.pod_abi_hash);
        return 0;
    }

    size_t sdgc_b = 0U;
    if (!mdl_load_unit(argv[2], &g_mdl_b, &sdgc_b)) {
        printf("E0100 mdl:0 failed to load/check %s\n", argv[2]);
        return 2;
    }
    uint64_t kt_b = mdl_kt_bits(&g_mdl_b);

    /* Count alpha-invariant shared local skeleton motifs (O(|A| + |B|) hash set) */
    uint64_t set_a[1024];
    uint8_t used_a[1024];
    seed_memset_s(used_a, 0U, sizeof(used_a));
    uint64_t uniq_a = UINT64_C(0);
    for (uint32_t i = 1U; i < g_mdl_a.skel_count; ++i) {
        uint64_t mh = mdl_motif_hash(&g_mdl_a, i);
        uint32_t slot = (uint32_t)(mh & UINT64_C(1023));
        for (uint32_t p = 0U; p < 1024U; ++p) {
            uint32_t idx = (slot + p) & 1023U;
            if (!used_a[idx]) {
                used_a[idx] = 1U;
                set_a[idx] = mh;
                uniq_a++;
                break;
            }
            if (set_a[idx] == mh) break;
        }
    }
    uint64_t shared = UINT64_C(0);
    uint64_t uniq_b = UINT64_C(0);
    uint8_t seen_b[1024];
    uint64_t set_b[1024];
    seed_memset_s(seen_b, 0U, sizeof(seen_b));
    for (uint32_t i = 1U; i < g_mdl_b.skel_count; ++i) {
        uint64_t mh = mdl_motif_hash(&g_mdl_b, i);
        uint32_t slot_b = (uint32_t)(mh & UINT64_C(1023));
        bool dup = false;
        for (uint32_t p = 0U; p < 1024U; ++p) {
            uint32_t idx = (slot_b + p) & 1023U;
            if (!seen_b[idx]) {
                seen_b[idx] = 1U;
                set_b[idx] = mh;
                uniq_b++;
                break;
            }
            if (set_b[idx] == mh) {
                dup = true;
                break;
            }
        }
        if (dup) continue;
        for (uint32_t p = 0U; p < 1024U; ++p) {
            uint32_t idx = (slot_b + p) & 1023U;
            if (!used_a[idx]) break;
            if (set_a[idx] == mh) {
                shared++;
                break;
            }
        }
    }
    uint64_t total_u = uniq_a + uniq_b;
    uint64_t max_u = (uniq_a >= uniq_b) ? uniq_a : uniq_b;
    uint64_t union_u = (total_u >= shared) ? (total_u - shared) : max_u;
    uint64_t min_u = (uniq_a <= uniq_b) ? uniq_a : uniq_b;
    /* alpha-NCD in Q16: (union - min) / max * 65536 */
    uint64_t diff_u = (union_u >= min_u) ? (union_u - min_u) : UINT64_C(0);
    uint64_t ncd_q16 = (max_u > UINT64_C(0)) ? mdl_u64_div_approx(diff_u << UINT64_C(16), max_u)
                                             : UINT64_C(0);
    /* Joint Delta-MDL saving estimate (bits saved by factoring shared motifs) */
    uint64_t saved_bits = shared * UINT64_C(24);
    uint64_t model_cost_bits = UINT64_C(64) + kt_a / UINT64_C(16) + kt_b / UINT64_C(16);
    int64_t joint_delta = (saved_bits >= model_cost_bits)
                              ? (int64_t)(saved_bits - model_cost_bits)
                              : -(int64_t)(model_cost_bits - saved_bits);
    printf("MDL_PAIR a_sdgc=%zu b_sdgc=%zu shared_skel=%llu alpha_ncd_q16=%llu joint_delta_bits=%lld\n",
           sdgc_a, sdgc_b, (unsigned long long)shared, (unsigned long long)ncd_q16,
           (long long)joint_delta);
    return 0;
}

bool seed_phase_format_to_buf(const seed_unit_t *u, const char *path, uint32_t max_betti1,
                              bool strict_phase, seed_buf_t *out, uint32_t *out_violations) {
    if (!u || !out) return false;
    uint32_t lin_cnt = 0U, trans_cnt = 0U, np_cnt = 0U, fn_seen = 0U, max_b1 = 0U;
    uint32_t viols = 0U;
    for (uint32_t i = 0U; i < u->fn_count; ++i) {
        const seed_fn_decl_t *fn = &u->fns[i];
        if (fn->is_test || fn->is_prop) continue;
        char fname[SEED_MAX_IDENT];
        seed_sym_read(u, fn->name_sym, fname, sizeof(fname));
        const char *cls = "TRANSITIONAL";
        if (fn->phase_class == 0U) {
            cls = "LINEAR_POD";
            lin_cnt++;
        } else if (fn->phase_class == 2U) {
            cls = "NONLINEAR_NP";
            np_cnt++;
        } else {
            trans_cnt++;
        }
        if ((uint32_t)fn->betti1 > max_b1) max_b1 = (uint32_t)fn->betti1;
        fn_seen++;
        bool bad_b1 = (max_betti1 > 0U && (uint32_t)fn->betti1 > max_betti1);
        bool bad_strict = (strict_phase && fn->phase_class == 2U && fn->betti1 >= 10U);
        const char *hint = (bad_b1 || bad_strict) ? "split_pod_cut" : "ok";
        if (bad_b1 || bad_strict) {
            viols++;
            seed_buf_puts(out, "E0413 ");
            seed_buf_puts(out, fname);
            seed_buf_putc(out, ':');
            seed_buf_put_u64(out, (uint64_t)fn->line);
            seed_buf_puts(out, " phase boundary exceeded (betti1=");
            seed_buf_put_u64(out, (uint64_t)fn->betti1);
            seed_buf_puts(out, ") | fix: split into POD Kan-Cut\n");
        }
        seed_buf_puts(out, "PHASE fn=");
        seed_buf_puts(out, fname);
        seed_buf_puts(out, " class=");
        seed_buf_puts(out, cls);
        seed_buf_puts(out, " mu_q16=");
        seed_buf_put_u64(out, (uint64_t)fn->mu_q16);
        seed_buf_puts(out, " betti1=");
        seed_buf_put_u64(out, (uint64_t)fn->betti1);
        seed_buf_puts(out, " lin=");
        seed_buf_put_u64(out, (uint64_t)fn->lin_ops);
        seed_buf_puts(out, " nl=");
        seed_buf_put_u64(out, (uint64_t)fn->nl_ops);
        seed_buf_puts(out, " magic=");
        seed_buf_put_u64(out, (uint64_t)fn->magic_used);
        seed_buf_puts(out, " | cut_hint=");
        seed_buf_puts(out, hint);
        seed_buf_putc(out, '\n');
    }
    seed_buf_puts(out, "PHASE_SUMMARY file=");
    seed_buf_puts(out, path ? path : "<mem>");
    seed_buf_puts(out, " fns=");
    seed_buf_put_u64(out, (uint64_t)fn_seen);
    seed_buf_puts(out, " LINEAR_POD=");
    seed_buf_put_u64(out, (uint64_t)lin_cnt);
    seed_buf_puts(out, " TRANSITIONAL=");
    seed_buf_put_u64(out, (uint64_t)trans_cnt);
    seed_buf_puts(out, " NONLINEAR_NP=");
    seed_buf_put_u64(out, (uint64_t)np_cnt);
    seed_buf_puts(out, " max_betti1=");
    seed_buf_put_u64(out, (uint64_t)max_b1);
    seed_buf_puts(out, " unfold_rank=");
    seed_buf_put_u64(out, (uint64_t)u->unfold_rank);
    seed_buf_putc(out, '\n');
    if (out_violations) *out_violations = viols;
    return !out->overflow;
}

int seed_phase_cli_main(uint32_t argc, char **argv) {
    uint64_t uargc = (uint64_t)argc;
    if (uargc < UINT64_C(2) || uargc > UINT64_C(64)) {
        puts("Usage: seed phase <in.seed> [--strict-phase] [--max-betti1 <N>]");
        return 1;
    }
    const char *path = argv[1];
    bool strict_phase = false;
    uint32_t max_betti1 = 0U;
    for (uint64_t i = UINT64_C(2); i < uargc; ++i) {
        if (seed_streq(argv[i], "--strict-phase")) {
            strict_phase = true;
        } else if (seed_streq(argv[i], "--max-betti1") && i + UINT64_C(1) < uargc) {
            const char *s = argv[i + UINT64_C(1)];
            uint32_t v = 0U;
            for (size_t k = 0U; s[k] >= '0' && s[k] <= '9' && k < 8U; ++k) {
                v = v * 10U + (uint32_t)(uint8_t)(s[k] - '0');
            }
            max_betti1 = v;
            i++;
        }
    }
    if (!seed_parse_file_with_imports(&g_mdl_a, path)) {
        printf("E0100 phase:0 cannot load %s\n", path);
        return 2;
    }
    (void)seed_air_check_and_erase(&g_mdl_a);
    if (g_mdl_a.diag_count > 0U) {
        seed_buf_t db;
        seed_buf_init(&db, g_mdl_src, sizeof(g_mdl_src));
        seed_diag_format_agent(&g_mdl_a, &db);
        fputs(g_mdl_src, stdout);
        return 2;
    }
    seed_buf_t out;
    seed_buf_init(&out, g_mdl_src, sizeof(g_mdl_src));
    uint32_t viols = 0U;
    (void)seed_phase_format_to_buf(&g_mdl_a, path, max_betti1, strict_phase, &out, &viols);
    fputs(g_mdl_src, stdout);
    return (viols > 0U) ? 2 : 0;
}
