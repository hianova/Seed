/* SPDX-License-Identifier: MIT */
#include <stdio.h>

#include "seed_common.h"

/* ============================================================================
 * SEED_EVIDENCE — Constructive B4 Bilattice Oracle Fusion Engine (Pillar 1)
 * ============================================================================
 * Replaces 1-bit pass/fail verdicts with Belnap-Dunn bilattice B4 = [t:1|f:1]:
 *   0 = BOT (00: unknown / skipped)
 *   1 = F   (01: refuted / false evidence)
 *   2 = T   (10: proved  / true evidence)
 *   3 = TOP (11: conflict across oracles/backends)
 *
 * Fuses four native Seed verification oracles:
 *   1. Concrete interpreter (`seed_interp_test_unit` + `seed_interp_eval_prop`)
 *   2. Universal QF_BV SMT prover (`seed_smt_prove_prop_guarded`)
 *   3. E-Graph translation validation (`seed_smt_verify_egraph_equiv`)
 *   4. Raw WASM 1.0 translation validation (`seed_smt_verify_wasm_equiv`)
 *
 * Strictly pure C17, zero heap, zero floats/doubles, zero network, NSW-0 clean.
 * ============================================================================ */

#define EV_B4_BOT UINT32_C(0)
#define EV_B4_F   UINT32_C(1)
#define EV_B4_T   UINT32_C(2)
#define EV_B4_TOP UINT32_C(3)

#define EV_PROP_PROBES UINT32_C(64)

static seed_unit_t g_ev_unit;
static seed_unit_t g_ev_opt;
static char g_ev_diag[32768];

static uint32_t ev_b4_kjoin(uint32_t a, uint32_t b) {
    return (a | b) & UINT32_C(3);
}

static const char *ev_b4_name(uint32_t v) {
    switch (v & UINT32_C(3)) {
    case EV_B4_BOT: return "BOT";
    case EV_B4_F:   return "F";
    case EV_B4_T:   return "T";
    default:        return "TOP";
    }
}

static uint64_t ev_splitmix64(uint64_t *state) {
    *state = *state + UINT64_C(0x9E3779B97F4A7C15);
    uint64_t z = *state;
    z = (z ^ (z >> 30U)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27U)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31U);
}

static void ev_tally(uint32_t v, uint32_t *cnt_t, uint32_t *cnt_f,
                     uint32_t *cnt_bot, uint32_t *cnt_top) {
    switch (v & UINT32_C(3)) {
    case EV_B4_T:   (*cnt_t)++; break;
    case EV_B4_F:   (*cnt_f)++; break;
    case EV_B4_TOP: (*cnt_top)++; break;
    default:        (*cnt_bot)++; break;
    }
}

static uint32_t ev_probe_prop_concrete(const seed_unit_t *u, uint32_t fn_idx) {
    static const uint64_t kEdges[8] = {
        UINT64_C(0), UINT64_C(1), UINT64_C(2), UINT64_C(7),
        UINT64_C(16), UINT64_C(42), UINT64_C(255), UINT64_C(1000)
    };
    if (!u || fn_idx >= u->fn_count) {
        return EV_B4_BOT;
    }
    const seed_fn_decl_t *fn = &u->fns[fn_idx];
    uint32_t pcnt = fn->param_count;
    if (pcnt > SEED_MAX_PARAMS) {
        pcnt = SEED_MAX_PARAMS;
    }
    uint64_t rng = UINT64_C(0x5EED0400CAFEBABE) ^ ((uint64_t)fn_idx * UINT64_C(0x9E3779B9));
    uint64_t args[SEED_MAX_PARAMS];
    for (uint32_t iter = 0U; iter < EV_PROP_PROBES; ++iter) {
        for (uint32_t pi = 0U; pi < pcnt; ++pi) {
            uint32_t sidx = fn->params[pi].slot_idx;
            uint8_t pty = (sidx < u->slot_count) ? u->slots[sidx].type_kind : (uint8_t)SEED_TY_U64;
            uint64_t val = UINT64_C(0);
            if (pty == (uint8_t)SEED_TY_BOOL) {
                val = ev_splitmix64(&rng) & UINT64_C(1);
            } else if (pty == (uint8_t)SEED_TY_U8 || pty == (uint8_t)SEED_TY_I8) {
                val = (iter < 8U) ? (kEdges[iter] & UINT64_C(0xFF))
                                  : (ev_splitmix64(&rng) & UINT64_C(0xFF));
            } else if (pty == (uint8_t)SEED_TY_U16 || pty == (uint8_t)SEED_TY_I16) {
                val = (iter < 8U) ? kEdges[iter]
                                  : (ev_splitmix64(&rng) & UINT64_C(0xFFFF));
            } else if (pty == (uint8_t)SEED_TY_U32 || pty == (uint8_t)SEED_TY_I32 ||
                       pty == (uint8_t)SEED_TY_I64 || pty == (uint8_t)SEED_TY_SCALED) {
                val = (iter < 8U) ? kEdges[iter]
                                  : (ev_splitmix64(&rng) & UINT64_C(0xFFFFFF));
            } else {
                val = (iter < 8U) ? kEdges[iter] : ev_splitmix64(&rng);
            }
            args[pi] = val;
        }
        bool passed = false;
        if (!seed_interp_eval_prop(u, fn_idx, args, pcnt, &passed)) {
            return EV_B4_BOT;
        }
        if (!passed) {
            return EV_B4_F;
        }
    }
    /* Finite sampling cannot prove universal validity: absence of refutation is BOT. */
    return EV_B4_BOT;
}

static uint32_t ev_tv_verdict(bool ok, uint32_t proved, uint32_t skipped, uint32_t refuted) {
    uint32_t v_flag = ok ? EV_B4_T : ((refuted > 0U) ? EV_B4_F : EV_B4_BOT);
    uint32_t v_cnt = EV_B4_BOT;
    if (refuted > 0U) {
        v_cnt = EV_B4_F;
    } else if (skipped > 0U) {
        v_cnt = EV_B4_BOT;
    } else if (proved > 0U) {
        v_cnt = EV_B4_T;
    }
    /* Detect internal return-flag vs counter contradiction (e.g., ok=true with refuted>0). */
    if ((v_flag == EV_B4_T && v_cnt == EV_B4_F) || (v_flag == EV_B4_F && v_cnt == EV_B4_T)) {
        return EV_B4_TOP;
    }
    return v_cnt;
}

int seed_evidence_cli_main(uint32_t argc, char **argv);

int seed_evidence_cli_main(uint32_t argc, char **argv) {
    if (argc < 2U || !argv || !argv[1]) {
        puts("Usage: seed evidence <in.seed> [--strict]");
        return 1;
    }
    const char *path = argv[1];
    bool strict = false;
    for (uint32_t i = 2U; i < argc; ++i) {
        if (argv[i] && seed_streq(argv[i], "--strict")) {
            strict = true;
        }
    }

    if (!seed_parse_file_with_imports(&g_ev_unit, path) || g_ev_unit.diag_count > 0U ||
        !seed_air_check_and_erase(&g_ev_unit) || g_ev_unit.diag_count > 0U) {
        seed_buf_t db;
        seed_buf_init(&db, g_ev_diag, sizeof(g_ev_diag));
        seed_diag_format_agent(&g_ev_unit, &db);
        fputs(g_ev_diag, stderr);
        return 2;
    }

    uint32_t cnt_t = 0U;
    uint32_t cnt_f = 0U;
    uint32_t cnt_bot = 0U;
    uint32_t cnt_top = 0U;

    /* Oracle 1: Concrete unit test suite (`seed_interp_test_unit`) */
    int interp_rc = 1;
    bool interp_ok = seed_interp_test_unit(&g_ev_unit, &interp_rc);
    uint32_t v_interp = EV_B4_BOT;
    const char *interp_detail = "unknown";
    if (!interp_ok) {
        v_interp = EV_B4_BOT;
        interp_detail = "unsupported";
    } else if (interp_rc == 0) {
        v_interp = EV_B4_T;
        interp_detail = "passed";
    } else {
        v_interp = EV_B4_F;
        interp_detail = "failed";
    }
    printf("EVIDENCE_ITEM kind=interp name=tests status=%s detail=%s\n",
           ev_b4_name(v_interp), interp_detail);
    ev_tally(v_interp, &cnt_t, &cnt_f, &cnt_bot, &cnt_top);

    /* Oracle 2: Per-property fusion of SMT (`seed_smt_prove_prop_guarded`) + Concrete oracle */
    uint32_t fn_limit = g_ev_unit.fn_count;
    if (fn_limit > SEED_MAX_FNS) {
        fn_limit = SEED_MAX_FNS;
    }
    for (uint32_t fi = 0U; fi < fn_limit; ++fi) {
        const seed_fn_decl_t *fn = &g_ev_unit.fns[fi];
        if (!fn->is_prop) {
            continue;
        }
        char pname[SEED_MAX_IDENT];
        seed_sym_read(&g_ev_unit, fn->recv_sym, pname, sizeof(pname));
        const char *pn = (pname[0] != '\0') ? pname : "unnamed";

        seed_smt_prop_res_t res;
        int32_t smt_st = seed_smt_prove_prop_guarded(&g_ev_unit, fi, NULL, 0U, &res);
        uint32_t v_smt = EV_B4_BOT;
        if (smt_st == 0) {
            v_smt = EV_B4_T;
        } else if (smt_st == 1) {
            v_smt = EV_B4_F;
        } else {
            v_smt = EV_B4_BOT;
        }

        uint32_t v_conc = ev_probe_prop_concrete(&g_ev_unit, fi);
        if (v_smt == EV_B4_F) {
            /* Cross-check SMT counterexample against concrete interpreter for conflict detection. */
            uint32_t cpc = res.param_count;
            if (cpc > SEED_MAX_PARAMS) {
                cpc = SEED_MAX_PARAMS;
            }
            bool cx_passed = false;
            if (seed_interp_eval_prop(&g_ev_unit, fi, res.cx_vals, cpc, &cx_passed)) {
                v_conc = cx_passed ? EV_B4_T : EV_B4_F;
            }
        }

        uint32_t v_fused = ev_b4_kjoin(v_smt, v_conc);
        printf("EVIDENCE_ITEM kind=prop name=%s status=%s smt=%s concrete=%s asserts=%u\n",
               pn, ev_b4_name(v_fused), ev_b4_name(v_smt), ev_b4_name(v_conc),
               res.asserts_checked);
        ev_tally(v_fused, &cnt_t, &cnt_f, &cnt_bot, &cnt_top);
    }

    /* Oracle 3: E-Graph Optimization Translation Validation */
    g_ev_opt = g_ev_unit;
    uint32_t eg_proved = 0U;
    uint32_t eg_skip = 0U;
    uint32_t eg_refuted = 0U;
    bool eg_opt_ok = seed_egraph_optimize(&g_ev_opt, 8U, NULL, NULL);
    uint32_t v_eg = EV_B4_BOT;
    if (eg_opt_ok) {
        bool eg_ok = seed_smt_verify_egraph_equiv(&g_ev_unit, &g_ev_opt,
                                                  &eg_proved, &eg_skip, &eg_refuted);
        v_eg = ev_tv_verdict(eg_ok, eg_proved, eg_skip, eg_refuted);
    }
    printf("EVIDENCE_ITEM kind=egraph_tv name=egraph_equiv status=%s proved=%u skipped=%u refuted=%u\n",
           ev_b4_name(v_eg), eg_proved, eg_skip, eg_refuted);
    ev_tally(v_eg, &cnt_t, &cnt_f, &cnt_bot, &cnt_top);

    /* Oracle 4: Raw WASM 1.0 Binary Translation Validation */
    uint32_t wm_proved = 0U;
    uint32_t wm_skip = 0U;
    uint32_t wm_refuted = 0U;
    bool wm_ok = seed_smt_verify_wasm_equiv(&g_ev_unit, &wm_proved, &wm_skip, &wm_refuted);
    uint32_t v_wm = ev_tv_verdict(wm_ok, wm_proved, wm_skip, wm_refuted);
    printf("EVIDENCE_ITEM kind=wasm_tv name=wasm_equiv status=%s proved=%u skipped=%u refuted=%u\n",
           ev_b4_name(v_wm), wm_proved, wm_skip, wm_refuted);
    ev_tally(v_wm, &cnt_t, &cnt_f, &cnt_bot, &cnt_top);

    printf("EVIDENCE_SUMMARY file=%s T=%u F=%u BOT=%u TOP=%u\n",
           path, cnt_t, cnt_f, cnt_bot, cnt_top);

    if (cnt_f > 0U || cnt_top > 0U) {
        return 2;
    }
    if (strict && cnt_bot > 0U) {
        return 2;
    }
    return 0;
}
