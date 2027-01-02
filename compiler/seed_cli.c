/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include <stdlib.h>
#include <sys/wait.h>
#include <unistd.h>

#include "seed_common.h"

/* ============================================================================
 * SEED_CLI — Zero-Heap Seed Compiler CLI (`build/seed`)
 * ============================================================================
 * Core subcommands (run `seed` with no args for the full usage listing):
 *   check, fix, fmt, test, run, prove, verify-tv, cegar, evidence, causal,
 *   rev, project, basis, synth, opt, catalog, build, emit-{pod,lean,wasm,
 *   arm64,r1cs}, audit-bin, mdl, phase, audit-lean, lens
 * ============================================================================ */

static seed_unit_t g_unit;
static seed_unit_t g_unit2;
static char g_src[SEED_MAX_SRC];
static char g_out[SEED_MAX_SRC];
static char g_r1cs_out[4194304];
static uint8_t g_bin[SEED_MAX_SRC];

static size_t read_all_file(const char *path, uint8_t *buf, size_t cap) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        return 0U;
    }
    size_t n = fread(buf, 1U, cap - 1U, fp);
    fclose(fp);
    buf[n] = 0U;
    return n;
}

static bool write_all_file(const char *path, const void *buf, size_t n) {
    FILE *fp = fopen(path, "wb");
    if (!fp) {
        return false;
    }
    size_t w = fwrite(buf, 1U, n, fp);
    fclose(fp);
    return w == n;
}

static const char *find_opt_val(uint32_t argc, char **argv, const char *flag) {
    for (uint32_t i = 1U; i + 1U < argc; ++i) {
        if (seed_streq(argv[i], flag)) {
            return argv[i + 1U];
        }
    }
    return NULL;
}

static bool load_and_check(const char *path, bool run_air) {
    if (!seed_parse_file_with_imports(&g_unit, path)) {
        if (g_unit.diag_count == 0U) {
            fprintf(stderr, "E0100 io:0 cannot read %s\n", path);
        }
        return false;
    }
    if (run_air) {
        (void)seed_air_check_and_erase(&g_unit);
    }
    return g_unit.diag_count == 0U;
}

static bool parse_u64_csv(const char *s, uint64_t *dst, uint32_t cap, uint32_t *out_cnt) {
    if (!s || !dst || !out_cnt) {
        return false;
    }
    uint32_t cnt = 0U;
    const char *p = s;
    if (*p == '\0') {
        *out_cnt = 0U;
        return true;
    }
    while (*p != '\0') {
        if (cnt >= cap) {
            return false;
        }
        char *endp = NULL;
        unsigned long long v = strtoull(p, &endp, 0);
        if (!endp || endp == p) {
            return false;
        }
        dst[cnt++] = (uint64_t)v;
        if (*endp == '\0') {
            break;
        }
        if (*endp != ',') {
            return false;
        }
        p = endp + 1;
        if (*p == '\0') {
            return false;
        }
    }
    *out_cnt = cnt;
    return true;
}

static void print_usage(void) {
    puts("Seed v7.0.0 (Discovery Engine, Measurement Interface, BN254 Groth16 iden3 R1CS/WTNS, Core Slimdown, Skill+CLI, Bidirectional ZK/R1CS, Exact Geom, Reversible CRDT, Policy Sheaf, Proof-Carrying Bounds E0302, Ring R4, Zero-Clang ARM64, Audit-Bin, DAG ARM64 TV, Per-Fn MDL, HoTT Fin<K>, CEGAR, QF_BV)");
    puts("Usage:");
    puts("  seed check [--agent] [--strict-bounds] [--bounds-report] <in.seed>");
    puts("  seed discover (--trace <f> | --seed <f.seed> --fn <name> [--bits <4..8>]) [--lean-out <c.lean>] [--seed-out <m.seed>]");
    puts("  seed thermo <in.seed> [--prove] [--strict]");
    puts("  seed holo <in.seed> [--stratify-out <out.seed>] [--strict]");
    puts("  seed fix --safe <in.seed> [-o <out.seed>]");
    puts("  seed fmt <in.seed> [-o <out.seed> | --check]");
    puts("  seed test <in.seed> [--cc|--arm64]");
    puts("  seed run <in.seed> [--fn <name>] [--cc|--arm64] [int_args...]");
    puts("  seed prove <in.seed> [--strict]");
    puts("  seed evidence <in.seed> [--strict]");
    puts("  seed causal <in.seed> [--dot <out.dot>] [--strict]");
    puts("  seed rev <in.seed> [--fn <name>] [-o <out_inv.seed>] [--prove]");
    puts("  seed project <in.seed> --profile <gpr|wasm|gpu|all> [-o <out.seed>] [--verify-smt]");
    puts("  seed basis <in.seed> [--prop <name>] [-o <out.seed>] [--lean-cert <c.lean>]");
    puts("  seed cegar <guard|synth|lean> ...");
    puts("  seed verify-tv <in.seed> [--arm64|--asm] [--strict]");
    puts("  seed synth <spec.smath> -o <out.seed> [--lean-cert <cert.lean>]");
    puts("  seed opt <in.seed> -o <out.seed> [--egraph] [--fuel N] [--verify-smt] [--lean-cert <cert.lean>] [--stats]");
    puts("  seed catalog --compact <in.seed>");
    puts("  seed build <in.seed> [-o <out.h|out.o>] [--with-pod] [--ring0-strict] [--native-arm64] [--egraph] [--lib <out.a>]");
    puts("  seed emit-pod <in.seed> -o <out.mjs>");
    puts("  seed emit-lean <in.seed> -o <out.lean> [--eval-main]");
    puts("  seed emit-wasm <in.seed> -o <out.wasm> [--wasm-pages <1..16>]");
    puts("  seed emit-arm64 <in.seed> -o <out.o|out> [--exec] [--fn <entry>]");
    puts("  seed emit-r1cs <in.seed> [--fn <name>] [--verify-smt] [--field z64|bn254] [--format text|iden3] [-o <out.r1cs>] [--witness <v0,v1,...> --wtns-out <out.wtns>]");
    puts("  seed audit-bin (--arm64|--wasm|--gpu) [--pure-gpr|--ring-vec|--zero-undef|--no-path-leaks|--branchless|--ring0|--fn <name>|--strict] <files...>");
    puts("  seed mdl (<a.seed> [b.seed] | --scan <dir> [--strict] [--max-ratio N] [--min-tokens N])");
    puts("  seed phase <in.seed> [--strict-phase] [--max-betti1 <N>]");
    puts("  seed audit-lean <in.lean> [--strict] [--max-bloat <N>] [--challenge <spec.lean>]");
    puts("  seed lens to-sdag <in.seed> -o <out.sdgr|out.sdgc> [--col] [--with-decls]");
    puts("  seed lens to-seed <in.sdag> -o <out.seed>");
}

static const char *cli_slice_suffix(uint8_t et) {
    if (et == (uint8_t)SEED_TY_U32) return "u32";
    if (et == (uint8_t)SEED_TY_U64) return "u64";
    if (et == (uint8_t)SEED_TY_I64) return "i64";
    return "u8";
}

static bool cli_build_static_lib(const seed_unit_t *u, const char *hdr_path, const char *lib_path,
                                 bool ring0_strict) {
    uint64_t pid = (uint64_t)getpid();
    char c_path[128];
    char o_path[128];
    seed_buf_t cb, ob;
    seed_buf_init(&cb, c_path, sizeof(c_path));
    seed_buf_puts(&cb, "/tmp/seed_lib_");
    seed_buf_put_u64(&cb, pid);
    seed_buf_puts(&cb, ".c");
    seed_buf_init(&ob, o_path, sizeof(o_path));
    seed_buf_puts(&ob, "/tmp/seed_lib_");
    seed_buf_put_u64(&ob, pid);
    seed_buf_puts(&ob, ".o");
    if (cb.overflow || ob.overflow) {
        return false;
    }

    bool uses_host_io = false;
    if (!ring0_strict) {
        for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
            if ((u->fns[fi].effect_mask & SEED_EFF_HOST_IO) != 0U) {
                uses_host_io = true;
                break;
            }
        }
    }

    seed_buf_t w;
    seed_buf_init(&w, g_src, sizeof(g_src));
    seed_buf_puts(&w, "/* Auto-generated by Seed v7.0.0 --lib wrapper */\n");
    if (uses_host_io) {
        seed_buf_puts(&w, "#define SEED_ENABLE_HOST_IO 1\n");
    }
    seed_buf_puts(&w, "#include \"");
    seed_buf_puts(&w, hdr_path);
    seed_buf_puts(&w, "\"\n\n");

    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        const seed_fn_decl_t *fn = &u->fns[fi];
        if (!fn->is_pub || fn->is_test || fn->is_prop) {
            continue;
        }
        if ((fn->effect_mask & SEED_EFF_GPU) != 0U) {
            continue;
        }
        if (ring0_strict && (fn->effect_mask & SEED_EFF_HOST_IO) != 0U) {
            continue;
        }
        char fname[SEED_MAX_IDENT];
        seed_sym_read(u, fn->name_sym, fname, sizeof(fname));
        bool ret_is_struct = false;
        uint32_t ret_ti = UINT32_C(0xFFFFFFFF);
        if (fn->ret_slot < u->slot_count) {
            const seed_slot_rec_t *rs = &u->slots[fn->ret_slot];
            if ((rs->type_kind == (uint8_t)SEED_TY_STRUCT ||
                 rs->type_kind == (uint8_t)SEED_TY_CELL64) &&
                rs->aux < u->type_count && !u->types[rs->aux].is_alias) {
                ret_is_struct = true;
                ret_ti = rs->aux;
            }
        }
        if (ret_is_struct) {
            char rtn[SEED_MAX_IDENT];
            seed_sym_read(u, u->types[ret_ti].name_sym, rtn, sizeof(rtn));
            seed_buf_puts(&w, "seed_pod_");
            seed_buf_puts(&w, rtn);
            seed_buf_putc(&w, ' ');
        } else {
            seed_buf_puts(&w, "uint64_t ");
        }
        seed_buf_puts(&w, "seed_abi_");
        seed_buf_puts(&w, fname);
        seed_buf_putc(&w, '(');
        if (fn->param_count == 0U) {
            seed_buf_puts(&w, "void");
        } else {
            for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
                if (pi > 0U) seed_buf_puts(&w, ", ");
                const seed_param_t *pr = &fn->params[pi];
                char pn[SEED_MAX_IDENT];
                seed_sym_read(u, pr->name_sym, pn, sizeof(pn));
                if (pr->slot_idx < u->slot_count &&
                    u->slots[pr->slot_idx].type_kind == (uint8_t)SEED_TY_SLICE) {
                    uint8_t se = u->slots[pr->slot_idx].pad0 > 0U
                                     ? u->slots[pr->slot_idx].pad0
                                     : (uint8_t)SEED_TY_U8;
                    seed_buf_puts(&w, "seed_slice_");
                    seed_buf_puts(&w, cli_slice_suffix(se));
                    seed_buf_puts(&w, "_t ");
                    seed_buf_puts(&w, pn);
                } else if (pr->type_idx < u->type_count && !u->types[pr->type_idx].is_alias) {
                    char tn[SEED_MAX_IDENT];
                    seed_sym_read(u, u->types[pr->type_idx].name_sym, tn, sizeof(tn));
                    seed_buf_puts(&w, pr->is_mut ? "seed_pod_" : "const seed_pod_");
                    seed_buf_puts(&w, tn);
                    seed_buf_puts(&w, " *");
                    seed_buf_puts(&w, pn);
                } else {
                    seed_buf_puts(&w, "uint64_t ");
                    seed_buf_puts(&w, pn);
                }
            }
        }
        seed_buf_puts(&w, ") { return seed_fn_");
        seed_buf_puts(&w, fname);
        seed_buf_putc(&w, '(');
        for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
            if (pi > 0U) seed_buf_puts(&w, ", ");
            char pn[SEED_MAX_IDENT];
            seed_sym_read(u, fn->params[pi].name_sym, pn, sizeof(pn));
            seed_buf_puts(&w, pn);
        }
        seed_buf_puts(&w, "); }\n");
    }
    if (w.overflow || !write_all_file(c_path, g_src, w.len)) {
        return false;
    }

    char cmd[512];
    seed_buf_t cmdb;
    seed_buf_init(&cmdb, cmd, sizeof(cmd));
    seed_buf_puts(&cmdb, "cc -std=c17 -O2 -Wall -Wextra ");
    if (ring0_strict) {
        seed_buf_puts(&cmdb, "-fno-jump-tables -fno-stack-protector ");
    }
    seed_buf_puts(&cmdb, "-I. -c ");
    seed_buf_puts(&cmdb, c_path);
    seed_buf_puts(&cmdb, " -o ");
    seed_buf_puts(&cmdb, o_path);
    if (cmdb.overflow) {
        (void)remove(c_path);
        return false;
    }
    int cc_rc = system(cmd);
    if (cc_rc == -1 || !WIFEXITED(cc_rc) || WEXITSTATUS(cc_rc) != 0) {
        (void)remove(c_path);
        (void)remove(o_path);
        return false;
    }
    seed_buf_init(&cmdb, cmd, sizeof(cmd));
    seed_buf_puts(&cmdb, "ar rcs ");
    seed_buf_puts(&cmdb, lib_path);
    seed_buf_putc(&cmdb, ' ');
    seed_buf_puts(&cmdb, o_path);
    if (cmdb.overflow) {
        (void)remove(c_path);
        (void)remove(o_path);
        return false;
    }
    int ar_rc = system(cmd);
    (void)remove(c_path);
    (void)remove(o_path);
    return (ar_rc != -1 && WIFEXITED(ar_rc) && WEXITSTATUS(ar_rc) == 0);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        print_usage();
        return 1;
    }
    uint32_t uargc = (uint32_t)argc;
    if (uargc > UINT32_C(1048576)) {
        return 1;
    }
    uint32_t sub_argc = uargc - 1U;
    char **sub_argv = argv + 1;
    const char *cmd = argv[1];
    seed_buf_t out;

    if (seed_streq(cmd, "fmt")) {
        return seed_fmt_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "test")) {
        return seed_test_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "run")) {
        return seed_run_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "prove")) {
        return seed_prove_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "verify-tv")) {
        return seed_verify_tv_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "cegar")) {
        return seed_cegar_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "evidence")) {
        return seed_evidence_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "thermo")) {
        return seed_thermo_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "holo")) {
        return seed_holo_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "causal")) {
        return seed_causal_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "rev")) {
        return seed_rev_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "project")) {
        return seed_project_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "basis")) {
        return seed_basis_cli_main(sub_argc, sub_argv);
    }
    if (seed_streq(cmd, "emit-arm64")) {
        return seed_emit_arm64_cli_main(sub_argc, sub_argv);
    }
    if (seed_streq(cmd, "audit-bin")) {
        return seed_audit_bin_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "synth")) {
        return seed_synth_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "opt")) {
        return seed_opt_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "mdl")) {
        return seed_mdl_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "phase")) {
        return seed_phase_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "audit-lean")) {
        return seed_audit_lean_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "discover")) {
        return seed_discover_cli_main(sub_argc, sub_argv);
    }

    if (seed_streq(cmd, "emit-r1cs")) {
        if (uargc < 3U) {
            fputs("ERROR: emit-r1cs requires <in.seed> [--fn <name>] [--verify-smt] [--field z64|bn254] [--format text|iden3] [-o <out.r1cs>] [--witness <v0,v1,...> --wtns-out <out.wtns>]\n", stderr);
            return 1;
        }
        const char *in = NULL;
        const char *fn_name = find_opt_val(uargc, argv, "--fn");
        const char *out_path = find_opt_val(uargc, argv, "-o");
        const char *field = find_opt_val(uargc, argv, "--field");
        const char *format = find_opt_val(uargc, argv, "--format");
        const char *witness_str = find_opt_val(uargc, argv, "--witness");
        const char *wtns_out = find_opt_val(uargc, argv, "--wtns-out");
        bool verify_smt = false;
        for (uint32_t i = 2U; i < uargc; ++i) {
            if (seed_streq(argv[i], "--fn") || seed_streq(argv[i], "-o") ||
                seed_streq(argv[i], "--field") || seed_streq(argv[i], "--format") ||
                seed_streq(argv[i], "--witness") || seed_streq(argv[i], "--wtns-out")) {
                ++i;
                continue;
            }
            if (seed_streq(argv[i], "--verify-smt")) {
                verify_smt = true;
                continue;
            }
            if (!in) {
                in = argv[i];
            }
        }
        if (!in) {
            fputs("ERROR: emit-r1cs missing input .seed file\n", stderr);
            return 1;
        }
        bool is_bn254 = false;
        if (!field || seed_streq(field, "z64")) {
            is_bn254 = false;
        } else if (seed_streq(field, "bn254")) {
            is_bn254 = true;
        } else {
            fputs("ERROR: emit-r1cs --field must be z64 or bn254\n", stderr);
            return 1;
        }
        bool is_iden3 = false;
        if (!format) {
            is_iden3 = is_bn254;
        } else if (seed_streq(format, "text")) {
            is_iden3 = false;
        } else if (seed_streq(format, "iden3")) {
            is_iden3 = true;
        } else {
            fputs("ERROR: emit-r1cs --format must be text or iden3\n", stderr);
            return 1;
        }
        if (is_iden3 && !is_bn254) {
            fputs("ERROR: emit-r1cs --format iden3 requires --field bn254\n", stderr);
            return 1;
        }
        if (!verify_smt && is_bn254 && !is_iden3) {
            fputs("ERROR: emit-r1cs --field bn254 supports --format iden3 (or --verify-smt)\n", stderr);
            return 1;
        }
        if ((witness_str != NULL) != (wtns_out != NULL)) {
            fputs("ERROR: emit-r1cs requires both --witness and --wtns-out together\n", stderr);
            return 1;
        }
        if (wtns_out && !is_bn254) {
            fputs("ERROR: emit-r1cs --wtns-out requires --field bn254\n", stderr);
            return 1;
        }
        if (!load_and_check(in, true)) {
            seed_buf_init(&out, g_out, sizeof(g_out));
            seed_diag_format_agent(&g_unit, &out);
            fputs(g_out, stderr);
            return 2;
        }
        if (verify_smt) {
            if (fn_name) {
                seed_buf_init(&out, g_out, sizeof(g_out));
                int rc = is_bn254 ? seed_r1cs_verify_bn254_equiv(&g_unit, fn_name, &out)
                                  : seed_r1cs_verify_equiv(&g_unit, fn_name, &out);
                if (out.len > 0U) {
                    fputs(g_out, stdout);
                }
                return rc;
            }
            uint32_t checked = 0U;
            uint32_t failed = 0U;
            for (uint32_t fi = 0U; fi < g_unit.fn_count; ++fi) {
                const seed_fn_decl_t *fn = &g_unit.fns[fi];
                if (!fn->is_pub || fn->is_test || fn->is_prop) {
                    continue;
                }
                char fname[SEED_MAX_IDENT];
                seed_sym_read(&g_unit, fn->name_sym, fname, sizeof(fname));
                seed_buf_init(&out, g_out, sizeof(g_out));
                int rc = is_bn254 ? seed_r1cs_verify_bn254_equiv(&g_unit, fname, &out)
                                  : seed_r1cs_verify_equiv(&g_unit, fname, &out);
                if (out.len > 0U) {
                    fputs(g_out, stdout);
                }
                checked++;
                if (rc != 0) {
                    failed++;
                }
            }
            if (checked == 0U) {
                fputs("ERROR: emit-r1cs found no public functions\n", stderr);
                return 2;
            }
            return (failed == 0U) ? 0 : 1;
        }
        if (!fn_name) {
            fputs("ERROR: emit-r1cs requires --fn <name> when emitting R1CS or WTNS\n", stderr);
            return 1;
        }
        if (is_bn254) {
            if (!out_path && !wtns_out) {
                fputs("ERROR: emit-r1cs --field bn254 requires -o <out.r1cs> and/or --wtns-out <out.wtns>\n", stderr);
                return 1;
            }
            if (out_path) {
                uint32_t nvars = 0U;
                uint32_t ncons = 0U;
                seed_buf_init(&out, g_r1cs_out, sizeof(g_r1cs_out));
                if (!seed_emit_r1cs_bn254_iden3(&g_unit, fn_name, &out, &nvars, &ncons)) {
                    fputs("ERROR: emit-r1cs bn254 iden3 failed (unsupported or unknown fn)\n", stderr);
                    return 1;
                }
                if (!write_all_file(out_path, g_r1cs_out, out.len)) {
                    return 1;
                }
                printf("R1CS_BN254_EMIT_OK file=%s fn=%s format=iden3 vars=%u cons=%u bytes=%zu\n",
                       out_path, fn_name, nvars, ncons, out.len);
            }
            if (wtns_out) {
                uint64_t args[SEED_MAX_PARAMS];
                uint32_t argc_w = 0U;
                if (!parse_u64_csv(witness_str, args, SEED_MAX_PARAMS, &argc_w)) {
                    fputs("ERROR: emit-r1cs invalid --witness list\n", stderr);
                    return 1;
                }
                uint64_t ret_val = UINT64_C(0);
                seed_buf_init(&out, g_r1cs_out, sizeof(g_r1cs_out));
                if (!seed_emit_wtns_bn254_iden3(&g_unit, fn_name, args, argc_w, &out, &ret_val)) {
                    fputs("ERROR: emit-r1cs wtns bn254 iden3 failed\n", stderr);
                    return 1;
                }
                if (!write_all_file(wtns_out, g_r1cs_out, out.len)) {
                    return 1;
                }
                printf("WTNS_BN254_EMIT_OK file=%s fn=%s format=iden3 pub_out=%llu bytes=%zu\n",
                       wtns_out, fn_name, (unsigned long long)ret_val, out.len);
            }
            return 0;
        }
        uint32_t nvars = 0U;
        uint32_t ncons = 0U;
        seed_buf_init(&out, g_out, sizeof(g_out));
        if (!seed_emit_r1cs(&g_unit, fn_name, &out, &nvars, &ncons)) {
            fputs("ERROR: emit-r1cs failed (unsupported or unknown fn)\n", stderr);
            return 1;
        }
        if (out_path) {
            if (!write_all_file(out_path, g_out, out.len)) {
                return 1;
            }
            printf("R1CS_EMIT_OK file=%s fn=%s vars=%u cons=%u bytes=%zu\n",
                   out_path, fn_name, nvars, ncons, out.len);
            return 0;
        }
        fputs(g_out, stdout);
        return 0;
    }

    if (seed_streq(cmd, "check")) {
        if (uargc < 3U) return 1;
        const char *in = NULL;
        bool strict_bounds = false;
        bool bounds_report = false;
        for (uint32_t i = 2U; i < uargc; ++i) {
            if (seed_streq(argv[i], "--agent")) {
                continue;
            } else if (seed_streq(argv[i], "--strict-bounds")) {
                strict_bounds = true;
            } else if (seed_streq(argv[i], "--bounds-report")) {
                bounds_report = true;
            } else if (!in) {
                in = argv[i];
            }
        }
        if (!in) return 1;
        bool ok = load_and_check(in, true);
        seed_bounds_stats_t bs;
        seed_memset_s(&bs, 0U, sizeof(bs));
        if (strict_bounds || bounds_report) {
            bool b_ok = seed_air_verify_bounds(&g_unit, strict_bounds, &bs);
            if (strict_bounds && (!b_ok || bs.unproved_accesses > 0U || bs.oob_errors > 0U)) {
                ok = false;
            }
            if (g_unit.diag_count > 0U) {
                ok = false;
            }
        }
        seed_buf_init(&out, g_out, sizeof(g_out));
        seed_diag_format_agent(&g_unit, &out);
        fputs(g_out, stdout);
        if (bounds_report) {
            printf("BOUNDS_REPORT proved=%u unproved=%u total=%u oob=%u\n",
                   bs.proved_accesses, bs.unproved_accesses,
                   bs.total_accesses, bs.oob_errors);
        }
        return ok ? 0 : 2;
    }

    if (seed_streq(cmd, "catalog")) {
        if (uargc < 3U) return 1;
        const char *in = (uargc >= 4U && seed_streq(argv[2], "--compact")) ? argv[3] : argv[2];
        if (!load_and_check(in, true)) {
            seed_buf_init(&out, g_out, sizeof(g_out));
            seed_diag_format_agent(&g_unit, &out);
            fputs(g_out, stderr);
            return 2;
        }
        seed_buf_init(&out, g_out, sizeof(g_out));
        seed_catalog_compact(&g_unit, &out);
        fputs(g_out, stdout);
        return 0;
    }

    if (seed_streq(cmd, "fix")) {
        if (uargc < 3U) return 1;
        const char *in = (uargc >= 4U && seed_streq(argv[2], "--safe")) ? argv[3] : argv[2];
        const char *out_path = find_opt_val(uargc, argv, "-o");
        size_t n = read_all_file(in, (uint8_t *)g_src, sizeof(g_src));
        if (n == 0U) {
            return 1;
        }
        seed_buf_init(&out, g_out, sizeof(g_out));
        if (!seed_fix_safe_source(g_src, n, &g_unit, &out)) {
            return 1;
        }
        if (out_path) {
            return write_all_file(out_path, g_out, out.len) ? 0 : 1;
        }
        fputs(g_out, stdout);
        return 0;
    }

    if (seed_streq(cmd, "build")) {
        if (uargc < 3U) {
            print_usage();
            return 1;
        }
        const char *in = argv[2];
        const char *out_path = find_opt_val(uargc, argv, "-o");
        const char *lib_path = find_opt_val(uargc, argv, "--lib");
        bool with_pod = false;
        bool ring0_strict = false;
        bool use_egraph = false;
        bool native_arm64 = false;
        for (uint32_t i = 1U; i < uargc; ++i) {
            if (seed_streq(argv[i], "--with-pod")) with_pod = true;
            if (seed_streq(argv[i], "--ring0-strict")) ring0_strict = true;
            if (seed_streq(argv[i], "--egraph")) use_egraph = true;
            if (seed_streq(argv[i], "--native-arm64")) native_arm64 = true;
        }
        if (!load_and_check(in, true)) {
            seed_buf_init(&out, g_out, sizeof(g_out));
            seed_diag_format_agent(&g_unit, &out);
            fputs(g_out, stderr);
            return 2;
        }
        if (use_egraph) {
            (void)seed_egraph_optimize(&g_unit, 8U, NULL, NULL);
        }
        if (native_arm64) {
            if (!out_path) {
                fputs("ERROR: build --native-arm64 requires -o <out.o>\n", stderr);
                return 1;
            }
            static uint8_t s_a64_obj[1048576];
            size_t n = seed_emit_arm64_obj(&g_unit, s_a64_obj, sizeof(s_a64_obj));
            if (n == 0U || !write_all_file(out_path, (const char *)s_a64_obj, n)) {
                return 1;
            }
            printf("BUILD_ARM64_OK file=%s bytes=%zu (0 clang)\n", out_path, n);
            return 0;
        }
        seed_buf_init(&out, g_out, sizeof(g_out));
        if (!seed_emit_c17_ex(&g_unit, &out, with_pod || g_unit.type_count > 0U, ring0_strict)) {
            return 1;
        }
        char derived_h[256];
        const char *hdr_path = out_path;
        if (lib_path && !hdr_path) {
            size_t llen = seed_strlen(lib_path);
            seed_buf_t hb;
            seed_buf_init(&hb, derived_h, sizeof(derived_h));
            if (llen >= 2U && lib_path[llen - 2U] == '.' && lib_path[llen - 1U] == 'a') {
                for (size_t i = 0U; i + 2U < llen; ++i) {
                    seed_buf_putc(&hb, lib_path[i]);
                }
                seed_buf_puts(&hb, ".h");
            } else {
                seed_buf_puts(&hb, lib_path);
                seed_buf_puts(&hb, ".h");
            }
            if (hb.overflow) {
                return 1;
            }
            hdr_path = derived_h;
        }
        if (hdr_path) {
            if (!write_all_file(hdr_path, g_out, out.len)) {
                return 1;
            }
        }
        if (lib_path) {
            if (!cli_build_static_lib(&g_unit, hdr_path, lib_path, ring0_strict)) {
                return 1;
            }
            return 0;
        }
        if (hdr_path) {
            return 0;
        }
        fputs(g_out, stdout);
        return 0;
    }

    if (seed_streq(cmd, "emit-pod")) {
        if (uargc < 3U) return 1;
        const char *in = argv[2];
        const char *out_path = find_opt_val(uargc, argv, "-o");
        if (!load_and_check(in, true)) {
            seed_buf_init(&out, g_out, sizeof(g_out));
            seed_diag_format_agent(&g_unit, &out);
            fputs(g_out, stderr);
            return 2;
        }
        (void)seed_air_stratify_scale(&g_unit);
        seed_buf_init(&out, g_out, sizeof(g_out));
        if (!seed_emit_pod_js(&g_unit, &out)) return 1;
        if (out_path) return write_all_file(out_path, g_out, out.len) ? 0 : 1;
        fputs(g_out, stdout);
        return 0;
    }

    if (seed_streq(cmd, "emit-lean")) {
        if (uargc < 3U) return 1;
        const char *in = argv[2];
        const char *out_path = find_opt_val(uargc, argv, "-o");
        bool eval_main = false;
        for (uint32_t i = 2U; i < uargc; ++i) {
            if (seed_streq(argv[i], "--eval-main")) eval_main = true;
        }
        if (!load_and_check(in, true)) {
            seed_buf_init(&out, g_out, sizeof(g_out));
            seed_diag_format_agent(&g_unit, &out);
            fputs(g_out, stderr);
            return 2;
        }
        (void)seed_air_stratify_scale(&g_unit);
        seed_buf_init(&out, g_out, sizeof(g_out));
        if (!seed_emit_lean_spec_ex(&g_unit, &out, eval_main)) return 1;
        if (out_path) return write_all_file(out_path, g_out, out.len) ? 0 : 1;
        fputs(g_out, stdout);
        return 0;
    }

    if (seed_streq(cmd, "emit-wasm")) {
        if (uargc < 3U) return 1;
        const char *in = argv[2];
        const char *out_path = find_opt_val(uargc, argv, "-o");
        const char *pages_s = find_opt_val(uargc, argv, "--wasm-pages");
        uint32_t wasm_pages = 0U;
        if (pages_s) {
            char *endp = NULL;
            unsigned long pv = strtoul(pages_s, &endp, 10);
            if (!endp || *endp != '\0' || pv < 1UL || pv > 16UL) {
                fputs("ERROR: --wasm-pages must be an integer in 1..16\n", stderr);
                return 1;
            }
            wasm_pages = (uint32_t)pv;
        }
        if (!out_path) {
            fputs("ERROR: emit-wasm requires -o <out.wasm>\n", stderr);
            return 1;
        }
        if (!load_and_check(in, true)) {
            seed_buf_init(&out, g_out, sizeof(g_out));
            seed_diag_format_agent(&g_unit, &out);
            fputs(g_out, stderr);
            return 2;
        }
        (void)seed_air_stratify_scale(&g_unit);
        size_t wlen = seed_emit_wasm_ex(&g_unit, g_bin, sizeof(g_bin), wasm_pages);
        if (wlen == 0U) return 1;
        return write_all_file(out_path, g_bin, wlen) ? 0 : 1;
    }

    if (seed_streq(cmd, "lens") && uargc >= 4U) {
        const char *sub = argv[2];
        const char *in = argv[3];
        const char *out_path = find_opt_val(uargc, argv, "-o");
        if (seed_streq(sub, "to-sdag")) {
            bool use_col = false;
            bool strip_sym = false;
            bool with_decls = false;
            for (uint32_t i = 1U; i < uargc; ++i) {
                if (seed_streq(argv[i], "--col")) use_col = true;
                if (seed_streq(argv[i], "--strip-sym")) strip_sym = true;
                if (seed_streq(argv[i], "--with-decls")) with_decls = true;
            }
            if (!load_and_check(in, true)) {
                seed_buf_init(&out, g_out, sizeof(g_out));
                seed_diag_format_agent(&g_unit, &out);
                fputs(g_out, stderr);
                return 2;
            }
            size_t blen = use_col
                              ? seed_sdag_encode_col_full(&g_unit, g_bin, sizeof(g_bin), !strip_sym,
                                                          with_decls)
                              : seed_sdag_encode_row(&g_unit, g_bin, sizeof(g_bin), !strip_sym);
            if (blen == 0U || !out_path) return 1;
            /* Verify lossless roundtrip immediately */
            bool rt_ok = use_col ? seed_sdag_decode_col(g_bin, blen, &g_unit2)
                                 : seed_sdag_decode_row(g_bin, blen, &g_unit2);
            if (!rt_ok || g_unit2.skel_count != g_unit.skel_count ||
                g_unit2.slot_count != g_unit.slot_count) {
                fputs("ERROR: SDAG roundtrip verification failed\n", stderr);
                return 3;
            }
            if (!write_all_file(out_path, g_bin, blen)) return 1;
            printf("SDAG-%c bytes=%zu skel=%u slot=%u sym=%u skel_hash=0x%016llX slot_hash=0x%016llX\n",
                   use_col ? 'C' : 'R', blen, g_unit.skel_count, g_unit.slot_count,
                   strip_sym ? 0U : g_unit.sym_bytes,
                   (unsigned long long)g_unit.skel_hash, (unsigned long long)g_unit.slot_hash);
            return 0;
        }
        if (seed_streq(sub, "to-seed")) {
            size_t n = read_all_file(in, g_bin, sizeof(g_bin));
            if (n < 64U) return 1;
            uint32_t magic = seed_get_u32_le(g_bin);
            bool ok = (magic == SEED_SDGC_MAGIC) ? seed_sdag_decode_col(g_bin, n, &g_unit)
                                                 : seed_sdag_decode_row(g_bin, n, &g_unit);
            if (!ok) return 1;
            seed_buf_init(&out, g_out, sizeof(g_out));
            seed_lens_emit_seed(&g_unit, &out);
            if (out_path) return write_all_file(out_path, g_out, out.len) ? 0 : 1;
            fputs(g_out, stdout);
            return 0;
        }
    }

    print_usage();
    return 1;
}
