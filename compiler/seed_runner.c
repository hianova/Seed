/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include <stdlib.h>
#include <sys/wait.h>
#include <unistd.h>

#include "seed_common.h"

/* ============================================================================
 * SEED_RUNNER — Canonical Formatter, Test Runner & Direct Runner (v5.0.0)
 * ============================================================================
 * Zero-heap subcommands:
 *   seed fmt <in.seed> [-o <out.seed> | --check]
 *   seed test <in.seed> [--cc|--arm64]
 *   seed run <in.seed> [--fn <name>] [--cc|--arm64] [int_args...]
 * ============================================================================ */

static seed_unit_t g_run_unit;
static seed_unit_t g_run_unit2;
static char g_run_src[SEED_MAX_SRC];
static char g_run_out[SEED_MAX_SRC];
static char g_run_diag[SEED_MAX_SRC];
static uint8_t g_run_bin[SEED_MAX_SRC];

static size_t runner_read_file(const char *path, uint8_t *buf, size_t cap) {
    if (!path || !buf || cap < 2U) {
        return 0U;
    }
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        return 0U;
    }
    size_t n = fread(buf, 1U, cap - 1U, fp);
    fclose(fp);
    buf[n] = 0U;
    return n;
}

static bool runner_write_file(const char *path, const void *buf, size_t n) {
    if (!path || (!buf && n > 0U)) {
        return false;
    }
    FILE *fp = fopen(path, "wb");
    if (!fp) {
        return false;
    }
    size_t w = (n > 0U) ? fwrite(buf, 1U, n, fp) : 0U;
    fclose(fp);
    return w == n;
}

static const char *runner_find_opt(uint32_t argc, char **argv, const char *flag) {
    for (uint32_t i = 1U; i + 1U < argc; ++i) {
        if (seed_streq(argv[i], flag)) {
            return argv[i + 1U];
        }
    }
    return NULL;
}

static bool runner_has_flag(uint32_t argc, char **argv, const char *flag) {
    for (uint32_t i = 1U; i < argc; ++i) {
        if (seed_streq(argv[i], flag)) {
            return true;
        }
    }
    return false;
}

static int runner_exit_code(int rc) {
    if (rc == -1) {
        return 1;
    }
    if (WIFEXITED(rc)) {
        return WEXITSTATUS(rc);
    }
    return 1;
}

static bool runner_make_tmp_path(char *dst, size_t cap, const char *prefix, uint64_t pid,
                                 const char *ext) {
    seed_buf_t b;
    seed_buf_init(&b, dst, cap);
    seed_buf_puts(&b, prefix);
    seed_buf_put_u64(&b, pid);
    seed_buf_puts(&b, ext);
    return !b.overflow;
}

static bool runner_parse_u64_arg(const char *s, uint64_t *out) {
    if (!s || !out || s[0] == '\0') {
        return false;
    }
    bool neg = false;
    size_t i = 0U;
    if (s[i] == '-') {
        neg = true;
        i++;
    } else if (s[i] == '+') {
        i++;
    }
    if (s[i] == '\0') {
        return false;
    }
    uint64_t val = UINT64_C(0);
    if (s[i] == '0' && (s[i + 1U] == 'x' || s[i + 1U] == 'X')) {
        i += 2U;
        if (s[i] == '\0') {
            return false;
        }
        while (s[i] != '\0') {
            char ch = s[i];
            uint64_t d = UINT64_C(0);
            if (ch >= '0' && ch <= '9') {
                d = (uint64_t)(uint8_t)(ch - '0');
            } else if (ch >= 'a' && ch <= 'f') {
                d = (uint64_t)(uint8_t)(ch - 'a') + UINT64_C(10);
            } else if (ch >= 'A' && ch <= 'F') {
                d = (uint64_t)(uint8_t)(ch - 'A') + UINT64_C(10);
            } else {
                return false;
            }
            val = (val << 4U) | d;
            i++;
        }
    } else {
        while (s[i] != '\0') {
            char ch = s[i];
            if (ch < '0' || ch > '9') {
                return false;
            }
            uint64_t d = (uint64_t)(uint8_t)(ch - '0');
            val = val * UINT64_C(10) + d;
            i++;
        }
    }
    *out = neg ? (UINT64_C(0) - val) : val;
    return true;
}

static bool runner_unit_uses_host_io(const seed_unit_t *u) {
    if (!u) {
        return false;
    }
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        if ((u->fns[fi].effect_mask & SEED_EFF_HOST_IO) != 0U) {
            return true;
        }
    }
    return false;
}

static bool runner_compile_and_exec(const char *c_path, const char *bin_path, bool enable_host_io,
                                    int *out_exit) {
    char cmd[256];
    seed_buf_t cb;
    seed_buf_init(&cb, cmd, sizeof(cmd));
    seed_buf_puts(&cb, "cc -std=c17 -O2 -Wall -Wextra -Wno-unused-function ");
    if (enable_host_io) {
        seed_buf_puts(&cb, "-DSEED_ENABLE_HOST_IO ");
    }
    seed_buf_puts(&cb, c_path);
    seed_buf_puts(&cb, " -o ");
    seed_buf_puts(&cb, bin_path);
    if (cb.overflow) {
        return false;
    }
    int cc_rc = system(cmd);
    if (runner_exit_code(cc_rc) != 0) {
        *out_exit = 1;
        return false;
    }
    int run_rc = system(bin_path);
    *out_exit = runner_exit_code(run_rc);
    return true;
}

static void runner_print_diags(const seed_unit_t *u) {
    seed_buf_t db;
    seed_buf_init(&db, g_run_diag, sizeof(g_run_diag));
    seed_diag_format_agent(u, &db);
    fputs(g_run_diag, stderr);
}

static bool runner_is_valid_ident(const char *s) {
    if (!s || s[0] == '\0') {
        return false;
    }
    for (size_t i = 0U; s[i] != '\0'; ++i) {
        char c = s[i];
        bool ok = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                  (c == '_') || (i > 0U && c >= '0' && c <= '9');
        if (!ok) {
            return false;
        }
    }
    return true;
}

int seed_fmt_cli_main(uint32_t argc, char **argv) {
    const char *in_path = NULL;
    const char *out_path = runner_find_opt(argc, argv, "-o");
    bool check_only = runner_has_flag(argc, argv, "--check");

    for (uint32_t i = 1U; i < argc; ++i) {
        if (seed_streq(argv[i], "-o")) {
            if (i + 1U < argc) {
                i++;
            }
            continue;
        }
        if (seed_streq(argv[i], "--check")) {
            continue;
        }
        if (!in_path) {
            in_path = argv[i];
        }
    }

    if (!in_path) {
        fputs("Usage: seed fmt <in.seed> [-o <out.seed> | --check]\n", stderr);
        return 1;
    }

    size_t src_len = runner_read_file(in_path, (uint8_t *)g_run_src, sizeof(g_run_src));
    if (src_len == 0U) {
        fprintf(stderr, "E0100 io:0 cannot read %s\n", in_path);
        return 1;
    }

    (void)seed_parse_source(&g_run_unit, g_run_src, src_len);
    (void)seed_air_check_and_erase(&g_run_unit);
    if (g_run_unit.diag_count > 0U) {
        runner_print_diags(&g_run_unit);
        return 2;
    }

    size_t blen = seed_sdag_encode_col_full(&g_run_unit, g_run_bin, sizeof(g_run_bin), true, true);
    if (blen == 0U) {
        fputs("ERROR: SDGC encode failed during fmt\n", stderr);
        return 3;
    }
    if (!seed_sdag_decode_col(g_run_bin, blen, &g_run_unit2)) {
        fputs("ERROR: SDGC decode failed during fmt\n", stderr);
        return 3;
    }

    seed_buf_t out;
    seed_buf_init(&out, g_run_out, sizeof(g_run_out));
    if (!seed_lens_emit_seed(&g_run_unit2, &out) || out.overflow) {
        fputs("ERROR: canonical .seed emit failed\n", stderr);
        return 3;
    }

    if (check_only) {
        bool same = (out.len == src_len);
        if (same) {
            for (size_t i = 0U; i < src_len; ++i) {
                if (g_run_out[i] != g_run_src[i]) {
                    same = false;
                    break;
                }
            }
        }
        if (same) {
            return 0;
        }
        fprintf(stdout, "FMT_DIFF %s\n", in_path);
        return 2;
    }

    if (out_path) {
        return runner_write_file(out_path, g_run_out, out.len) ? 0 : 1;
    }
    (void)fwrite(g_run_out, 1U, out.len, stdout);
    return 0;
}

int seed_test_cli_main(uint32_t argc, char **argv) {
    if (argc < 2U) {
        fputs("Usage: seed test <in.seed> [--cc|--arm64]\n", stderr);
        return 1;
    }
    const char *in_path = NULL;
    bool force_cc = runner_has_flag(argc, argv, "--cc");
    bool use_arm64 = runner_has_flag(argc, argv, "--arm64");
    for (uint32_t i = 1U; i < argc; ++i) {
        if (!seed_streq(argv[i], "--cc") && !seed_streq(argv[i], "--arm64") && !in_path) {
            in_path = argv[i];
        }
    }
    if (!in_path) {
        fputs("Usage: seed test <in.seed> [--cc|--arm64]\n", stderr);
        return 1;
    }

    if (!seed_parse_file_with_imports(&g_run_unit, in_path)) {
        if (g_run_unit.diag_count > 0U) {
            runner_print_diags(&g_run_unit);
            return 2;
        }
        fprintf(stderr, "E0100 io:0 cannot read %s\n", in_path);
        return 1;
    }
    (void)seed_air_check_and_erase(&g_run_unit);
    if (g_run_unit.diag_count > 0U) {
        runner_print_diags(&g_run_unit);
        return 2;
    }
    (void)seed_air_stratify_scale(&g_run_unit);

    if (use_arm64 && !runner_unit_uses_host_io(&g_run_unit)) {
        int arm_exit = 0;
        if (seed_arm64_jit_test_unit(&g_run_unit, &arm_exit)) {
            return arm_exit;
        }
        fputs("ERROR: native ARM64 MAP_JIT test execution failed\n", stderr);
        return 1;
    }

    if (!force_cc && !runner_unit_uses_host_io(&g_run_unit)) {
        int interp_exit = 0;
        if (seed_interp_test_unit(&g_run_unit, &interp_exit)) {
            return interp_exit;
        }
    }

    seed_buf_t out;
    seed_buf_init(&out, g_run_out, sizeof(g_run_out));
    if (!seed_emit_c17_test_runner(&g_run_unit, &out) || out.overflow) {
        fputs("ERROR: test runner C17 emit failed\n", stderr);
        return 1;
    }

    uint64_t pid = (uint64_t)getpid();
    char c_path[96];
    char bin_path[96];
    if (!runner_make_tmp_path(c_path, sizeof(c_path), "/tmp/seed_test_", pid, ".c") ||
        !runner_make_tmp_path(bin_path, sizeof(bin_path), "/tmp/seed_test_", pid, ".bin")) {
        return 1;
    }

    if (!runner_write_file(c_path, g_run_out, out.len)) {
        fprintf(stderr, "E0100 io:0 cannot write %s\n", c_path);
        return 1;
    }

    int exit_code = 1;
    (void)runner_compile_and_exec(c_path, bin_path, runner_unit_uses_host_io(&g_run_unit),
                                  &exit_code);
    (void)remove(c_path);
    (void)remove(bin_path);
    return exit_code;
}

int seed_run_cli_main(uint32_t argc, char **argv) {
    const char *in_path = NULL;
    const char *fn_name = runner_find_opt(argc, argv, "--fn");
    bool force_cc = runner_has_flag(argc, argv, "--cc");
    bool use_arm64 = runner_has_flag(argc, argv, "--arm64");
    uint64_t call_args[SEED_MAX_PARAMS];
    uint32_t call_argc = 0U;

    if (!fn_name) {
        fn_name = "main";
    }
    if (!runner_is_valid_ident(fn_name)) {
        fprintf(stderr, "ERROR: invalid function name '%s'\n", fn_name);
        return 1;
    }

    for (uint32_t i = 1U; i < argc; ++i) {
        if (seed_streq(argv[i], "--fn")) {
            if (i + 1U < argc) {
                i++;
            }
            continue;
        }
        if (seed_streq(argv[i], "--cc") || seed_streq(argv[i], "--arm64")) {
            continue;
        }
        if (!in_path) {
            in_path = argv[i];
            continue;
        }
        if (call_argc >= SEED_MAX_PARAMS) {
            fputs("ERROR: too many arguments for seed run\n", stderr);
            return 1;
        }
        if (!runner_parse_u64_arg(argv[i], &call_args[call_argc])) {
            fprintf(stderr, "ERROR: invalid integer argument '%s'\n", argv[i]);
            return 1;
        }
        call_argc++;
    }

    if (!in_path) {
        fputs("Usage: seed run <in.seed> [--fn <name>] [--cc|--arm64] [int_args...]\n", stderr);
        return 1;
    }

    if (!seed_parse_file_with_imports(&g_run_unit, in_path)) {
        if (g_run_unit.diag_count > 0U) {
            runner_print_diags(&g_run_unit);
            return 2;
        }
        fprintf(stderr, "E0100 io:0 cannot read %s\n", in_path);
        return 1;
    }
    (void)seed_air_check_and_erase(&g_run_unit);
    if (g_run_unit.diag_count > 0U) {
        runner_print_diags(&g_run_unit);
        return 2;
    }
    (void)seed_air_stratify_scale(&g_run_unit);

    uint32_t fn_idx = UINT32_MAX;
    for (uint32_t i = 0U; i < g_run_unit.fn_count; ++i) {
        char name_buf[SEED_MAX_IDENT];
        seed_sym_read(&g_run_unit, g_run_unit.fns[i].name_sym, name_buf, sizeof(name_buf));
        if (seed_streq(name_buf, fn_name)) {
            fn_idx = i;
            break;
        }
    }
    if (fn_idx == UINT32_MAX) {
        fprintf(stderr, "ERROR: function '%s' not found in %s\n", fn_name, in_path);
        return 2;
    }

    const seed_fn_decl_t *fn = &g_run_unit.fns[fn_idx];
    if ((fn->effect_mask & SEED_EFF_GPU) != 0U) {
        fprintf(stderr, "ERROR: GPU kernel '%s' cannot run directly on CPU\n", fn_name);
        return 2;
    }
    if (call_argc != fn->param_count) {
        fprintf(stderr, "ERROR: function '%s' expects %u arg(s), got %u\n", fn_name,
                fn->param_count, call_argc);
        return 2;
    }
    for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
        const seed_param_t *pr = &fn->params[pi];
        if (pr->type_idx < g_run_unit.type_count && !g_run_unit.types[pr->type_idx].is_alias) {
            fprintf(stderr, "ERROR: struct/cell64 parameter %u not supported by CLI run\n", pi);
            return 2;
        }
    }

    if (use_arm64 && !runner_unit_uses_host_io(&g_run_unit)) {
        int arm_exit = 0;
        if (seed_arm64_jit_run_fn(&g_run_unit, fn_idx, call_args, call_argc, &arm_exit)) {
            return arm_exit;
        }
        fputs("ERROR: native ARM64 MAP_JIT run failed\n", stderr);
        return 1;
    }

    if (!force_cc && !runner_unit_uses_host_io(&g_run_unit)) {
        int interp_exit = 0;
        if (seed_interp_run_fn(&g_run_unit, fn_idx, call_args, call_argc, &interp_exit)) {
            return interp_exit;
        }
    }

    seed_buf_t out;
    seed_buf_init(&out, g_run_out, sizeof(g_run_out));
    if (!seed_emit_c17(&g_run_unit, &out, g_run_unit.type_count > 0U)) {
        fputs("ERROR: C17 emit failed for seed run\n", stderr);
        return 1;
    }

    bool is_struct_ret = false;
    uint32_t ret_ti = UINT32_MAX;
    if (fn->ret_slot < g_run_unit.slot_count) {
        const seed_slot_rec_t *rs = &g_run_unit.slots[fn->ret_slot];
        if ((rs->type_kind == (uint8_t)SEED_TY_STRUCT ||
             rs->type_kind == (uint8_t)SEED_TY_CELL64) &&
            rs->aux < g_run_unit.type_count &&
            !g_run_unit.types[rs->aux].is_alias) {
            is_struct_ret = true;
            ret_ti = rs->aux;
        }
    }

    seed_buf_puts(&out, "\n#include <stdio.h>\nint main(void) {\n");
    if (is_struct_ret) {
        char tn[SEED_MAX_IDENT];
        const seed_type_decl_t *td = &g_run_unit.types[ret_ti];
        seed_sym_read(&g_run_unit, td->name_sym, tn, sizeof(tn));
        seed_buf_puts(&out, "    seed_pod_");
        seed_buf_puts(&out, tn);
        seed_buf_puts(&out, " r = seed_fn_");
        seed_buf_puts(&out, fn_name);
        seed_buf_putc(&out, '(');
        for (uint32_t pi = 0U; pi < call_argc; ++pi) {
            if (pi > 0U) seed_buf_puts(&out, ", ");
            seed_buf_puts(&out, "UINT64_C(");
            seed_buf_put_u64(&out, call_args[pi]);
            seed_buf_putc(&out, ')');
        }
        seed_buf_puts(&out, ");\n    printf(\"");
        seed_buf_puts(&out, tn);
        seed_buf_puts(&out, " {");
        uint32_t printed = 0U;
        for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
            const seed_field_t *f = &td->fields[fi];
            if (f->type_kind == (uint8_t)SEED_TY_VECTOR) {
                continue;
            }
            char field_name[SEED_MAX_IDENT];
            seed_sym_read(&g_run_unit, f->name_sym, field_name, sizeof(field_name));
            seed_buf_puts(&out, (printed > 0U) ? ", " : " ");
            printed++;
            seed_buf_puts(&out, field_name);
            bool is_signed = (f->type_kind == (uint8_t)SEED_TY_I8 ||
                              f->type_kind == (uint8_t)SEED_TY_I16 ||
                              f->type_kind == (uint8_t)SEED_TY_I32 ||
                              f->type_kind == (uint8_t)SEED_TY_I64 ||
                              f->type_kind == (uint8_t)SEED_TY_SCALED);
            seed_buf_puts(&out, is_signed ? "=%lld" : "=%llu");
        }
        seed_buf_puts(&out, " }\\n\"");
        for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
            const seed_field_t *f = &td->fields[fi];
            if (f->type_kind == (uint8_t)SEED_TY_VECTOR) {
                continue;
            }
            char field_name[SEED_MAX_IDENT];
            seed_sym_read(&g_run_unit, f->name_sym, field_name, sizeof(field_name));
            bool is_signed = (f->type_kind == (uint8_t)SEED_TY_I8 ||
                              f->type_kind == (uint8_t)SEED_TY_I16 ||
                              f->type_kind == (uint8_t)SEED_TY_I32 ||
                              f->type_kind == (uint8_t)SEED_TY_I64 ||
                              f->type_kind == (uint8_t)SEED_TY_SCALED);
            seed_buf_puts(&out, is_signed ? ", (long long)r." : ", (unsigned long long)r.");
            seed_buf_puts(&out, field_name);
        }
        seed_buf_puts(&out, ");\n    return 0;\n}\n");
    } else {
        seed_buf_puts(&out, "    uint64_t r = seed_fn_");
        seed_buf_puts(&out, fn_name);
        seed_buf_putc(&out, '(');
        for (uint32_t pi = 0U; pi < call_argc; ++pi) {
            if (pi > 0U) seed_buf_puts(&out, ", ");
            seed_buf_puts(&out, "UINT64_C(");
            seed_buf_put_u64(&out, call_args[pi]);
            seed_buf_putc(&out, ')');
        }
        seed_buf_puts(&out, ");\n    printf(\"%llu\\n\", (unsigned long long)r);\n    return 0;\n}\n");
    }

    if (out.overflow) {
        fputs("ERROR: generated C17 runner overflowed buffer\n", stderr);
        return 1;
    }

    uint64_t pid = (uint64_t)getpid();
    char c_path[96];
    char bin_path[96];
    if (!runner_make_tmp_path(c_path, sizeof(c_path), "/tmp/seed_run_", pid, ".c") ||
        !runner_make_tmp_path(bin_path, sizeof(bin_path), "/tmp/seed_run_", pid, ".bin")) {
        return 1;
    }

    if (!runner_write_file(c_path, g_run_out, out.len)) {
        fprintf(stderr, "E0100 io:0 cannot write %s\n", c_path);
        return 1;
    }

    int exit_code = 1;
    (void)runner_compile_and_exec(c_path, bin_path, runner_unit_uses_host_io(&g_run_unit),
                                  &exit_code);
    (void)remove(c_path);
    (void)remove(bin_path);
    return exit_code;
}
