/* SPDX-License-Identifier: MIT */
#include <stdio.h>

#include "seed_common.h"

/* ============================================================================
 * SEED_PKG — Zero-Heap Package Manager & Supply-Chain Capability Firewall (v0.6)
 * ============================================================================
 * Subcommands:
 *   seed pkg init <name> [--dir <d>]
 *   seed pkg add <name> <seed_file> [--caps pure|Observe,Entropy,Gpu,HostIO] [--dir <d>]
 *   seed pkg check [--dir <d>]
 *   seed pkg tree [--dir <d>]
 *   seed pkg audit [--dir <d>]
 *
 * Canonical `seed.manifest` (line-oriented, zero JSON overhead, zero heap):
 *   name=<pkg>
 *   version=0.6.0
 *   caps=<csv>
 *   dep <name> <path> <abi_hex> <allowed_caps>
 *
 * Hard invariants:
 *   - Zero heap allocation (all buffers static)
 *   - Strict unsigned arithmetic (uint32_t / uint64_t / size_t)
 *   - Supply-Chain Capability Firewall rejects any dep using Observe, Entropy,
 *     Gpu, or HostIO not allowed by its declared `allowed_caps` with E0403.
 * ============================================================================ */

#define SEED_PKG_MAX_DEPS      32U
#define SEED_PKG_MAX_MANIFEST  16384U
#define SEED_PKG_MAX_PATH      512U
#define SEED_PKG_MAX_OUT       65536U

#define SEED_PKG_FIREWALL_MASK \
    ((uint16_t)(SEED_EFF_OBSERVE | SEED_EFF_ENTROPY | SEED_EFF_HOST_IO | SEED_EFF_GPU))

typedef struct {
    char name[48];
    char path[256];
    uint64_t pinned_abi;
    uint16_t allowed_eff;
    char caps_str[64];
} seed_pkg_dep_t;

typedef struct {
    char name[48];
    char version[24];
    uint16_t pkg_allowed_eff;
    char caps_str[64];
    uint32_t dep_count;
    seed_pkg_dep_t deps[SEED_PKG_MAX_DEPS];
} seed_pkg_manifest_t;

static seed_unit_t g_pkg_unit;
static seed_pkg_manifest_t g_pkg_mf;
static char g_pkg_raw[SEED_PKG_MAX_MANIFEST];
static char g_pkg_out[SEED_PKG_MAX_OUT];
static char g_pkg_path_a[SEED_PKG_MAX_PATH];
static char g_pkg_path_b[SEED_PKG_MAX_PATH];

static bool pkg_is_space(uint8_t c) {
    return c == ' ' || c == '\t' || c == '\r' || c == '\n';
}

static bool pkg_file_exists(const char *path) {
    if (!path || path[0] == '\0') {
        return false;
    }
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        return false;
    }
    fclose(fp);
    return true;
}

static size_t pkg_read_file(const char *path, char *buf, size_t cap) {
    if (!path || !buf || cap == 0U) {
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

static bool pkg_write_file(const char *path, const char *buf, size_t len) {
    if (!path || !buf) {
        return false;
    }
    FILE *fp = fopen(path, "wb");
    if (!fp) {
        return false;
    }
    size_t w = fwrite(buf, 1U, len, fp);
    fclose(fp);
    return w == len;
}

static void pkg_join_path(char *dst, size_t cap, const char *dir, const char *rel) {
    if (!dst || cap == 0U) {
        return;
    }
    dst[0] = '\0';
    if (!rel || rel[0] == '\0') {
        seed_strcpy_s(dst, cap, dir ? dir : ".");
        return;
    }
    if (rel[0] == '/' || !dir || dir[0] == '\0' || seed_streq(dir, ".")) {
        seed_strcpy_s(dst, cap, rel);
        return;
    }
    size_t dlen = seed_strlen(dir);
    size_t pos = 0U;
    for (size_t i = 0U; i < dlen && pos + 1U < cap; ++i) {
        dst[pos++] = dir[i];
    }
    if (pos > 0U && dst[pos - 1U] != '/' && pos + 1U < cap) {
        dst[pos++] = '/';
    }
    for (size_t i = 0U; rel[i] != '\0' && pos + 1U < cap; ++i) {
        dst[pos++] = rel[i];
    }
    dst[pos] = '\0';
}

static void pkg_resolve_dep_path(char *dst, size_t cap, const char *dir, const char *rel) {
    pkg_join_path(dst, cap, dir, rel);
    if (!pkg_file_exists(dst) && pkg_file_exists(rel)) {
        seed_strcpy_s(dst, cap, rel);
    }
}

static bool pkg_str_eq_range(const char *s, size_t len, const char *lit) {
    size_t i = 0U;
    while (i < len && lit[i] != '\0') {
        if (s[i] != lit[i]) {
            return false;
        }
        i++;
    }
    return i == len && lit[i] == '\0';
}

static bool pkg_parse_hex64(const char *s, uint64_t *out) {
    if (!s || !out || s[0] == '\0') {
        return false;
    }
    size_t i = 0U;
    if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) {
        i = 2U;
    }
    if (s[i] == '\0') {
        return false;
    }
    uint64_t val = UINT64_C(0);
    while (s[i] != '\0') {
        uint8_t c = (uint8_t)s[i];
        uint64_t nib = UINT64_C(0);
        if (c >= '0' && c <= '9') {
            nib = (uint64_t)(c - (uint8_t)'0');
        } else if (c >= 'a' && c <= 'f') {
            nib = (uint64_t)(c - (uint8_t)'a') + UINT64_C(10);
        } else if (c >= 'A' && c <= 'F') {
            nib = (uint64_t)(c - (uint8_t)'A') + UINT64_C(10);
        } else {
            return false;
        }
        val = (val << 4U) | nib;
        i++;
    }
    *out = val;
    return true;
}

static bool pkg_parse_caps(const char *csv, uint16_t *out_eff) {
    if (!out_eff) {
        return false;
    }
    uint16_t eff = UINT16_C(0);
    if (!csv || csv[0] == '\0' || seed_streq(csv, "pure") || seed_streq(csv, "none")) {
        *out_eff = eff;
        return true;
    }
    size_t i = 0U;
    while (csv[i] != '\0') {
        while (csv[i] == ',' || pkg_is_space((uint8_t)csv[i])) {
            i++;
        }
        if (csv[i] == '\0') {
            break;
        }
        size_t start = i;
        while (csv[i] != '\0' && csv[i] != ',' && !pkg_is_space((uint8_t)csv[i])) {
            i++;
        }
        size_t tlen = i - start;
        const char *tok = csv + start;
        if (pkg_str_eq_range(tok, tlen, "pure") || pkg_str_eq_range(tok, tlen, "none")) {
            /* adds no capability */
        } else if (pkg_str_eq_range(tok, tlen, "Observe")) {
            eff = (uint16_t)(eff | SEED_EFF_OBSERVE);
        } else if (pkg_str_eq_range(tok, tlen, "Entropy")) {
            eff = (uint16_t)(eff | SEED_EFF_ENTROPY);
        } else if (pkg_str_eq_range(tok, tlen, "Gpu")) {
            eff = (uint16_t)(eff | SEED_EFF_GPU);
        } else if (pkg_str_eq_range(tok, tlen, "HostIO")) {
            eff = (uint16_t)(eff | SEED_EFF_HOST_IO);
        } else if (pkg_str_eq_range(tok, tlen, "Magic")) {
            eff = (uint16_t)(eff | SEED_EFF_MAGIC);
        } else if (pkg_str_eq_range(tok, tlen, "Erase")) {
            eff = (uint16_t)(eff | SEED_EFF_ERASE);
        } else if (pkg_str_eq_range(tok, tlen, "Scale")) {
            eff = (uint16_t)(eff | SEED_EFF_SCALE);
        } else {
            return false;
        }
    }
    *out_eff = eff;
    return true;
}

static void pkg_format_eff_csv(uint16_t eff, seed_buf_t *b) {
    uint16_t fw = (uint16_t)(eff & (SEED_PKG_FIREWALL_MASK | SEED_EFF_MAGIC | SEED_EFF_ERASE | SEED_EFF_SCALE));
    if (fw == UINT16_C(0)) {
        seed_buf_puts(b, "pure");
        return;
    }
    bool first = true;
    if ((fw & SEED_EFF_OBSERVE) != UINT16_C(0)) {
        seed_buf_puts(b, "Observe");
        first = false;
    }
    if ((fw & SEED_EFF_ENTROPY) != UINT16_C(0)) {
        if (!first) seed_buf_putc(b, ',');
        seed_buf_puts(b, "Entropy");
        first = false;
    }
    if ((fw & SEED_EFF_GPU) != UINT16_C(0)) {
        if (!first) seed_buf_putc(b, ',');
        seed_buf_puts(b, "Gpu");
        first = false;
    }
    if ((fw & SEED_EFF_HOST_IO) != UINT16_C(0)) {
        if (!first) seed_buf_putc(b, ',');
        seed_buf_puts(b, "HostIO");
        first = false;
    }
    if ((fw & SEED_EFF_MAGIC) != UINT16_C(0)) {
        if (!first) seed_buf_putc(b, ',');
        seed_buf_puts(b, "Magic");
        first = false;
    }
    if ((fw & SEED_EFF_ERASE) != UINT16_C(0)) {
        if (!first) seed_buf_putc(b, ',');
        seed_buf_puts(b, "Erase");
        first = false;
    }
    if ((fw & SEED_EFF_SCALE) != UINT16_C(0)) {
        if (!first) seed_buf_putc(b, ',');
        seed_buf_puts(b, "Scale");
    }
}

static void pkg_copy_range(char *dst, size_t cap, const char *src, size_t len) {
    if (!dst || cap == 0U) {
        return;
    }
    size_t n = (len + 1U < cap) ? len : (cap - 1U);
    for (size_t i = 0U; i < n; ++i) {
        dst[i] = src[i];
    }
    dst[n] = '\0';
}

static size_t pkg_next_tok(const char *line, size_t llen, size_t *pos, const char **out_tok) {
    size_t i = *pos;
    while (i < llen && pkg_is_space((uint8_t)line[i])) {
        i++;
    }
    size_t start = i;
    while (i < llen && !pkg_is_space((uint8_t)line[i])) {
        i++;
    }
    *pos = i;
    *out_tok = line + start;
    return i - start;
}

static bool pkg_parse_manifest(const char *text, size_t len, seed_pkg_manifest_t *mf) {
    seed_memset_s(mf, 0U, sizeof(*mf));
    seed_strcpy_s(mf->name, sizeof(mf->name), "pkg");
    seed_strcpy_s(mf->version, sizeof(mf->version), "0.6.0");
    seed_strcpy_s(mf->caps_str, sizeof(mf->caps_str), "pure");
    mf->pkg_allowed_eff = UINT16_C(0);

    size_t pos = 0U;
    while (pos < len) {
        size_t lstart = pos;
        while (pos < len && text[pos] != '\n') {
            pos++;
        }
        size_t lend = pos;
        if (pos < len && text[pos] == '\n') {
            pos++;
        }
        while (lstart < lend && pkg_is_space((uint8_t)text[lstart])) {
            lstart++;
        }
        while (lend > lstart && pkg_is_space((uint8_t)text[lend - 1U])) {
            lend--;
        }
        if (lstart == lend || text[lstart] == '#') {
            continue;
        }
        const char *line = text + lstart;
        size_t llen = lend - lstart;

        /* Check key=value form */
        size_t eq_pos = llen;
        bool has_sp_before_eq = false;
        for (size_t i = 0U; i < llen; ++i) {
            if (pkg_is_space((uint8_t)line[i])) {
                has_sp_before_eq = true;
                break;
            }
            if (line[i] == '=') {
                eq_pos = i;
                break;
            }
        }
        if (!has_sp_before_eq && eq_pos < llen) {
            const char *key = line;
            size_t klen = eq_pos;
            const char *val = line + eq_pos + 1U;
            size_t vlen = llen - eq_pos - 1U;
            if (pkg_str_eq_range(key, klen, "name")) {
                pkg_copy_range(mf->name, sizeof(mf->name), val, vlen);
            } else if (pkg_str_eq_range(key, klen, "version")) {
                pkg_copy_range(mf->version, sizeof(mf->version), val, vlen);
            } else if (pkg_str_eq_range(key, klen, "caps")) {
                pkg_copy_range(mf->caps_str, sizeof(mf->caps_str), val, vlen);
                if (!pkg_parse_caps(mf->caps_str, &mf->pkg_allowed_eff)) {
                    return false;
                }
            }
            continue;
        }

        /* Space-separated directive form: `caps <csv>` or `dep <name> <path> <abi_hex> <caps>` */
        size_t tpos = 0U;
        const char *kw = NULL;
        size_t kwlen = pkg_next_tok(line, llen, &tpos, &kw);
        if (pkg_str_eq_range(kw, kwlen, "caps")) {
            const char *cv = NULL;
            size_t cvlen = pkg_next_tok(line, llen, &tpos, &cv);
            if (cvlen == 0U) {
                return false;
            }
            pkg_copy_range(mf->caps_str, sizeof(mf->caps_str), cv, cvlen);
            if (!pkg_parse_caps(mf->caps_str, &mf->pkg_allowed_eff)) {
                return false;
            }
        } else if (pkg_str_eq_range(kw, kwlen, "dep")) {
            if (mf->dep_count >= SEED_PKG_MAX_DEPS) {
                return false;
            }
            const char *t_name = NULL;
            const char *t_path = NULL;
            const char *t_abi = NULL;
            const char *t_caps = NULL;
            size_t l_name = pkg_next_tok(line, llen, &tpos, &t_name);
            size_t l_path = pkg_next_tok(line, llen, &tpos, &t_path);
            size_t l_abi = pkg_next_tok(line, llen, &tpos, &t_abi);
            size_t l_caps = pkg_next_tok(line, llen, &tpos, &t_caps);
            if (l_name == 0U || l_path == 0U || l_abi == 0U) {
                return false;
            }
            seed_pkg_dep_t *d = &mf->deps[mf->dep_count];
            seed_memset_s(d, 0U, sizeof(*d));
            pkg_copy_range(d->name, sizeof(d->name), t_name, l_name);
            pkg_copy_range(d->path, sizeof(d->path), t_path, l_path);
            char abi_buf[32];
            pkg_copy_range(abi_buf, sizeof(abi_buf), t_abi, l_abi);
            if (!pkg_parse_hex64(abi_buf, &d->pinned_abi)) {
                return false;
            }
            if (l_caps > 0U) {
                pkg_copy_range(d->caps_str, sizeof(d->caps_str), t_caps, l_caps);
            } else {
                seed_strcpy_s(d->caps_str, sizeof(d->caps_str), "pure");
            }
            if (!pkg_parse_caps(d->caps_str, &d->allowed_eff)) {
                return false;
            }
            mf->dep_count++;
        } else {
            return false;
        }
    }
    return true;
}

static bool pkg_serialize_manifest(const seed_pkg_manifest_t *mf, seed_buf_t *out) {
    seed_buf_puts(out, "name=");
    seed_buf_puts(out, mf->name);
    seed_buf_putc(out, '\n');
    seed_buf_puts(out, "version=");
    seed_buf_puts(out, mf->version);
    seed_buf_putc(out, '\n');
    seed_buf_puts(out, "caps=");
    seed_buf_puts(out, mf->caps_str);
    seed_buf_putc(out, '\n');
    for (uint32_t i = 0U; i < mf->dep_count; ++i) {
        const seed_pkg_dep_t *d = &mf->deps[i];
        seed_buf_puts(out, "dep ");
        seed_buf_puts(out, d->name);
        seed_buf_putc(out, ' ');
        seed_buf_puts(out, d->path);
        seed_buf_putc(out, ' ');
        seed_buf_put_hex64(out, d->pinned_abi);
        seed_buf_putc(out, ' ');
        seed_buf_puts(out, d->caps_str);
        seed_buf_putc(out, '\n');
    }
    return !out->overflow;
}

static uint16_t pkg_unit_effect_mask(const seed_unit_t *u) {
    uint16_t eff = UINT16_C(0);
    for (uint32_t i = 0U; i < u->fn_count; ++i) {
        eff = (uint16_t)(eff | u->fns[i].effect_mask);
    }
    return eff;
}

static bool pkg_load_unit(const char *path, seed_unit_t *u) {
    if (!seed_parse_file_with_imports(u, path)) {
        return false;
    }
    (void)seed_air_check_and_erase(u);
    return true;
}

static int pkg_eval_manifest(const char *dir, bool tree_mode, bool audit_mode, seed_buf_t *out) {
    const char *use_dir = (dir && dir[0] != '\0') ? dir : ".";
    pkg_join_path(g_pkg_path_a, sizeof(g_pkg_path_a), use_dir, "seed.manifest");
    size_t n = pkg_read_file(g_pkg_path_a, g_pkg_raw, sizeof(g_pkg_raw));
    if (n == 0U) {
        seed_buf_puts(out, "E0100 pkg:0 cannot read ");
        seed_buf_puts(out, g_pkg_path_a);
        seed_buf_puts(out, " | fix: run seed pkg init\n");
        return 1;
    }
    if (!pkg_parse_manifest(g_pkg_raw, n, &g_pkg_mf)) {
        seed_buf_puts(out, "E0100 pkg:0 invalid seed.manifest | fix: check manifest syntax\n");
        return 2;
    }

    if (tree_mode || audit_mode) {
        seed_buf_puts(out, g_pkg_mf.name);
        seed_buf_putc(out, '@');
        seed_buf_puts(out, g_pkg_mf.version);
        seed_buf_puts(out, " caps=");
        seed_buf_puts(out, g_pkg_mf.caps_str);
        seed_buf_puts(out, " deps=");
        seed_buf_put_u64(out, (uint64_t)g_pkg_mf.dep_count);
        seed_buf_putc(out, '\n');
    }

    uint32_t violations = 0U;
    for (uint32_t i = 0U; i < g_pkg_mf.dep_count; ++i) {
        const seed_pkg_dep_t *dep = &g_pkg_mf.deps[i];
        pkg_resolve_dep_path(g_pkg_path_b, sizeof(g_pkg_path_b), use_dir, dep->path);
        if (!pkg_load_unit(g_pkg_path_b, &g_pkg_unit)) {
            if (tree_mode || audit_mode) {
                seed_buf_puts(out, "  |-- ");
                seed_buf_puts(out, dep->name);
                seed_buf_puts(out, " path=");
                seed_buf_puts(out, dep->path);
                seed_buf_puts(out, " status=IO_ERR\n");
            }
            seed_buf_puts(out, "E0100 ");
            seed_buf_puts(out, dep->name);
            seed_buf_puts(out, ":0 cannot read ");
            seed_buf_puts(out, g_pkg_path_b);
            seed_buf_puts(out, " | fix: check dep path\n");
            violations++;
            continue;
        }

        uint16_t actual_eff = pkg_unit_effect_mask(&g_pkg_unit);
        uint16_t fw_actual = (uint16_t)(actual_eff & SEED_PKG_FIREWALL_MASK);
        uint16_t fw_allowed = (uint16_t)(dep->allowed_eff & SEED_PKG_FIREWALL_MASK);
        uint16_t fw_bad = (uint16_t)(fw_actual & (uint16_t)(~fw_allowed));
        bool abi_match = (g_pkg_unit.pod_abi_hash == dep->pinned_abi);
        bool diag_err = (g_pkg_unit.diag_count > 0U);

        if (tree_mode || audit_mode) {
            seed_buf_puts(out, "  |-- ");
            seed_buf_puts(out, dep->name);
            seed_buf_puts(out, " abi_hash=");
            seed_buf_put_hex64(out, g_pkg_unit.pod_abi_hash);
            seed_buf_puts(out, " effect_mask=");
            pkg_format_eff_csv(actual_eff, out);
            seed_buf_puts(out, " allowed=");
            seed_buf_puts(out, dep->caps_str);
            seed_buf_puts(out, " unfold_rank=");
            seed_buf_put_u64(out, (uint64_t)g_pkg_unit.unfold_rank);
            if (fw_bad != UINT16_C(0)) {
                seed_buf_puts(out, " status=FIREWALL_VIOLATION\n");
            } else if (diag_err) {
                seed_buf_puts(out, " status=CHECK_FAIL\n");
            } else if (!abi_match) {
                seed_buf_puts(out, " status=L2_ABI_BREAK\n");
            } else {
                seed_buf_puts(out, " status=OK\n");
            }
        }

        if (fw_bad != UINT16_C(0)) {
            seed_buf_puts(out, "E0403 ");
            seed_buf_puts(out, dep->name);
            seed_buf_puts(out, ":0 capability firewall violation | fix: declare cap or remove effect\n");
            violations++;
            continue;
        }
        if (diag_err) {
            seed_diag_format_agent(&g_pkg_unit, out);
            violations++;
            continue;
        }
        if (!abi_match) {
            seed_buf_puts(out, "E0402 ");
            seed_buf_puts(out, dep->name);
            seed_buf_puts(out, ":0 L2 ABI break pinned=");
            seed_buf_put_hex64(out, dep->pinned_abi);
            seed_buf_puts(out, " actual=");
            seed_buf_put_hex64(out, g_pkg_unit.pod_abi_hash);
            seed_buf_puts(out, " | fix: re-pin dep\n");
            violations++;
            continue;
        }

        if (!tree_mode && !audit_mode) {
            seed_buf_puts(out, "PKG_DEP_OK dep=");
            seed_buf_puts(out, dep->name);
            seed_buf_puts(out, " status=L0/L1_UNCHANGED abi=");
            seed_buf_put_hex64(out, g_pkg_unit.pod_abi_hash);
            seed_buf_puts(out, " effect_mask=");
            pkg_format_eff_csv(actual_eff, out);
            seed_buf_puts(out, " unfold_rank=");
            seed_buf_put_u64(out, (uint64_t)g_pkg_unit.unfold_rank);
            seed_buf_putc(out, '\n');
        }
    }

    if (violations > 0U) {
        if (audit_mode) {
            seed_buf_puts(out, "PKG_AUDIT_FAIL name=");
            seed_buf_puts(out, g_pkg_mf.name);
            seed_buf_puts(out, " deps=");
            seed_buf_put_u64(out, (uint64_t)g_pkg_mf.dep_count);
            seed_buf_puts(out, " violations=");
            seed_buf_put_u64(out, (uint64_t)violations);
            seed_buf_putc(out, '\n');
        }
        return 2;
    }

    if (audit_mode) {
        seed_buf_puts(out, "PKG_AUDIT_OK name=");
        seed_buf_puts(out, g_pkg_mf.name);
        seed_buf_puts(out, " deps=");
        seed_buf_put_u64(out, (uint64_t)g_pkg_mf.dep_count);
        seed_buf_puts(out, " firewall=PASS\n");
    } else if (!tree_mode) {
        seed_buf_puts(out, "PKG_CHECK_OK name=");
        seed_buf_puts(out, g_pkg_mf.name);
        seed_buf_puts(out, " deps=");
        seed_buf_put_u64(out, (uint64_t)g_pkg_mf.dep_count);
        seed_buf_puts(out, " firewall=PASS\n");
    }
    return 0;
}

/* Callable from seed_mcp.c without touching stdout */
int seed_pkg_check_to_buf(const char *dir, seed_buf_t *out) {
    if (!out) {
        return 1;
    }
    return pkg_eval_manifest(dir, false, false, out);
}

static const char *pkg_find_opt(uint64_t uargc, char **argv, const char *flag) {
    for (uint64_t i = UINT64_C(1); i + UINT64_C(1) < uargc; ++i) {
        if (seed_streq(argv[i], flag)) {
            return argv[i + UINT64_C(1)];
        }
    }
    return NULL;
}

int seed_pkg_cli_main(uint32_t argc, char **argv) {
    uint64_t uargc = (uint64_t)argc;
    if (uargc < UINT64_C(2) || uargc > UINT64_C(64)) {
        puts("Usage: seed pkg <init|add|check|tree|audit> [...] [--dir <d>]");
        return 1;
    }
    const char *sub = argv[1];
    const char *dir = pkg_find_opt(uargc, argv, "--dir");
    if (!dir) {
        dir = ".";
    }

    if (seed_streq(sub, "init")) {
        if (uargc < UINT64_C(3)) {
            puts("Usage: seed pkg init <name> [--dir <d>]");
            return 1;
        }
        const char *name = argv[2];
        const char *caps = pkg_find_opt(uargc, argv, "--caps");
        if (!caps) {
            caps = "pure";
        }
        uint16_t allowed = UINT16_C(0);
        if (!pkg_parse_caps(caps, &allowed)) {
            fprintf(stderr, "E0100 pkg:0 invalid caps `%s` | fix: use pure or Observe,Entropy,Gpu,HostIO\n",
                    caps);
            return 2;
        }
        seed_memset_s(&g_pkg_mf, 0U, sizeof(g_pkg_mf));
        seed_strcpy_s(g_pkg_mf.name, sizeof(g_pkg_mf.name), name);
        seed_strcpy_s(g_pkg_mf.version, sizeof(g_pkg_mf.version), "0.6.0");
        seed_strcpy_s(g_pkg_mf.caps_str, sizeof(g_pkg_mf.caps_str), caps);
        g_pkg_mf.pkg_allowed_eff = allowed;

        seed_buf_t out;
        seed_buf_init(&out, g_pkg_out, sizeof(g_pkg_out));
        if (!pkg_serialize_manifest(&g_pkg_mf, &out)) {
            return 1;
        }
        pkg_join_path(g_pkg_path_a, sizeof(g_pkg_path_a), dir, "seed.manifest");
        if (!pkg_write_file(g_pkg_path_a, g_pkg_out, out.len)) {
            fprintf(stderr, "E0100 pkg:0 cannot write %s\n", g_pkg_path_a);
            return 1;
        }
        printf("PKG_INIT_OK name=%s manifest=%s caps=%s\n", name, g_pkg_path_a, caps);
        return 0;
    }

    if (seed_streq(sub, "add")) {
        if (uargc < UINT64_C(4)) {
            puts("Usage: seed pkg add <name> <seed_file> [--caps pure|Observe,Entropy,Gpu,HostIO] [--dir <d>]");
            return 1;
        }
        const char *dep_name = argv[2];
        const char *dep_file = argv[3];
        const char *caps = pkg_find_opt(uargc, argv, "--caps");
        if (!caps) {
            caps = "pure";
        }
        uint16_t allowed = UINT16_C(0);
        if (!pkg_parse_caps(caps, &allowed)) {
            fprintf(stderr, "E0100 pkg:0 invalid caps `%s` | fix: use pure or Observe,Entropy,Gpu,HostIO\n",
                    caps);
            return 2;
        }

        pkg_join_path(g_pkg_path_a, sizeof(g_pkg_path_a), dir, "seed.manifest");
        size_t n = pkg_read_file(g_pkg_path_a, g_pkg_raw, sizeof(g_pkg_raw));
        if (n == 0U) {
            fprintf(stderr, "E0100 pkg:0 cannot read %s | fix: run seed pkg init\n", g_pkg_path_a);
            return 1;
        }
        if (!pkg_parse_manifest(g_pkg_raw, n, &g_pkg_mf)) {
            fprintf(stderr, "E0100 pkg:0 invalid seed.manifest\n");
            return 2;
        }

        pkg_resolve_dep_path(g_pkg_path_b, sizeof(g_pkg_path_b), dir, dep_file);
        if (!pkg_load_unit(g_pkg_path_b, &g_pkg_unit)) {
            fprintf(stderr, "E0100 %s:0 cannot read %s\n", dep_name, g_pkg_path_b);
            return 1;
        }
        if (g_pkg_unit.diag_count > 0U) {
            seed_buf_t derr;
            seed_buf_init(&derr, g_pkg_out, sizeof(g_pkg_out));
            seed_diag_format_agent(&g_pkg_unit, &derr);
            fputs(g_pkg_out, stderr);
            return 2;
        }

        uint32_t target = g_pkg_mf.dep_count;
        for (uint32_t i = 0U; i < g_pkg_mf.dep_count; ++i) {
            if (seed_streq(g_pkg_mf.deps[i].name, dep_name)) {
                target = i;
                break;
            }
        }
        if (target >= SEED_PKG_MAX_DEPS) {
            fprintf(stderr, "E0100 pkg:0 max deps (%u) exceeded\n", SEED_PKG_MAX_DEPS);
            return 1;
        }
        seed_pkg_dep_t *d = &g_pkg_mf.deps[target];
        seed_memset_s(d, 0U, sizeof(*d));
        seed_strcpy_s(d->name, sizeof(d->name), dep_name);
        seed_strcpy_s(d->path, sizeof(d->path), dep_file);
        d->pinned_abi = g_pkg_unit.pod_abi_hash;
        d->allowed_eff = allowed;
        seed_strcpy_s(d->caps_str, sizeof(d->caps_str), caps);
        if (target == g_pkg_mf.dep_count) {
            g_pkg_mf.dep_count++;
        }

        seed_buf_t out;
        seed_buf_init(&out, g_pkg_out, sizeof(g_pkg_out));
        if (!pkg_serialize_manifest(&g_pkg_mf, &out)) {
            return 1;
        }
        if (!pkg_write_file(g_pkg_path_a, g_pkg_out, out.len)) {
            fprintf(stderr, "E0100 pkg:0 cannot write %s\n", g_pkg_path_a);
            return 1;
        }
        uint16_t actual_eff = pkg_unit_effect_mask(&g_pkg_unit);
        seed_buf_t eff_b;
        char eff_txt[64];
        seed_buf_init(&eff_b, eff_txt, sizeof(eff_txt));
        pkg_format_eff_csv(actual_eff, &eff_b);
        printf("PKG_ADD_OK dep=%s path=%s abi=0x%016llX caps=%s actual_eff=%s\n",
               dep_name, dep_file, (unsigned long long)d->pinned_abi, caps, eff_txt);
        return 0;
    }

    if (seed_streq(sub, "check") || seed_streq(sub, "tree") || seed_streq(sub, "audit")) {
        bool tree_mode = seed_streq(sub, "tree");
        bool audit_mode = seed_streq(sub, "audit");
        seed_buf_t out;
        seed_buf_init(&out, g_pkg_out, sizeof(g_pkg_out));
        int rc = pkg_eval_manifest(dir, tree_mode, audit_mode, &out);
        fputs(g_pkg_out, (rc == 0) ? stdout : stderr);
        return rc;
    }

    puts("Usage: seed pkg <init|add|check|tree|audit> [...] [--dir <d>]");
    return 1;
}
