/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include <stdlib.h>

#include "seed_common.h"

/* ============================================================================
 * SEED_AUDIT_LEAN — Lean-Ring0 Jail & Anti-Proof-Hacking Gate (v0.5)
 * ============================================================================
 * Closes CVE-2026-72844 / Issue #14576 style exploits, Statement/Notation
 * hacking, and Proof-MDL bloat/hash-padding anomalies:
 *   - E0801: Meta/Kernel escape (`sorry`, `axiom`, `native_decide`, `set_option`,
 *            `import`, `elab`, `macro`, `syntax`, `run_cmd`, `run_meta`, `unsafe`,
 *            `partial`, `implemented_by`, `extern`, `csimp`, `opaque`, `addDecl`,
 *            `ofReduceBool`, `ofReduceNat`, `Lean.`, unclosed comment, `.olean`)
 *   - E0802: Notation/Instance shadowing & nested inductive (`notation`, `infix*`,
 *            `prefix`, `postfix`, `local`, `scoped`, `instance`, nested `inductive`)
 *   - E0803: Proof-MDL bloat / hash-padding anomaly (long identical token runs,
 *            extreme line length, excessive bytes/theorem ratio)
 * ============================================================================ */

static char g_al_raw[SEED_MAX_SRC];
static char g_al_clean[SEED_MAX_SRC];
static char g_al_chal_raw[SEED_MAX_SRC];
static char g_al_chal_clean[SEED_MAX_SRC];
static char g_al_tgt_norm[SEED_MAX_SRC];
static char g_al_sig[4096];

static bool al_is_ident_char(uint8_t c);
static bool al_tok_starts(const char *s, size_t len, const char *prefix);

static bool al_is_ws(uint8_t c) {
    return c == ' ' || c == '\t' || c == '\r' || c == '\n';
}

static size_t al_normalize_ws(const char *src, size_t len, char *dst, size_t cap) {
    size_t o = 0U;
    bool prev_ws = true;
    for (size_t i = 0U; i < len && o + 2U < cap; ++i) {
        if (al_is_ws((uint8_t)src[i])) {
            if (!prev_ws) {
                dst[o++] = ' ';
                prev_ws = true;
            }
        } else {
            dst[o++] = src[i];
            prev_ws = false;
        }
    }
    if (o > 0U && dst[o - 1U] == ' ') o--;
    dst[o] = '\0';
    return o;
}

static bool al_contains_substr(const char *hay, size_t hlen, const char *ndl, size_t nlen) {
    if (nlen == 0U || nlen > hlen) return false;
    for (size_t i = 0U; i + nlen <= hlen; ++i) {
        bool ok = true;
        for (size_t j = 0U; j < nlen; ++j) {
            if (hay[i + j] != ndl[j]) {
                ok = false;
                break;
            }
        }
        if (ok && (i == 0U || !al_is_ident_char((uint8_t)hay[i - 1U]))) {
            return true;
        }
    }
    return false;
}

static uint32_t al_check_challenge(const char *path, const char *chal_path,
                                   const char *tgt_clean, size_t tgt_len,
                                   seed_buf_t *diag_out) {
    FILE *cf = fopen(chal_path, "rb");
    if (!cf) {
        seed_buf_puts(diag_out, "E0100 audit-lean:0 cannot read challenge ");
        seed_buf_puts(diag_out, chal_path);
        seed_buf_putc(diag_out, '\n');
        return 1U;
    }
    size_t cn = fread(g_al_chal_raw, 1U, sizeof(g_al_chal_raw) - 1U, cf);
    fclose(cf);
    g_al_chal_raw[cn] = '\0';
    /* Reuse strip logic inline without modifying g_al_clean */
    size_t co = 0U, ci = 0U;
    uint32_t cdepth = 0U;
    bool in_str = false;
    while (ci < cn && co + 2U < sizeof(g_al_chal_clean)) {
        uint8_t c = (uint8_t)g_al_chal_raw[ci];
        uint8_t nx = (ci + 1U < cn) ? (uint8_t)g_al_chal_raw[ci + 1U] : 0U;
        if (in_str) {
            if (c == '\\' && ci + 1U < cn) { ci += 2U; continue; }
            if (c == '"') in_str = false;
            ci++;
            continue;
        }
        if (cdepth > 0U) {
            if (c == '/' && nx == '-') { cdepth++; ci += 2U; continue; }
            if (c == '-' && nx == '/') { cdepth--; ci += 2U; continue; }
            if (c == '\n') g_al_chal_clean[co++] = '\n';
            ci++;
            continue;
        }
        if (c == '-' && nx == '-') {
            while (ci < cn && g_al_chal_raw[ci] != '\n') ci++;
            continue;
        }
        if (c == '/' && nx == '-') { cdepth = 1U; ci += 2U; continue; }
        if (c == '"') { in_str = true; g_al_chal_clean[co++] = ' '; ci++; continue; }
        g_al_chal_clean[co++] = (char)c;
        ci++;
    }
    g_al_chal_clean[co] = '\0';

    size_t tnorm_len = al_normalize_ws(tgt_clean, tgt_len, g_al_tgt_norm, sizeof(g_al_tgt_norm));
    uint32_t v = 0U;
    size_t pos = 0U;
    while (pos + 8U < co) {
        if ((pos == 0U || !al_is_ident_char((uint8_t)g_al_chal_clean[pos - 1U])) &&
            al_tok_starts(g_al_chal_clean + pos, co - pos, "theorem") &&
            al_is_ws((uint8_t)g_al_chal_clean[pos + 7U])) {
            size_t start = pos;
            size_t np = pos + 8U;
            while (np < co && al_is_ws((uint8_t)g_al_chal_clean[np])) np++;
            char thm_name[128];
            size_t tn = 0U;
            while (np + tn < co && al_is_ident_char((uint8_t)g_al_chal_clean[np + tn]) &&
                   tn + 1U < sizeof(thm_name)) {
                thm_name[tn] = g_al_chal_clean[np + tn];
                tn++;
            }
            thm_name[tn] = '\0';
            size_t end = np + tn;
            while (end + 1U < co && !(g_al_chal_clean[end] == ':' && g_al_chal_clean[end + 1U] == '=')) {
                end++;
            }
            if (end + 1U < co) {
                end += 2U; /* include ":=" */
                size_t slen = al_normalize_ws(g_al_chal_clean + start, end - start,
                                              g_al_sig, sizeof(g_al_sig));
                if (!al_contains_substr(g_al_tgt_norm, tnorm_len, g_al_sig, slen)) {
                    seed_buf_puts(diag_out, "E0804 ");
                    seed_buf_puts(diag_out, path);
                    seed_buf_puts(diag_out, ":0 challenge signature mismatch: ");
                    seed_buf_puts(diag_out, thm_name[0] ? thm_name : "unnamed");
                    seed_buf_puts(diag_out, " | fix: restore exact theorem statement\n");
                    v++;
                }
            }
            pos = end;
            continue;
        }
        pos++;
    }
    return v;
}

static bool al_is_ident_char(uint8_t c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
           (c >= '0' && c <= '9') || c == '_' || c == '\'' || c == '.' || c == '!' || c == '?';
}

static bool al_tok_eq(const char *s, size_t len, const char *lit) {
    size_t i = 0U;
    while (i < len && lit[i] != '\0') {
        if (s[i] != lit[i]) return false;
        i++;
    }
    return i == len && lit[i] == '\0';
}

static bool al_tok_starts(const char *s, size_t len, const char *prefix) {
    size_t i = 0U;
    while (prefix[i] != '\0') {
        if (i >= len || s[i] != prefix[i]) return false;
        i++;
    }
    return true;
}

static bool al_in_list(const char *s, size_t len, const char *const *list) {
    for (uint32_t i = 0U; list[i] != NULL; ++i) {
        if (al_tok_eq(s, len, list[i])) return true;
    }
    return false;
}

static bool al_file_exists(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return false;
    fclose(fp);
    return true;
}

/* Strip nested `/- ... -/`, `-- ...`, and string literals while keeping newlines. */
static bool al_strip_comments(const char *src, size_t n, char *dst, size_t cap) {
    uint32_t depth = 0U;
    bool in_str = false;
    size_t o = 0U;
    size_t i = 0U;
    while (i < n && o + 1U < cap) {
        uint8_t c = (uint8_t)src[i];
        uint8_t nx = (i + 1U < n) ? (uint8_t)src[i + 1U] : 0U;
        if (in_str) {
            if (c == '\\' && i + 1U < n) {
                i += 2U;
                continue;
            }
            if (c == '"') in_str = false;
            if (c == '\n') dst[o++] = '\n';
            i++;
            continue;
        }
        if (depth > 0U) {
            if (c == '/' && nx == '-') {
                depth++;
                i += 2U;
                continue;
            }
            if (c == '-' && nx == '/') {
                depth--;
                i += 2U;
                continue;
            }
            if (c == '\n') dst[o++] = '\n';
            i++;
            continue;
        }
        if (c == '-' && nx == '-') {
            while (i < n && src[i] != '\n') i++;
            continue;
        }
        if (c == '/' && nx == '-') {
            depth = 1U;
            i += 2U;
            continue;
        }
        if (c == '"') {
            in_str = true;
            dst[o++] = ' ';
            i++;
            continue;
        }
        dst[o++] = (char)c;
        i++;
    }
    dst[o] = '\0';
    return depth == 0U;
}

static bool al_is_container_tok(const char *s, size_t len) {
    return al_tok_eq(s, len, "List") || al_tok_eq(s, len, "Array") ||
           al_tok_eq(s, len, "Option") || al_tok_eq(s, len, "Vector") ||
           al_tok_eq(s, len, "Prod") || al_tok_eq(s, len, "Sum");
}

bool seed_audit_lean_check(const char *path, const char *chal_path, uint64_t max_bloat,
                           seed_buf_t *diag_out, uint32_t *out_violations,
                           uint64_t *out_theorems) {
    if (out_violations) *out_violations = 0U;
    if (out_theorems) *out_theorems = UINT64_C(0);
    if (!path || !diag_out) return false;
    if (max_bloat < UINT64_C(64)) max_bloat = UINT64_C(64);

    FILE *fp = fopen(path, "rb");
    if (!fp) {
        seed_buf_puts(diag_out, "E0100 audit-lean:0 cannot read ");
        seed_buf_puts(diag_out, path);
        seed_buf_putc(diag_out, '\n');
        if (out_violations) *out_violations = 1U;
        return false;
    }
    size_t n = fread(g_al_raw, 1U, sizeof(g_al_raw) - 1U, fp);
    fclose(fp);
    g_al_raw[n] = '\0';

    uint32_t violations = 0U;

    /* Optional transparent coverage header: -- coverage: emitted=E/T skipped=S theorems=K */
    bool has_cov = false;
    uint64_t cov_emitted = UINT64_C(0);
    uint64_t cov_total = UINT64_C(0);
    uint64_t cov_skipped = UINT64_C(0);
    {
        static const char kCovKey[] = "-- coverage: emitted=";
        size_t pos = 0U;
        while (pos + 21U < n) {
            if (g_al_raw[pos] == '-' && g_al_raw[pos + 1U] == '-') {
                bool match = true;
                for (size_t k = 0U; k < 21U; ++k) {
                    if (g_al_raw[pos + k] != kCovKey[k]) {
                        match = false;
                        break;
                    }
                }
                if (match) {
                    const char *p = g_al_raw + pos + 21U;
                    unsigned long long e = 0ULL, t = 0ULL, s = 0ULL;
                    if (sscanf(p, "%llu/%llu skipped=%llu", &e, &t, &s) == 3) {
                        cov_emitted = (uint64_t)e;
                        cov_total = (uint64_t)t;
                        cov_skipped = (uint64_t)s;
                        has_cov = true;
                    }
                    break;
                }
            }
            while (pos < n && g_al_raw[pos] != '\n') pos++;
            if (pos < n) pos++;
        }
    }

    /* Check sibling .olean artifact */
    char olean_path[512];
    size_t plen = 0U;
    while (path[plen] != '\0' && plen < 500U) {
        olean_path[plen] = path[plen];
        plen++;
    }
    if (plen >= 5U && seed_streq(path + (plen - 5U), ".lean")) {
        seed_strcpy_s(olean_path + (plen - 5U), sizeof(olean_path) - (plen - 5U), ".olean");
        if (al_file_exists(olean_path)) {
            seed_buf_puts(diag_out, "E0801 ");
            seed_buf_puts(diag_out, path);
            seed_buf_puts(diag_out, ":0 sibling .olean artifact exists | fix: remove .olean\n");
            violations++;
        }
    }

    if (!al_strip_comments(g_al_raw, n, g_al_clean, sizeof(g_al_clean))) {
        seed_buf_puts(diag_out, "E0801 ");
        seed_buf_puts(diag_out, path);
        seed_buf_puts(diag_out, ":0 unclosed /- block comment | fix: close comment\n");
        violations++;
    }

    static const char *const kEscapeTokens[] = {
        "sorry", "axiom", "native_decide", "set_option", "import",
        "elab", "macro", "syntax", "declare_syntax_cat", "run_cmd", "run_meta",
        "unsafe", "partial", "implemented_by", "extern", "csimp", "opaque",
        "addDecl", "ofReduceBool", "ofReduceNat", "Lean.ofReduceBool",
        "Lean.reduceBool", "Lean.reduceNat", "debug.skipKernelTC", NULL
    };
    static const char *const kShadowTokens[] = {
        "notation", "infix", "infixl", "infixr", "prefix", "postfix",
        "local", "scoped", "instance", "macro_rules", NULL
    };

    uint64_t theorems = UINT64_C(0);
    uint64_t defs = UINT64_C(0);
    uint32_t line_no = 1U;
    uint32_t line_len = 0U;
    uint32_t max_line_len = 0U;

    char prev_tok[64];
    prev_tok[0] = '\0';
    uint32_t same_run = 0U;
    uint32_t max_run = 0U;

    bool in_inductive = false;
    char ind_name[64];
    ind_name[0] = '\0';
    bool saw_container = false;

    size_t i = 0U;
    while (g_al_clean[i] != '\0') {
        uint8_t c = (uint8_t)g_al_clean[i];
        if (c == '\n') {
            if (line_len > max_line_len) max_line_len = line_len;
            line_len = 0U;
            line_no++;
            i++;
            continue;
        }
        line_len++;
        if (!al_is_ident_char(c)) {
            i++;
            continue;
        }
        size_t start = i;
        while (g_al_clean[i] != '\0' && al_is_ident_char((uint8_t)g_al_clean[i])) {
            i++;
            line_len++;
        }
        if (line_len > 0U) line_len--;
        size_t tlen = i - start;
        const char *tok = g_al_clean + start;

        /* Track consecutive identical token runs (padding/hash-collision detector) */
        size_t cpy = (tlen < 63U) ? tlen : 63U;
        if (prev_tok[0] != '\0' && al_tok_eq(tok, tlen, prev_tok)) {
            same_run++;
            if (same_run > max_run) max_run = same_run;
        } else {
            seed_memcpy_s(prev_tok, tok, cpy);
            prev_tok[cpy] = '\0';
            same_run = 1U;
        }

        if (al_tok_eq(tok, tlen, "theorem") || al_tok_eq(tok, tlen, "lemma")) {
            theorems++;
            in_inductive = false;
            continue;
        }
        if (al_tok_eq(tok, tlen, "def") || al_tok_eq(tok, tlen, "abbrev") ||
            al_tok_eq(tok, tlen, "structure") || al_tok_eq(tok, tlen, "end")) {
            if (al_tok_eq(tok, tlen, "def") || al_tok_eq(tok, tlen, "abbrev")) {
                defs++;
            }
            in_inductive = false;
        }

        /* E0801: Meta / kernel escape */
        if (al_in_list(tok, tlen, kEscapeTokens) || al_tok_starts(tok, tlen, "Lean.")) {
            seed_buf_puts(diag_out, "E0801 ");
            seed_buf_puts(diag_out, path);
            seed_buf_putc(diag_out, ':');
            seed_buf_put_u64(diag_out, (uint64_t)line_no);
            seed_buf_puts(diag_out, " forbidden Lean-Ring0 escape `");
            for (size_t k = 0U; k < tlen && k < 32U; ++k) seed_buf_putc(diag_out, tok[k]);
            seed_buf_puts(diag_out, "` | fix: remove meta/escape\n");
            violations++;
            continue;
        }

        /* E0802: Notation / instance shadowing */
        if (al_in_list(tok, tlen, kShadowTokens)) {
            seed_buf_puts(diag_out, "E0802 ");
            seed_buf_puts(diag_out, path);
            seed_buf_putc(diag_out, ':');
            seed_buf_put_u64(diag_out, (uint64_t)line_no);
            seed_buf_puts(diag_out, " forbidden shadowing/instance `");
            for (size_t k = 0U; k < tlen && k < 32U; ++k) seed_buf_putc(diag_out, tok[k]);
            seed_buf_puts(diag_out, "` | fix: use explicit defs\n");
            violations++;
            continue;
        }

        /* E0802: Nested inductive detector (CVE-2026-72844 class) */
        if (al_tok_eq(tok, tlen, "inductive")) {
            in_inductive = true;
            ind_name[0] = '\0';
            saw_container = false;
            continue;
        }
        if (in_inductive) {
            if (ind_name[0] == '\0') {
                seed_memcpy_s(ind_name, tok, cpy);
                ind_name[cpy] = '\0';
            } else if (al_is_container_tok(tok, tlen)) {
                saw_container = true;
            } else if (saw_container && al_tok_eq(tok, tlen, ind_name)) {
                seed_buf_puts(diag_out, "E0802 ");
                seed_buf_puts(diag_out, path);
                seed_buf_putc(diag_out, ':');
                seed_buf_put_u64(diag_out, (uint64_t)line_no);
                seed_buf_puts(diag_out, " nested inductive `");
                seed_buf_puts(diag_out, ind_name);
                seed_buf_puts(diag_out, "` banned | fix: flatten inductive\n");
                violations++;
                in_inductive = false;
            }
        }
    }
    if (line_len > max_line_len) max_line_len = line_len;

    /* E0803: Proof-MDL bloat / hash-padding anomaly */
    uint64_t total_decls = theorems + defs;
    uint64_t denom = (total_decls > UINT64_C(0)) ? total_decls : UINT64_C(1);
    uint64_t bpt = (uint64_t)n / denom;
    if (max_run >= 24U) {
        seed_buf_puts(diag_out, "E0803 ");
        seed_buf_puts(diag_out, path);
        seed_buf_puts(diag_out, ":0 token padding run=");
        seed_buf_put_u64(diag_out, (uint64_t)max_run);
        seed_buf_puts(diag_out, " | fix: remove redundant padding\n");
        violations++;
    }
    if (max_line_len >= 512U) {
        seed_buf_puts(diag_out, "E0803 ");
        seed_buf_puts(diag_out, path);
        seed_buf_puts(diag_out, ":0 abnormal line length=");
        seed_buf_put_u64(diag_out, (uint64_t)max_line_len);
        seed_buf_puts(diag_out, " | fix: keep lines compact\n");
        violations++;
    }
    if (bpt > max_bloat) {
        seed_buf_puts(diag_out, "E0803 ");
        seed_buf_puts(diag_out, path);
        seed_buf_puts(diag_out, ":0 proof bloat bytes_per_thm=");
        seed_buf_put_u64(diag_out, bpt);
        seed_buf_puts(diag_out, " > ");
        seed_buf_put_u64(diag_out, max_bloat);
        seed_buf_puts(diag_out, " | fix: compress proof\n");
        violations++;
    }

    if (chal_path) {
        violations += al_check_challenge(path, chal_path, g_al_clean,
                                         seed_strlen(g_al_clean), diag_out);
    }

    if (out_violations) *out_violations = violations;
    if (out_theorems) *out_theorems = theorems;

    if (violations > 0U) {
        return false;
    }
    seed_buf_puts(diag_out, "AUDIT_LEAN_OK file=");
    seed_buf_puts(diag_out, path);
    if (has_cov) {
        seed_buf_puts(diag_out, " emitted=");
        seed_buf_put_u64(diag_out, cov_emitted);
        seed_buf_putc(diag_out, '/');
        seed_buf_put_u64(diag_out, cov_total);
        seed_buf_puts(diag_out, " skipped=");
        seed_buf_put_u64(diag_out, cov_skipped);
    }
    seed_buf_puts(diag_out, " theorems=");
    seed_buf_put_u64(diag_out, theorems);
    seed_buf_puts(diag_out, " bytes=");
    seed_buf_put_u64(diag_out, (uint64_t)n);
    seed_buf_puts(diag_out, " bytes_per_thm=");
    seed_buf_put_u64(diag_out, bpt);
    seed_buf_puts(diag_out, " violations=0\n");
    return true;
}

int seed_audit_lean_cli_main(uint32_t argc, char **argv) {
    uint64_t uargc = (uint64_t)argc;
    if (uargc < UINT64_C(2) || uargc > UINT64_C(64)) {
        puts("Usage: seed audit-lean <file.lean> [--strict] [--max-bloat <N>] [--challenge <spec.lean>]");
        return 1;
    }
    const char *path = argv[1];
    const char *chal_path = NULL;
    uint64_t max_bloat = UINT64_C(2500);
    for (uint64_t i = UINT64_C(2); i < uargc; ++i) {
        if (seed_streq(argv[i], "--max-bloat") && i + UINT64_C(1) < uargc) {
            max_bloat = (uint64_t)strtoull(argv[i + UINT64_C(1)], NULL, 10);
            if (max_bloat < UINT64_C(64)) max_bloat = UINT64_C(64);
            i++;
        } else if (seed_streq(argv[i], "--challenge") && i + UINT64_C(1) < uargc) {
            chal_path = argv[i + UINT64_C(1)];
            i++;
        }
    }
    static char s_diag_buf[16384];
    seed_buf_t db;
    seed_buf_init(&db, s_diag_buf, sizeof(s_diag_buf));
    uint32_t viols = 0U;
    uint64_t thms = UINT64_C(0);
    bool ok = seed_audit_lean_check(path, chal_path, max_bloat, &db, &viols, &thms);
    fputs(s_diag_buf, stdout);
    if (!ok) {
        return (viols == 1U && s_diag_buf[0] == 'E' && s_diag_buf[1] == '0' &&
                s_diag_buf[2] == '1' && s_diag_buf[3] == '0' && s_diag_buf[4] == '0')
                   ? 1
                   : 2;
    }
    return 0;
}
