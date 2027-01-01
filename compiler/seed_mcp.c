/* SPDX-License-Identifier: MIT */
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/wait.h>
#include <unistd.h>

#include "seed_common.h"

/* ============================================================================
 * SEED_MCP — Zero-Heap Stdio JSON-RPC 2.0 MCP Server (v2.0.0)
 * ============================================================================
 * Protocol: newline-delimited JSON-RPC 2.0 over stdin/stdout (flushed cleanly).
 * Methods:
 *   initialize, notifications/initialized, ping, tools/list, tools/call
 * Native zero-heap tools (13 total):
 *   seed_check, seed_catalog, seed_mdl, seed_audit_lean, seed_fmt,
 *   seed_pkg_check, seed_phase, seed_test, seed_fix, seed_vcs_put,
 *   seed_vcs_merge, seed_synth, seed_opt
 * ============================================================================ */

extern int seed_pkg_check_to_buf(const char *dir, seed_buf_t *out);

#define SEED_MCP_LINE_CAP  (SEED_MAX_SRC)
#define SEED_MCP_RESP_CAP  (SEED_MAX_SRC * 2U)

static seed_unit_t g_mcp_u1;
static seed_unit_t g_mcp_u2;
static char g_mcp_line[SEED_MCP_LINE_CAP];
static char g_mcp_src[SEED_MAX_SRC];
static char g_mcp_clean[SEED_MAX_SRC];
static char g_mcp_text[SEED_MAX_SRC];
static char g_mcp_resp[SEED_MCP_RESP_CAP];
static uint8_t g_mcp_bin[SEED_MAX_SRC];
static char g_mcp_id[128];
static char g_mcp_method[128];
static char g_mcp_tool[64];
static char g_mcp_arg_path[512];
static char g_mcp_arg_path_b[512];
static char g_mcp_arg_dir[512];
static char g_mcp_arg_agent[64];
static char g_mcp_arg_change[64];
static char g_mcp_arg_ref_a[128];
static char g_mcp_arg_ref_b[128];
static char g_mcp_arg_src[SEED_MAX_SRC];

static bool mcp_is_ws(uint8_t c) {
    return c == ' ' || c == '\t' || c == '\r' || c == '\n';
}

static size_t mcp_read_file(const char *path, char *buf, size_t cap) {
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

static void mcp_buf_put_hex_byte(seed_buf_t *b, uint8_t v) {
    static const char kHex[17] = "0123456789abcdef";
    seed_buf_putc(b, kHex[(uint32_t)(v >> 4U) & 0xFU]);
    seed_buf_putc(b, kHex[(uint32_t)v & 0xFU]);
}

static void mcp_buf_put_json_str(seed_buf_t *b, const char *s, size_t len) {
    seed_buf_putc(b, '"');
    for (size_t i = 0U; i < len; ++i) {
        uint8_t c = (uint8_t)s[i];
        if (c == '"') {
            seed_buf_puts(b, "\\\"");
        } else if (c == '\\') {
            seed_buf_puts(b, "\\\\");
        } else if (c == '\b') {
            seed_buf_puts(b, "\\b");
        } else if (c == '\f') {
            seed_buf_puts(b, "\\f");
        } else if (c == '\n') {
            seed_buf_puts(b, "\\n");
        } else if (c == '\r') {
            seed_buf_puts(b, "\\r");
        } else if (c == '\t') {
            seed_buf_puts(b, "\\t");
        } else if (c < 0x20U) {
            seed_buf_puts(b, "\\u00");
            mcp_buf_put_hex_byte(b, c);
        } else {
            seed_buf_putc(b, (char)c);
        }
    }
    seed_buf_putc(b, '"');
}

static uint32_t mcp_hex_val(uint8_t c, bool *ok) {
    if (c >= '0' && c <= '9') {
        *ok = true;
        return (uint32_t)(c - (uint8_t)'0');
    }
    if (c >= 'a' && c <= 'f') {
        *ok = true;
        return (uint32_t)(c - (uint8_t)'a') + 10U;
    }
    if (c >= 'A' && c <= 'F') {
        *ok = true;
        return (uint32_t)(c - (uint8_t)'A') + 10U;
    }
    *ok = false;
    return 0U;
}

static bool mcp_json_skip_ws(const char *s, size_t len, size_t *pos) {
    while (*pos < len && mcp_is_ws((uint8_t)s[*pos])) {
        (*pos)++;
    }
    return *pos < len;
}

static bool mcp_json_read_string(const char *s, size_t len, size_t *pos, char *dst, size_t cap,
                                 size_t *out_len) {
    if (*pos >= len || s[*pos] != '"') {
        return false;
    }
    (*pos)++;
    size_t o = 0U;
    while (*pos < len) {
        uint8_t c = (uint8_t)s[*pos];
        (*pos)++;
        if (c == '"') {
            if (dst && cap > 0U) {
                dst[o] = '\0';
            }
            if (out_len) {
                *out_len = o;
            }
            return true;
        }
        if (c == '\\') {
            if (*pos >= len) {
                return false;
            }
            uint8_t e = (uint8_t)s[*pos];
            (*pos)++;
            uint8_t out_c = e;
            if (e == 'n') out_c = '\n';
            else if (e == 'r') out_c = '\r';
            else if (e == 't') out_c = '\t';
            else if (e == 'b') out_c = '\b';
            else if (e == 'f') out_c = '\f';
            else if (e == '"' || e == '\\' || e == '/') out_c = e;
            else if (e == 'u' && *pos + 4U <= len) {
                uint32_t cp = 0U;
                bool ok = true;
                for (uint32_t k = 0U; k < 4U; ++k) {
                    bool dk = false;
                    uint32_t d = mcp_hex_val((uint8_t)s[*pos + (size_t)k], &dk);
                    if (!dk) {
                        ok = false;
                        break;
                    }
                    cp = (cp << 4U) | d;
                }
                if (!ok) {
                    return false;
                }
                *pos += 4U;
                out_c = (cp <= 0x7FU) ? (uint8_t)cp : (uint8_t)'?';
            } else {
                return false;
            }
            if (dst && o + 1U < cap) {
                dst[o++] = (char)out_c;
            }
        } else {
            if (dst && o + 1U < cap) {
                dst[o++] = (char)c;
            }
        }
    }
    return false;
}

static bool mcp_json_skip_value(const char *s, size_t len, size_t *pos) {
    if (!mcp_json_skip_ws(s, len, pos)) {
        return false;
    }
    uint8_t c = (uint8_t)s[*pos];
    if (c == '"') {
        return mcp_json_read_string(s, len, pos, NULL, 0U, NULL);
    }
    if (c == '{' || c == '[') {
        uint8_t close_ch = (c == '{') ? (uint8_t)'}' : (uint8_t)']';
        uint32_t depth = 1U;
        (*pos)++;
        while (*pos < len && depth > 0U) {
            uint8_t cur = (uint8_t)s[*pos];
            if (cur == '"') {
                if (!mcp_json_read_string(s, len, pos, NULL, 0U, NULL)) {
                    return false;
                }
                continue;
            }
            if (cur == '{' || cur == '[') {
                depth++;
            } else if (cur == '}' || cur == ']') {
                depth--;
                if (depth == 0U && cur != close_ch) {
                    return false;
                }
            }
            (*pos)++;
        }
        return depth == 0U;
    }
    size_t start = *pos;
    while (*pos < len) {
        uint8_t cur = (uint8_t)s[*pos];
        if (mcp_is_ws(cur) || cur == ',' || cur == '}' || cur == ']') {
            break;
        }
        (*pos)++;
    }
    return *pos > start;
}

/* Locate a direct child key's value slice [val_start, val_end) inside a JSON object. */
static bool mcp_json_find_key(const char *obj, size_t len, const char *key,
                              size_t *val_start, size_t *val_end) {
    size_t pos = 0U;
    if (!mcp_json_skip_ws(obj, len, &pos) || obj[pos] != '{') {
        return false;
    }
    pos++;
    while (mcp_json_skip_ws(obj, len, &pos)) {
        if (obj[pos] == '}') {
            return false;
        }
        if (obj[pos] == ',') {
            pos++;
            continue;
        }
        char kbuf[128];
        size_t klen = 0U;
        if (!mcp_json_read_string(obj, len, &pos, kbuf, sizeof(kbuf), &klen)) {
            return false;
        }
        if (!mcp_json_skip_ws(obj, len, &pos) || obj[pos] != ':') {
            return false;
        }
        pos++;
        if (!mcp_json_skip_ws(obj, len, &pos)) {
            return false;
        }
        size_t vs = pos;
        if (!mcp_json_skip_value(obj, len, &pos)) {
            return false;
        }
        size_t ve = pos;
        if (seed_streq(kbuf, key)) {
            *val_start = vs;
            *val_end = ve;
            return true;
        }
    }
    return false;
}

static bool mcp_json_get_str(const char *obj, size_t len, const char *key,
                             char *dst, size_t cap, size_t *out_len) {
    size_t vs = 0U;
    size_t ve = 0U;
    if (!mcp_json_find_key(obj, len, key, &vs, &ve)) {
        return false;
    }
    size_t p = vs;
    return mcp_json_read_string(obj, ve, &p, dst, cap, out_len);
}

static bool mcp_json_get_u64(const char *obj, size_t len, const char *key, uint64_t *out) {
    size_t vs = 0U;
    size_t ve = 0U;
    if (!mcp_json_find_key(obj, len, key, &vs, &ve) || vs >= ve) {
        return false;
    }
    uint64_t val = UINT64_C(0);
    for (size_t i = vs; i < ve; ++i) {
        uint8_t c = (uint8_t)obj[i];
        if (c < '0' || c > '9') {
            return false;
        }
        val = val * UINT64_C(10) + (uint64_t)(c - (uint8_t)'0');
    }
    *out = val;
    return true;
}

static bool mcp_json_get_bool(const char *obj, size_t len, const char *key, bool *out) {
    size_t vs = 0U;
    size_t ve = 0U;
    if (!mcp_json_find_key(obj, len, key, &vs, &ve) || vs >= ve) {
        return false;
    }
    size_t vlen = ve - vs;
    if (vlen == 4U && obj[vs] == 't' && obj[vs + 1U] == 'r' &&
        obj[vs + 2U] == 'u' && obj[vs + 3U] == 'e') {
        *out = true;
        return true;
    }
    if (vlen == 5U && obj[vs] == 'f' && obj[vs + 1U] == 'a' &&
        obj[vs + 2U] == 'l' && obj[vs + 3U] == 's' && obj[vs + 4U] == 'e') {
        *out = false;
        return true;
    }
    return false;
}

/* ---- Safe arg validation & isolated stdout/stderr capture (zero heap/shell) ---- */

static bool mcp_valid_path(const char *s, size_t len) {
    if (!s || len == 0U || s[0] == '-') {
        return false;
    }
    for (size_t i = 0U; i < len; ++i) {
        uint8_t c = (uint8_t)s[i];
        if (c < 0x20U || c == 0x7FU || c == ';' || c == '|' || c == '&' || c == '`' || c == '$') {
            return false;
        }
    }
    return true;
}

static bool mcp_valid_token(const char *s, size_t len, bool allow_ref_chars) {
    if (!s || len == 0U || s[0] == '-') {
        return false;
    }
    for (size_t i = 0U; i < len; ++i) {
        uint8_t c = (uint8_t)s[i];
        bool ok = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                  (c >= '0' && c <= '9') || c == '_' || c == '-' || c == '.';
        if (!ok && allow_ref_chars && (c == ':' || c == '/')) {
            ok = true;
        }
        if (!ok) {
            return false;
        }
    }
    return true;
}

typedef int (*mcp_cli_fn_t)(uint32_t argc, char **argv);

static bool mcp_run_captured(mcp_cli_fn_t fn, uint32_t argc, char **argv,
                             seed_buf_t *out, int *out_rc) {
    if (!fn || !out || !out_rc) {
        return false;
    }
    int fds[2];
    if (pipe(fds) != 0) {
        seed_buf_puts(out, "E0100 mcp:0 pipe failed\n");
        *out_rc = 1;
        return false;
    }
    (void)fflush(stdout);
    (void)fflush(stderr);
    pid_t pid = fork();
    if (pid < 0) {
        (void)close(fds[0]);
        (void)close(fds[1]);
        seed_buf_puts(out, "E0100 mcp:0 fork failed\n");
        *out_rc = 1;
        return false;
    }
    if (pid == 0) {
        (void)close(fds[0]);
        int devnull = open("/dev/null", O_RDONLY);
        if (devnull >= 0) {
            (void)dup2(devnull, STDIN_FILENO);
            (void)close(devnull);
        }
        (void)dup2(fds[1], STDOUT_FILENO);
        (void)dup2(fds[1], STDERR_FILENO);
        (void)close(fds[1]);
        int rc = fn(argc, argv);
        (void)fflush(stdout);
        (void)fflush(stderr);
        _exit((rc < 0) ? 1 : ((rc > 255) ? 255 : rc));
    }
    (void)close(fds[1]);
    char chunk[1024];
    for (;;) {
        ssize_t nr = read(fds[0], chunk, sizeof(chunk));
        if (nr < 0) {
            if (errno == EINTR) {
                continue;
            }
            break;
        }
        if (nr == 0) {
            break;
        }
        size_t n = (size_t)nr;
        for (size_t i = 0U; i < n; ++i) {
            seed_buf_putc(out, chunk[i]);
        }
    }
    (void)close(fds[0]);
    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) {
            *out_rc = 1;
            return true;
        }
    }
    if (WIFEXITED(status)) {
        *out_rc = WEXITSTATUS(status);
    } else {
        *out_rc = 1;
    }
    return true;
}

/* ---- In-process MDL helpers (zero stdout contamination) ---- */

static uint64_t mcp_mdl_log2_q8(uint64_t x) {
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

static uint64_t mcp_mdl_kt_bits(const seed_unit_t *u) {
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
    uint64_t log_tot = mcp_mdl_log2_q8(total);
    uint64_t bits_q8 = UINT64_C(0);
    uint64_t active = UINT64_C(0);
    for (uint32_t op = 0U; op < 128U; ++op) {
        if (hist[op] == UINT64_C(0)) continue;
        active++;
        uint64_t log_c = mcp_mdl_log2_q8(hist[op]);
        uint64_t delta = (log_tot >= log_c) ? (log_tot - log_c) : UINT64_C(0);
        bits_q8 += hist[op] * delta;
    }
    if (active > UINT64_C(1)) {
        bits_q8 += ((active - UINT64_C(1)) * log_tot) >> UINT64_C(1);
    }
    return (bits_q8 + UINT64_C(255)) >> UINT64_C(8);
}

static uint64_t mcp_mdl_motif_hash(const seed_unit_t *u, uint32_t i) {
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

static uint64_t mcp_u64_div_approx(uint64_t num, uint64_t den) {
    if (den == UINT64_C(0)) return UINT64_C(0);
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

/* ---- In-process Lean-Ring0 Audit helpers (zero stdout contamination) ---- */

static bool mcp_al_is_ident(uint8_t c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
           (c >= '0' && c <= '9') || c == '_' || c == '\'' || c == '.' || c == '!' || c == '?';
}

static bool mcp_al_tok_eq(const char *s, size_t len, const char *lit) {
    size_t i = 0U;
    while (i < len && lit[i] != '\0') {
        if (s[i] != lit[i]) return false;
        i++;
    }
    return i == len && lit[i] == '\0';
}

static bool mcp_al_tok_starts(const char *s, size_t len, const char *prefix) {
    size_t i = 0U;
    while (prefix[i] != '\0') {
        if (i >= len || s[i] != prefix[i]) return false;
        i++;
    }
    return true;
}

static bool mcp_al_in_list(const char *s, size_t len, const char *const *list) {
    for (uint32_t i = 0U; list[i] != NULL; ++i) {
        if (mcp_al_tok_eq(s, len, list[i])) return true;
    }
    return false;
}

static bool mcp_al_strip_comments(const char *src, size_t n, char *dst, size_t cap) {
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

static bool mcp_load_seed_arg(const char *args, size_t alen, seed_unit_t *u, seed_buf_t *err_out) {
    size_t plen = 0U;
    size_t slen = 0U;
    if (mcp_json_get_str(args, alen, "path", g_mcp_arg_path, sizeof(g_mcp_arg_path), &plen) &&
        plen > 0U) {
        if (!seed_parse_file_with_imports(u, g_mcp_arg_path)) {
            seed_buf_puts(err_out, "E0100 io:0 cannot read ");
            seed_buf_puts(err_out, g_mcp_arg_path);
            seed_buf_putc(err_out, '\n');
            return false;
        }
        (void)seed_air_check_and_erase(u);
        return true;
    }
    if (mcp_json_get_str(args, alen, "source", g_mcp_arg_src, sizeof(g_mcp_arg_src), &slen) &&
        slen > 0U) {
        (void)seed_parse_source(u, g_mcp_arg_src, slen);
        (void)seed_air_check_and_erase(u);
        return true;
    }
    seed_buf_puts(err_out, "E0100 mcp:0 missing required argument `path` or `source`\n");
    return false;
}

static bool mcp_tool_seed_check(const char *args, size_t alen, seed_buf_t *out, bool *is_err) {
    if (!mcp_load_seed_arg(args, alen, &g_mcp_u1, out)) {
        *is_err = true;
        return true;
    }
    seed_diag_format_agent(&g_mcp_u1, out);
    *is_err = (g_mcp_u1.diag_count > 0U);
    return true;
}

static bool mcp_tool_seed_catalog(const char *args, size_t alen, seed_buf_t *out, bool *is_err) {
    if (!mcp_load_seed_arg(args, alen, &g_mcp_u1, out)) {
        *is_err = true;
        return true;
    }
    if (g_mcp_u1.diag_count > 0U) {
        seed_diag_format_agent(&g_mcp_u1, out);
        *is_err = true;
        return true;
    }
    seed_catalog_compact(&g_mcp_u1, out);
    *is_err = false;
    return true;
}

static bool mcp_tool_seed_fmt(const char *args, size_t alen, seed_buf_t *out, bool *is_err) {
    if (!mcp_load_seed_arg(args, alen, &g_mcp_u1, out)) {
        *is_err = true;
        return true;
    }
    if (g_mcp_u1.diag_count > 0U) {
        seed_diag_format_agent(&g_mcp_u1, out);
        *is_err = true;
        return true;
    }
    size_t blen = seed_sdag_encode_col_full(&g_mcp_u1, g_mcp_bin, sizeof(g_mcp_bin), true, true);
    if (blen == 0U || !seed_sdag_decode_col_full(g_mcp_bin, blen, &g_mcp_u2)) {
        seed_buf_puts(out, "E0100 fmt:0 SDGC roundtrip failed\n");
        *is_err = true;
        return true;
    }
    if (!seed_lens_emit_seed(&g_mcp_u2, out)) {
        seed_buf_puts(out, "E0100 fmt:0 emit failed\n");
        *is_err = true;
        return true;
    }
    *is_err = false;
    return true;
}

static bool mcp_tool_seed_mdl(const char *args, size_t alen, seed_buf_t *out, bool *is_err) {
    size_t plen = 0U;
    if (!mcp_json_get_str(args, alen, "path", g_mcp_arg_path, sizeof(g_mcp_arg_path), &plen) ||
        plen == 0U) {
        seed_buf_puts(out, "E0100 mdl:0 missing required argument `path`\n");
        *is_err = true;
        return true;
    }
    if (!seed_parse_file_with_imports(&g_mcp_u1, g_mcp_arg_path)) {
        seed_buf_puts(out, "E0100 mdl:0 cannot read ");
        seed_buf_puts(out, g_mcp_arg_path);
        seed_buf_putc(out, '\n');
        *is_err = true;
        return true;
    }
    (void)seed_air_check_and_erase(&g_mcp_u1);
    if (g_mcp_u1.diag_count > 0U) {
        seed_diag_format_agent(&g_mcp_u1, out);
        *is_err = true;
        return true;
    }
    size_t sdgc_a = seed_sdag_encode_col_full(&g_mcp_u1, g_mcp_bin, sizeof(g_mcp_bin), true, true);
    uint64_t kt_a = mcp_mdl_kt_bits(&g_mcp_u1);
    uint32_t mag_a = 0U;
    for (uint32_t i = 0U; i < g_mcp_u1.fn_count; ++i) {
        mag_a += (uint32_t)g_mcp_u1.fns[i].magic_used;
    }

    size_t pblen = 0U;
    if (!mcp_json_get_str(args, alen, "path_b", g_mcp_arg_path_b, sizeof(g_mcp_arg_path_b),
                          &pblen) || pblen == 0U) {
        seed_buf_puts(out, "MDL file=");
        seed_buf_puts(out, g_mcp_arg_path);
        seed_buf_puts(out, " sdgc=");
        seed_buf_put_u64(out, (uint64_t)sdgc_a);
        seed_buf_puts(out, " skel=");
        seed_buf_put_u64(out, (uint64_t)g_mcp_u1.skel_count);
        seed_buf_puts(out, " slot=");
        seed_buf_put_u64(out, (uint64_t)g_mcp_u1.slot_count);
        seed_buf_puts(out, " sym=");
        seed_buf_put_u64(out, (uint64_t)g_mcp_u1.sym_bytes);
        seed_buf_puts(out, " kt_bits=");
        seed_buf_put_u64(out, kt_a);
        seed_buf_puts(out, " unfold_rank=");
        seed_buf_put_u64(out, (uint64_t)g_mcp_u1.unfold_rank);
        seed_buf_puts(out, " magic=");
        seed_buf_put_u64(out, (uint64_t)mag_a);
        seed_buf_puts(out, " abi=");
        seed_buf_put_hex64(out, g_mcp_u1.pod_abi_hash);
        seed_buf_putc(out, '\n');
        *is_err = false;
        return true;
    }

    if (!seed_parse_file_with_imports(&g_mcp_u2, g_mcp_arg_path_b)) {
        seed_buf_puts(out, "E0100 mdl:0 cannot read ");
        seed_buf_puts(out, g_mcp_arg_path_b);
        seed_buf_putc(out, '\n');
        *is_err = true;
        return true;
    }
    (void)seed_air_check_and_erase(&g_mcp_u2);
    if (g_mcp_u2.diag_count > 0U) {
        seed_diag_format_agent(&g_mcp_u2, out);
        *is_err = true;
        return true;
    }
    size_t sdgc_b = seed_sdag_encode_col_full(&g_mcp_u2, g_mcp_bin, sizeof(g_mcp_bin), true, true);
    uint64_t kt_b = mcp_mdl_kt_bits(&g_mcp_u2);

    static uint64_t set_a[1024];
    static uint8_t used_a[1024];
    static uint64_t set_b[1024];
    static uint8_t seen_b[1024];
    seed_memset_s(used_a, 0U, sizeof(used_a));
    seed_memset_s(seen_b, 0U, sizeof(seen_b));
    uint64_t uniq_a = UINT64_C(0);
    for (uint32_t i = 1U; i < g_mcp_u1.skel_count; ++i) {
        uint64_t mh = mcp_mdl_motif_hash(&g_mcp_u1, i);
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
    for (uint32_t i = 1U; i < g_mcp_u2.skel_count; ++i) {
        uint64_t mh = mcp_mdl_motif_hash(&g_mcp_u2, i);
        uint32_t slot = (uint32_t)(mh & UINT64_C(1023));
        bool dup = false;
        for (uint32_t p = 0U; p < 1024U; ++p) {
            uint32_t idx = (slot + p) & 1023U;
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
            uint32_t idx = (slot + p) & 1023U;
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
    uint64_t diff_u = (union_u >= min_u) ? (union_u - min_u) : UINT64_C(0);
    uint64_t ncd_q16 = (max_u > UINT64_C(0)) ? mcp_u64_div_approx(diff_u << 16U, max_u)
                                             : UINT64_C(0);
    uint64_t saved_bits = shared * UINT64_C(24);
    uint64_t model_cost = UINT64_C(64) + (kt_a >> 4U) + (kt_b >> 4U);
    int64_t joint_delta = (saved_bits >= model_cost)
                              ? (int64_t)(saved_bits - model_cost)
                              : -(int64_t)(model_cost - saved_bits);
    seed_buf_puts(out, "MDL_PAIR a_sdgc=");
    seed_buf_put_u64(out, (uint64_t)sdgc_a);
    seed_buf_puts(out, " b_sdgc=");
    seed_buf_put_u64(out, (uint64_t)sdgc_b);
    seed_buf_puts(out, " shared_skel=");
    seed_buf_put_u64(out, shared);
    seed_buf_puts(out, " alpha_ncd_q16=");
    seed_buf_put_u64(out, ncd_q16);
    seed_buf_puts(out, " joint_delta_bits=");
    seed_buf_put_i64(out, joint_delta);
    seed_buf_putc(out, '\n');
    *is_err = false;
    return true;
}

static bool mcp_tool_seed_audit_lean(const char *args, size_t alen, seed_buf_t *out, bool *is_err) {
    size_t plen = 0U;
    if (!mcp_json_get_str(args, alen, "path", g_mcp_arg_path, sizeof(g_mcp_arg_path), &plen) ||
        plen == 0U) {
        seed_buf_puts(out, "E0100 audit-lean:0 missing required argument `path`\n");
        *is_err = true;
        return true;
    }
    uint64_t max_bloat = UINT64_C(2500);
    (void)mcp_json_get_u64(args, alen, "max_bloat", &max_bloat);
    if (max_bloat < UINT64_C(64)) {
        max_bloat = UINT64_C(64);
    }

    size_t n = mcp_read_file(g_mcp_arg_path, g_mcp_src, sizeof(g_mcp_src));
    if (n == 0U) {
        seed_buf_puts(out, "E0100 audit-lean:0 cannot read ");
        seed_buf_puts(out, g_mcp_arg_path);
        seed_buf_putc(out, '\n');
        *is_err = true;
        return true;
    }

    uint32_t violations = 0U;
    if (!mcp_al_strip_comments(g_mcp_src, n, g_mcp_clean, sizeof(g_mcp_clean))) {
        seed_buf_puts(out, "E0801 ");
        seed_buf_puts(out, g_mcp_arg_path);
        seed_buf_puts(out, ":0 unclosed /- block comment | fix: close comment\n");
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

    size_t i = 0U;
    while (g_mcp_clean[i] != '\0') {
        uint8_t c = (uint8_t)g_mcp_clean[i];
        if (c == '\n') {
            if (line_len > max_line_len) max_line_len = line_len;
            line_len = 0U;
            line_no++;
            i++;
            continue;
        }
        line_len++;
        if (!mcp_al_is_ident(c)) {
            i++;
            continue;
        }
        size_t start = i;
        while (g_mcp_clean[i] != '\0' && mcp_al_is_ident((uint8_t)g_mcp_clean[i])) {
            i++;
            line_len++;
        }
        if (line_len > 0U) line_len--;
        size_t tlen = i - start;
        const char *tok = g_mcp_clean + start;

        size_t cpy = (tlen < 63U) ? tlen : 63U;
        if (prev_tok[0] != '\0' && mcp_al_tok_eq(tok, tlen, prev_tok)) {
            same_run++;
            if (same_run > max_run) max_run = same_run;
        } else {
            seed_memcpy_s(prev_tok, tok, cpy);
            prev_tok[cpy] = '\0';
            same_run = 1U;
        }

        if (mcp_al_tok_eq(tok, tlen, "theorem") || mcp_al_tok_eq(tok, tlen, "lemma")) {
            theorems++;
            continue;
        }
        if (mcp_al_tok_eq(tok, tlen, "def") || mcp_al_tok_eq(tok, tlen, "abbrev")) {
            defs++;
        }
        if (mcp_al_in_list(tok, tlen, kEscapeTokens) || mcp_al_tok_starts(tok, tlen, "Lean.")) {
            seed_buf_puts(out, "E0801 ");
            seed_buf_puts(out, g_mcp_arg_path);
            seed_buf_putc(out, ':');
            seed_buf_put_u64(out, (uint64_t)line_no);
            seed_buf_puts(out, " forbidden Lean-Ring0 escape\n");
            violations++;
        } else if (mcp_al_in_list(tok, tlen, kShadowTokens)) {
            seed_buf_puts(out, "E0802 ");
            seed_buf_puts(out, g_mcp_arg_path);
            seed_buf_putc(out, ':');
            seed_buf_put_u64(out, (uint64_t)line_no);
            seed_buf_puts(out, " forbidden shadowing/instance\n");
            violations++;
        }
    }
    if (line_len > max_line_len) max_line_len = line_len;

    uint64_t denom = (theorems > UINT64_C(0)) ? theorems
                                              : ((defs > UINT64_C(0)) ? defs : UINT64_C(1));
    uint64_t bpt = mcp_u64_div_approx((uint64_t)n, denom);
    if (max_run >= 24U) {
        seed_buf_puts(out, "E0803 token padding anomaly\n");
        violations++;
    }
    if (max_line_len >= 512U) {
        seed_buf_puts(out, "E0803 abnormal line length\n");
        violations++;
    }
    if (bpt > max_bloat) {
        seed_buf_puts(out, "E0803 proof bloat bytes_per_thm exceeded\n");
        violations++;
    }

    if (violations > 0U) {
        *is_err = true;
        return true;
    }
    seed_buf_puts(out, "AUDIT_LEAN_OK file=");
    seed_buf_puts(out, g_mcp_arg_path);
    seed_buf_puts(out, " theorems=");
    seed_buf_put_u64(out, theorems);
    seed_buf_puts(out, " bytes=");
    seed_buf_put_u64(out, (uint64_t)n);
    seed_buf_puts(out, " bytes_per_thm=");
    seed_buf_put_u64(out, bpt);
    seed_buf_puts(out, " violations=0\n");
    *is_err = false;
    return true;
}

static bool mcp_tool_seed_pkg_check(const char *args, size_t alen, seed_buf_t *out, bool *is_err) {
    size_t dlen = 0U;
    if (!mcp_json_get_str(args, alen, "dir", g_mcp_arg_dir, sizeof(g_mcp_arg_dir), &dlen) ||
        dlen == 0U) {
        seed_strcpy_s(g_mcp_arg_dir, sizeof(g_mcp_arg_dir), ".");
    }
    int rc = seed_pkg_check_to_buf(g_mcp_arg_dir, out);
    *is_err = (rc != 0);
    return true;
}

static bool mcp_tool_seed_phase(const char *args, size_t alen, seed_buf_t *out, bool *is_err) {
    size_t plen = 0U;
    if (!mcp_json_get_str(args, alen, "path", g_mcp_arg_path, sizeof(g_mcp_arg_path), &plen) ||
        plen == 0U) {
        seed_buf_puts(out, "E0100 seed_phase:0 missing path");
        *is_err = true;
        return true;
    }
    uint64_t mb = UINT64_C(0);
    (void)mcp_json_get_u64(args, alen, "max_betti1", &mb);
    if (!seed_parse_file_with_imports(&g_mcp_u1, g_mcp_arg_path)) {
        seed_buf_puts(out, "E0100 seed_phase:0 cannot read file");
        *is_err = true;
        return true;
    }
    (void)seed_air_check_and_erase(&g_mcp_u1);
    if (g_mcp_u1.diag_count > 0U) {
        seed_diag_format_agent(&g_mcp_u1, out);
        *is_err = true;
        return true;
    }
    uint32_t viols = 0U;
    (void)seed_phase_format_to_buf(&g_mcp_u1, g_mcp_arg_path, (uint32_t)mb, false, out, &viols);
    *is_err = (viols > 0U);
    return true;
}

static bool mcp_tool_seed_test(const char *args, size_t alen, seed_buf_t *out, bool *is_err) {
    size_t plen = 0U;
    if (!mcp_json_get_str(args, alen, "path", g_mcp_arg_path, sizeof(g_mcp_arg_path), &plen) ||
        !mcp_valid_path(g_mcp_arg_path, plen)) {
        seed_buf_puts(out, "E0100 test:0 missing or invalid argument `path`\n");
        *is_err = true;
        return true;
    }
    static char kArgTest[] = "test";
    char *argv[2] = { kArgTest, g_mcp_arg_path };
    int rc = 1;
    (void)mcp_run_captured(seed_test_cli_main, 2U, argv, out, &rc);
    *is_err = (rc != 0);
    return true;
}

static bool mcp_tool_seed_fix(const char *args, size_t alen, seed_buf_t *out, bool *is_err) {
    size_t plen = 0U;
    size_t slen = 0U;
    const char *src = NULL;
    size_t src_len = 0U;
    if (mcp_json_get_str(args, alen, "path", g_mcp_arg_path, sizeof(g_mcp_arg_path), &plen) &&
        plen > 0U) {
        if (!mcp_valid_path(g_mcp_arg_path, plen)) {
            seed_buf_puts(out, "E0100 fix:0 invalid argument `path`\n");
            *is_err = true;
            return true;
        }
        src_len = mcp_read_file(g_mcp_arg_path, g_mcp_src, sizeof(g_mcp_src));
        if (src_len == 0U) {
            seed_buf_puts(out, "E0100 fix:0 cannot read ");
            seed_buf_puts(out, g_mcp_arg_path);
            seed_buf_putc(out, '\n');
            *is_err = true;
            return true;
        }
        src = g_mcp_src;
    } else if (mcp_json_get_str(args, alen, "source", g_mcp_arg_src, sizeof(g_mcp_arg_src),
                                &slen) && slen > 0U) {
        src = g_mcp_arg_src;
        src_len = slen;
    } else {
        seed_buf_puts(out, "E0100 fix:0 missing required argument `path` or `source`\n");
        *is_err = true;
        return true;
    }
    if (!seed_fix_safe_source(src, src_len, &g_mcp_u1, out)) {
        seed_buf_puts(out, "\nE0100 fix:0 auto-fix failed\n");
        *is_err = true;
        return true;
    }
    *is_err = false;
    return true;
}

static bool mcp_tool_seed_vcs_put(const char *args, size_t alen, seed_buf_t *out, bool *is_err) {
    size_t plen = 0U;
    if (!mcp_json_get_str(args, alen, "path", g_mcp_arg_path, sizeof(g_mcp_arg_path), &plen) ||
        !mcp_valid_path(g_mcp_arg_path, plen)) {
        seed_buf_puts(out, "E0100 vcs_put:0 missing or invalid argument `path`\n");
        *is_err = true;
        return true;
    }
    size_t al = 0U;
    if (!mcp_json_get_str(args, alen, "agent", g_mcp_arg_agent, sizeof(g_mcp_arg_agent), &al) ||
        al == 0U) {
        seed_strcpy_s(g_mcp_arg_agent, sizeof(g_mcp_arg_agent), "mcp");
    } else if (!mcp_valid_token(g_mcp_arg_agent, al, false)) {
        seed_buf_puts(out, "E0100 vcs_put:0 invalid argument `agent`\n");
        *is_err = true;
        return true;
    }
    size_t cl = 0U;
    if (!mcp_json_get_str(args, alen, "change", g_mcp_arg_change, sizeof(g_mcp_arg_change), &cl) ||
        cl == 0U) {
        seed_strcpy_s(g_mcp_arg_change, sizeof(g_mcp_arg_change), "patch");
    } else if (!mcp_valid_token(g_mcp_arg_change, cl, true)) {
        seed_buf_puts(out, "E0100 vcs_put:0 invalid argument `change`\n");
        *is_err = true;
        return true;
    }
    size_t dl = 0U;
    if (!mcp_json_get_str(args, alen, "repo", g_mcp_arg_dir, sizeof(g_mcp_arg_dir), &dl) ||
        dl == 0U) {
        seed_strcpy_s(g_mcp_arg_dir, sizeof(g_mcp_arg_dir), ".seed");
    } else if (!mcp_valid_path(g_mcp_arg_dir, dl)) {
        seed_buf_puts(out, "E0100 vcs_put:0 invalid argument `repo`\n");
        *is_err = true;
        return true;
    }
    static char kArgVcs[] = "vcs";
    static char kArgPut[] = "put";
    static char kArgFlagAgent[] = "--agent";
    static char kArgFlagChange[] = "--change";
    static char kArgFlagNoHead[] = "--no-head";
    static char kArgFlagRepo[] = "--repo";
    char *argv[10] = {
        kArgVcs, kArgPut, g_mcp_arg_path,
        kArgFlagAgent, g_mcp_arg_agent,
        kArgFlagChange, g_mcp_arg_change,
        kArgFlagNoHead,
        kArgFlagRepo, g_mcp_arg_dir
    };
    int rc = 1;
    (void)mcp_run_captured(seed_vcs_cli_main, 10U, argv, out, &rc);
    *is_err = (rc != 0);
    return true;
}

static bool mcp_tool_seed_synth(const char *args, size_t alen, seed_buf_t *out, bool *is_err) {
    size_t lp = 0U, lo = 0U, lc = 0U;
    if (!mcp_json_get_str(args, alen, "path", g_mcp_arg_path, sizeof(g_mcp_arg_path), &lp) ||
        !mcp_valid_path(g_mcp_arg_path, lp)) {
        seed_buf_puts(out, "E0100 synth:0 missing or invalid `path`\n");
        *is_err = true;
        return true;
    }
    if (!mcp_json_get_str(args, alen, "out", g_mcp_arg_dir, sizeof(g_mcp_arg_dir), &lo) ||
        !mcp_valid_path(g_mcp_arg_dir, lo)) {
        seed_buf_puts(out, "E0100 synth:0 missing or invalid `out`\n");
        *is_err = true;
        return true;
    }
    bool has_cert = mcp_json_get_str(args, alen, "lean_cert", g_mcp_arg_path_b,
                                     sizeof(g_mcp_arg_path_b), &lc) &&
                    mcp_valid_path(g_mcp_arg_path_b, lc);
    char *argv[7];
    uint32_t argc = 0U;
    argv[argc++] = "synth";
    argv[argc++] = g_mcp_arg_path;
    argv[argc++] = "-o";
    argv[argc++] = g_mcp_arg_dir;
    if (has_cert) {
        argv[argc++] = "--lean-cert";
        argv[argc++] = g_mcp_arg_path_b;
    }
    int rc = 0;
    (void)mcp_run_captured(seed_synth_cli_main, argc, argv, out, &rc);
    *is_err = (rc != 0);
    return true;
}

static bool mcp_tool_seed_opt(const char *args, size_t alen, seed_buf_t *out, bool *is_err) {
    size_t lp = 0U, lo = 0U, lc = 0U;
    if (!mcp_json_get_str(args, alen, "path", g_mcp_arg_path, sizeof(g_mcp_arg_path), &lp) ||
        !mcp_valid_path(g_mcp_arg_path, lp)) {
        seed_buf_puts(out, "E0100 opt:0 missing or invalid `path`\n");
        *is_err = true;
        return true;
    }
    if (!mcp_json_get_str(args, alen, "out", g_mcp_arg_dir, sizeof(g_mcp_arg_dir), &lo) ||
        !mcp_valid_path(g_mcp_arg_dir, lo)) {
        seed_buf_puts(out, "E0100 opt:0 missing or invalid `out`\n");
        *is_err = true;
        return true;
    }
    bool has_cert = mcp_json_get_str(args, alen, "lean_cert", g_mcp_arg_path_b,
                                     sizeof(g_mcp_arg_path_b), &lc) &&
                    mcp_valid_path(g_mcp_arg_path_b, lc);
    char *argv[9];
    uint32_t argc = 0U;
    argv[argc++] = "opt";
    argv[argc++] = g_mcp_arg_path;
    argv[argc++] = "-o";
    argv[argc++] = g_mcp_arg_dir;
    argv[argc++] = "--egraph";
    argv[argc++] = "--stats";
    if (has_cert) {
        argv[argc++] = "--lean-cert";
        argv[argc++] = g_mcp_arg_path_b;
    }
    int rc = 0;
    (void)mcp_run_captured(seed_opt_cli_main, argc, argv, out, &rc);
    *is_err = (rc != 0);
    return true;
}

static bool mcp_tool_seed_vcs_merge(const char *args, size_t alen, seed_buf_t *out, bool *is_err) {
    size_t la = 0U;
    size_t lb = 0U;
    if (!mcp_json_get_str(args, alen, "a", g_mcp_arg_ref_a, sizeof(g_mcp_arg_ref_a), &la) ||
        !mcp_valid_token(g_mcp_arg_ref_a, la, true)) {
        seed_buf_puts(out, "E0100 vcs_merge:0 missing or invalid argument `a`\n");
        *is_err = true;
        return true;
    }
    if (!mcp_json_get_str(args, alen, "b", g_mcp_arg_ref_b, sizeof(g_mcp_arg_ref_b), &lb) ||
        !mcp_valid_token(g_mcp_arg_ref_b, lb, true)) {
        seed_buf_puts(out, "E0100 vcs_merge:0 missing or invalid argument `b`\n");
        *is_err = true;
        return true;
    }
    size_t dl = 0U;
    if (!mcp_json_get_str(args, alen, "repo", g_mcp_arg_dir, sizeof(g_mcp_arg_dir), &dl) ||
        dl == 0U) {
        seed_strcpy_s(g_mcp_arg_dir, sizeof(g_mcp_arg_dir), ".seed");
    } else if (!mcp_valid_path(g_mcp_arg_dir, dl)) {
        seed_buf_puts(out, "E0100 vcs_merge:0 invalid argument `repo`\n");
        *is_err = true;
        return true;
    }
    bool resolve_mdl = false;
    bool strict = false;
    (void)mcp_json_get_bool(args, alen, "resolve_mdl", &resolve_mdl);
    (void)mcp_json_get_bool(args, alen, "strict", &strict);

    static char kArgVcs[] = "vcs";
    static char kArgMerge[] = "merge";
    static char kArgFlagMdl[] = "--resolve=mdl";
    static char kArgFlagStrict[] = "--strict";
    static char kArgFlagRepo[] = "--repo";
    char *argv[8];
    uint32_t argc = 0U;
    argv[argc++] = kArgVcs;
    argv[argc++] = kArgMerge;
    argv[argc++] = g_mcp_arg_ref_a;
    argv[argc++] = g_mcp_arg_ref_b;
    if (resolve_mdl) {
        argv[argc++] = kArgFlagMdl;
    }
    if (strict) {
        argv[argc++] = kArgFlagStrict;
    }
    argv[argc++] = kArgFlagRepo;
    argv[argc++] = g_mcp_arg_dir;

    int rc = 1;
    (void)mcp_run_captured(seed_vcs_cli_main, argc, argv, out, &rc);
    *is_err = (rc != 0);
    return true;
}

static bool mcp_tool_seed_cegar_guard(const char *args, size_t alen, seed_buf_t *out,
                                      bool *is_err) {
    size_t plen = 0U;
    if (!mcp_json_get_str(args, alen, "path", g_mcp_arg_path, sizeof(g_mcp_arg_path), &plen) ||
        plen == 0U) {
        seed_buf_puts(out, "E0105 mcp:0 missing required argument `path`\n");
        *is_err = true;
        return false;
    }
    const char *prop = NULL;
    size_t prlen = 0U;
    if (mcp_json_get_str(args, alen, "prop", g_mcp_arg_change, sizeof(g_mcp_arg_change), &prlen) &&
        prlen > 0U) {
        prop = g_mcp_arg_change;
    }
    uint32_t max_rounds = 8U;
    uint64_t rval = UINT64_C(8);
    if (mcp_json_get_u64(args, alen, "max_rounds", &rval) && rval >= UINT64_C(1) &&
        rval <= UINT64_C(8)) {
        max_rounds = (uint32_t)rval;
    }
    int rc = seed_cegar_guard_to_buf(g_mcp_arg_path, prop, max_rounds, NULL, NULL, out);
    *is_err = (rc != 0);
    return true;
}

static bool mcp_tool_seed_cegar_lean(const char *args, size_t alen, seed_buf_t *out,
                                     bool *is_err) {
    size_t clen = 0U, dlen = 0U;
    if (!mcp_json_get_str(args, alen, "challenge_path", g_mcp_arg_path, sizeof(g_mcp_arg_path),
                          &clen) ||
        clen == 0U ||
        !mcp_json_get_str(args, alen, "candidate_path", g_mcp_arg_path_b,
                          sizeof(g_mcp_arg_path_b), &dlen) ||
        dlen == 0U) {
        seed_buf_puts(out,
                      "E0105 mcp:0 missing required `challenge_path` or `candidate_path`\n");
        *is_err = true;
        return false;
    }
    const char *seed_path = NULL;
    size_t slen = 0U;
    if (mcp_json_get_str(args, alen, "seed_path", g_mcp_arg_dir, sizeof(g_mcp_arg_dir), &slen) &&
        slen > 0U) {
        seed_path = g_mcp_arg_dir;
    }
    int rc = seed_cegar_lean_to_buf(g_mcp_arg_path, g_mcp_arg_path_b, seed_path, UINT64_C(2500),
                                    out);
    *is_err = (rc != 0);
    return true;
}

static void mcp_emit_response_prefix(seed_buf_t *resp, const char *id_raw) {
    seed_buf_puts(resp, "{\"jsonrpc\":\"2.0\",\"id\":");
    seed_buf_puts(resp, (id_raw && id_raw[0] != '\0') ? id_raw : "null");
}

static void mcp_emit_error(seed_buf_t *resp, const char *id_raw, int64_t code, const char *msg) {
    mcp_emit_response_prefix(resp, id_raw);
    seed_buf_puts(resp, ",\"error\":{\"code\":");
    seed_buf_put_i64(resp, code);
    seed_buf_puts(resp, ",\"message\":");
    mcp_buf_put_json_str(resp, msg, seed_strlen(msg));
    seed_buf_puts(resp, "}}\n");
}

static void mcp_emit_tools_list(seed_buf_t *resp, const char *id_raw) {
    mcp_emit_response_prefix(resp, id_raw);
    seed_buf_puts(resp, ",\"result\":{\"tools\":[");
    seed_buf_puts(resp,
        "{\"name\":\"seed_check\","
        "\"description\":\"Check a Seed file or inline source for Ring-0 safety, effects, and ABI hash\","
        "\"inputSchema\":{\"type\":\"object\",\"properties\":{"
        "\"path\":{\"type\":\"string\"},\"source\":{\"type\":\"string\"}}}},");
    seed_buf_puts(resp,
        "{\"name\":\"seed_catalog\","
        "\"description\":\"Emit compact API signature card for a Seed file or inline source\","
        "\"inputSchema\":{\"type\":\"object\",\"properties\":{"
        "\"path\":{\"type\":\"string\"},\"source\":{\"type\":\"string\"}}}},");
    seed_buf_puts(resp,
        "{\"name\":\"seed_mdl\","
        "\"description\":\"Compute INFO Three-Fiber structural alpha-MDL and KT bits\","
        "\"inputSchema\":{\"type\":\"object\",\"properties\":{"
        "\"path\":{\"type\":\"string\"},\"path_b\":{\"type\":\"string\"}},\"required\":[\"path\"]}},");
    seed_buf_puts(resp,
        "{\"name\":\"seed_audit_lean\","
        "\"description\":\"Audit a Lean file against the Lean-Ring0 jail and anti-proof-hacking gate\","
        "\"inputSchema\":{\"type\":\"object\",\"properties\":{"
        "\"path\":{\"type\":\"string\"},\"max_bloat\":{\"type\":\"number\"}},\"required\":[\"path\"]}},");
    seed_buf_puts(resp,
        "{\"name\":\"seed_fmt\","
        "\"description\":\"Format a Seed file or inline source via canonical SDGC roundtrip\","
        "\"inputSchema\":{\"type\":\"object\",\"properties\":{"
        "\"path\":{\"type\":\"string\"},\"source\":{\"type\":\"string\"}}}},");
    seed_buf_puts(resp,
        "{\"name\":\"seed_pkg_check\","
        "\"description\":\"Verify seed.manifest ABI pins and Supply-Chain Capability Firewall\","
        "\"inputSchema\":{\"type\":\"object\",\"properties\":{"
        "\"dir\":{\"type\":\"string\"}}}},");
    seed_buf_puts(resp,
        "{\"name\":\"seed_phase\","
        "\"description\":\"Analyze per-function (mu, betti1) phase classification and POD Kan-Cut hints\","
        "\"inputSchema\":{\"type\":\"object\",\"properties\":{"
        "\"path\":{\"type\":\"string\"},\"max_betti1\":{\"type\":\"number\"}},\"required\":[\"path\"]}},");
    seed_buf_puts(resp,
        "{\"name\":\"seed_test\","
        "\"description\":\"Run built-in Seed tests and properties on a .seed file\","
        "\"inputSchema\":{\"type\":\"object\",\"properties\":{"
        "\"path\":{\"type\":\"string\"}},\"required\":[\"path\"]}},");
    seed_buf_puts(resp,
        "{\"name\":\"seed_fix\","
        "\"description\":\"Run deterministic safe auto-fix (cell64 padding) on a Seed file or inline source\","
        "\"inputSchema\":{\"type\":\"object\",\"properties\":{"
        "\"path\":{\"type\":\"string\"},\"source\":{\"type\":\"string\"}}}},");
    seed_buf_puts(resp,
        "{\"name\":\"seed_vcs_put\","
        "\"description\":\"Stage a Seed patch into a SDAG-V repository with --no-head\","
        "\"inputSchema\":{\"type\":\"object\",\"properties\":{"
        "\"path\":{\"type\":\"string\"},\"agent\":{\"type\":\"string\"},"
        "\"change\":{\"type\":\"string\"},\"repo\":{\"type\":\"string\"}},\"required\":[\"path\"]}},");
    seed_buf_puts(resp,
        "{\"name\":\"seed_vcs_merge\","
        "\"description\":\"Semantically merge two SDAG-V refs with optional MDL resolution and strict mode\","
        "\"inputSchema\":{\"type\":\"object\",\"properties\":{"
        "\"a\":{\"type\":\"string\"},\"b\":{\"type\":\"string\"},"
        "\"resolve_mdl\":{\"type\":\"boolean\"},\"strict\":{\"type\":\"boolean\"},"
        "\"repo\":{\"type\":\"string\"}},\"required\":[\"a\",\"b\"]}},");
    seed_buf_puts(resp,
        "{\"name\":\"seed_synth\","
        "\"description\":\"Synthesize zero-float Ring-0 fixed-point/shift .seed kernels and Lean 4 error cert from .smath\","
        "\"inputSchema\":{\"type\":\"object\",\"properties\":{"
        "\"path\":{\"type\":\"string\"},\"out\":{\"type\":\"string\"},"
        "\"lean_cert\":{\"type\":\"string\"}},\"required\":[\"path\",\"out\"]}},");
    seed_buf_puts(resp,
        "{\"name\":\"seed_opt\","
        "\"description\":\"Optimize a Seed program via bounded zero-heap SDAG E-Graph (MDL x Phase) and emit Lean 4 equiv cert\","
        "\"inputSchema\":{\"type\":\"object\",\"properties\":{"
        "\"path\":{\"type\":\"string\"},\"out\":{\"type\":\"string\"},"
        "\"lean_cert\":{\"type\":\"string\"}},\"required\":[\"path\",\"out\"]}},");
    seed_buf_puts(resp,
        "{\"name\":\"seed_cegar_guard\","
        "\"description\":\"Synthesize minimal-MDL precondition guards via zero-heap bitmask CEGAR + exact Z3 QF_BV scars\","
        "\"inputSchema\":{\"type\":\"object\",\"properties\":{"
        "\"path\":{\"type\":\"string\"},\"prop\":{\"type\":\"string\"},"
        "\"max_rounds\":{\"type\":\"number\"}},\"required\":[\"path\"]}},");
    seed_buf_puts(resp,
        "{\"name\":\"seed_cegar_lean\","
        "\"description\":\"Verify a Lean 4 proof against Anti-Lobotomy challenge signature lock, optional twin .seed QF_BV refutation, and Lean typechecker\","
        "\"inputSchema\":{\"type\":\"object\",\"properties\":{"
        "\"challenge_path\":{\"type\":\"string\"},\"candidate_path\":{\"type\":\"string\"},"
        "\"seed_path\":{\"type\":\"string\"}},\"required\":[\"challenge_path\",\"candidate_path\"]}}");
    seed_buf_puts(resp, "]}}\n");
}

static void mcp_handle_line(const char *line, size_t len) {
    size_t start = 0U;
    while (start < len && mcp_is_ws((uint8_t)line[start])) {
        start++;
    }
    if (start == len) {
        return;
    }
    const char *req = line + start;
    size_t rlen = len - start;

    size_t id_s = 0U;
    size_t id_e = 0U;
    bool has_id = mcp_json_find_key(req, rlen, "id", &id_s, &id_e);
    g_mcp_id[0] = '\0';
    if (has_id) {
        size_t idlen = id_e - id_s;
        if (idlen + 1U > sizeof(g_mcp_id)) {
            idlen = sizeof(g_mcp_id) - 1U;
        }
        seed_memcpy_s(g_mcp_id, req + id_s, idlen);
        g_mcp_id[idlen] = '\0';
    }

    seed_buf_t resp;
    seed_buf_init(&resp, g_mcp_resp, sizeof(g_mcp_resp));

    size_t mlen = 0U;
    if (!mcp_json_get_str(req, rlen, "method", g_mcp_method, sizeof(g_mcp_method), &mlen)) {
        mcp_emit_error(&resp, has_id ? g_mcp_id : "null", -32600, "invalid JSON-RPC request");
        fputs(g_mcp_resp, stdout);
        fflush(stdout);
        return;
    }

    /* Notifications receive no response */
    if (!has_id || seed_streq(g_mcp_method, "notifications/initialized")) {
        return;
    }

    if (seed_streq(g_mcp_method, "initialize")) {
        mcp_emit_response_prefix(&resp, g_mcp_id);
        seed_buf_puts(&resp,
            ",\"result\":{\"protocolVersion\":\"2024-11-05\","
            "\"capabilities\":{\"tools\":{}},"
            "\"serverInfo\":{\"name\":\"seed-mcp\",\"version\":\"3.1.0\"}}}\n");
        fputs(g_mcp_resp, stdout);
        fflush(stdout);
        return;
    }

    if (seed_streq(g_mcp_method, "ping")) {
        mcp_emit_response_prefix(&resp, g_mcp_id);
        seed_buf_puts(&resp, ",\"result\":{}}\n");
        fputs(g_mcp_resp, stdout);
        fflush(stdout);
        return;
    }

    if (seed_streq(g_mcp_method, "tools/list")) {
        mcp_emit_tools_list(&resp, g_mcp_id);
        fputs(g_mcp_resp, stdout);
        fflush(stdout);
        return;
    }

    if (seed_streq(g_mcp_method, "tools/call")) {
        size_t ps = 0U;
        size_t pe = 0U;
        if (!mcp_json_find_key(req, rlen, "params", &ps, &pe)) {
            mcp_emit_error(&resp, g_mcp_id, -32602, "missing params");
            fputs(g_mcp_resp, stdout);
            fflush(stdout);
            return;
        }
        const char *params = req + ps;
        size_t plen = pe - ps;
        size_t tlen = 0U;
        if (!mcp_json_get_str(params, plen, "name", g_mcp_tool, sizeof(g_mcp_tool), &tlen)) {
            mcp_emit_error(&resp, g_mcp_id, -32602, "missing params.name");
            fputs(g_mcp_resp, stdout);
            fflush(stdout);
            return;
        }
        const char *args = "{}";
        size_t alen = 2U;
        size_t as = 0U;
        size_t ae = 0U;
        if (mcp_json_find_key(params, plen, "arguments", &as, &ae)) {
            args = params + as;
            alen = ae - as;
        }

        seed_buf_t txt;
        seed_buf_init(&txt, g_mcp_text, sizeof(g_mcp_text));
        bool is_err = false;
        bool known = true;

        if (seed_streq(g_mcp_tool, "seed_check")) {
            (void)mcp_tool_seed_check(args, alen, &txt, &is_err);
        } else if (seed_streq(g_mcp_tool, "seed_catalog")) {
            (void)mcp_tool_seed_catalog(args, alen, &txt, &is_err);
        } else if (seed_streq(g_mcp_tool, "seed_mdl")) {
            (void)mcp_tool_seed_mdl(args, alen, &txt, &is_err);
        } else if (seed_streq(g_mcp_tool, "seed_audit_lean")) {
            (void)mcp_tool_seed_audit_lean(args, alen, &txt, &is_err);
        } else if (seed_streq(g_mcp_tool, "seed_fmt")) {
            (void)mcp_tool_seed_fmt(args, alen, &txt, &is_err);
        } else if (seed_streq(g_mcp_tool, "seed_pkg_check")) {
            (void)mcp_tool_seed_pkg_check(args, alen, &txt, &is_err);
        } else if (seed_streq(g_mcp_tool, "seed_phase")) {
            (void)mcp_tool_seed_phase(args, alen, &txt, &is_err);
        } else if (seed_streq(g_mcp_tool, "seed_test")) {
            (void)mcp_tool_seed_test(args, alen, &txt, &is_err);
        } else if (seed_streq(g_mcp_tool, "seed_fix")) {
            (void)mcp_tool_seed_fix(args, alen, &txt, &is_err);
        } else if (seed_streq(g_mcp_tool, "seed_vcs_put")) {
            (void)mcp_tool_seed_vcs_put(args, alen, &txt, &is_err);
        } else if (seed_streq(g_mcp_tool, "seed_vcs_merge")) {
            (void)mcp_tool_seed_vcs_merge(args, alen, &txt, &is_err);
        } else if (seed_streq(g_mcp_tool, "seed_synth")) {
            (void)mcp_tool_seed_synth(args, alen, &txt, &is_err);
        } else if (seed_streq(g_mcp_tool, "seed_opt")) {
            (void)mcp_tool_seed_opt(args, alen, &txt, &is_err);
        } else if (seed_streq(g_mcp_tool, "seed_cegar_guard")) {
            (void)mcp_tool_seed_cegar_guard(args, alen, &txt, &is_err);
        } else if (seed_streq(g_mcp_tool, "seed_cegar_lean")) {
            (void)mcp_tool_seed_cegar_lean(args, alen, &txt, &is_err);
        } else {
            known = false;
        }

        if (!known) {
            mcp_emit_error(&resp, g_mcp_id, -32601, "unknown tool");
        } else {
            mcp_emit_response_prefix(&resp, g_mcp_id);
            seed_buf_puts(&resp, ",\"result\":{\"content\":[{\"type\":\"text\",\"text\":");
            mcp_buf_put_json_str(&resp, g_mcp_text, txt.len);
            seed_buf_puts(&resp, "}],\"isError\":");
            seed_buf_puts(&resp, is_err ? "true" : "false");
            seed_buf_puts(&resp, "}}\n");
        }
        fputs(g_mcp_resp, stdout);
        fflush(stdout);
        return;
    }

    mcp_emit_error(&resp, g_mcp_id, -32601, "method not found");
    fputs(g_mcp_resp, stdout);
    fflush(stdout);
}

int seed_mcp_cli_main(uint32_t argc, char **argv) {
    (void)argc;
    (void)argv;
    while (fgets(g_mcp_line, (int)sizeof(g_mcp_line), stdin) != NULL) {
        size_t len = seed_strlen(g_mcp_line);
        mcp_handle_line(g_mcp_line, len);
    }
    return 0;
}
