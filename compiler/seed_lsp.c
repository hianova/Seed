/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include <stdlib.h>

#include "seed_common.h"

/* ============================================================================
 * SEED_LSP — Pure-C17 Zero-Heap Language Server Protocol 3.17 (`seed lsp`)
 * ============================================================================
 * Framing: `Content-Length: <N>\r\n\r\n<json>` over stdin/stdout.
 * Methods:
 *   - initialize / initialized / shutdown / exit
 *   - textDocument/didOpen / didChange / didSave / didClose -> publishDiagnostics
 *   - textDocument/hover (fn signature, effects, magic, phase, betti1, abi; struct layout)
 *   - textDocument/documentSymbol (structs/cell64/fns/tests/props)
 *   - textDocument/formatting (canonical `seed_lens_emit_seed`)
 * ============================================================================ */

#define LSP_MAX_DOCS 8U
#define LSP_DOC_CAP  65536U
#define LSP_URI_CAP  512U

typedef struct {
    bool active;
    char uri[LSP_URI_CAP];
    size_t len;
    char text[LSP_DOC_CAP];
} lsp_doc_t;

static lsp_doc_t g_lsp_docs[LSP_MAX_DOCS];
static char g_lsp_in[SEED_MAX_SRC];
static char g_lsp_out[SEED_MAX_SRC];
static char g_lsp_fmt[SEED_MAX_SRC];
static char g_lsp_hover[4096];
static seed_unit_t g_lsp_unit;

static char lsp_tolower(char c) {
    return (c >= 'A' && c <= 'Z') ? (char)(c + 32) : c;
}

static bool lsp_starts_ci(const char *s, const char *prefix) {
    size_t i = 0U;
    while (prefix[i] != '\0') {
        if (s[i] == '\0' || lsp_tolower(s[i]) != lsp_tolower(prefix[i])) return false;
        i++;
    }
    return true;
}

static bool lsp_is_ws(char c) {
    return c == ' ' || c == '\t' || c == '\r' || c == '\n';
}

static bool lsp_is_ident_ch(uint8_t c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
           (c >= '0' && c <= '9') || c == '_';
}

static bool lsp_is_digit(char c) {
    return c >= '0' && c <= '9';
}

static int32_t lsp_hex_val(char c) {
    if (c >= '0' && c <= '9') return (int32_t)(c - '0');
    if (c >= 'a' && c <= 'f') return (int32_t)(c - 'a' + 10);
    if (c >= 'A' && c <= 'F') return (int32_t)(c - 'A' + 10);
    return -1;
}

static void lsp_json_put_escaped(seed_buf_t *b, const char *s) {
    static const char kHex[17] = "0123456789abcdef";
    seed_buf_putc(b, '"');
    for (size_t i = 0U; s && s[i] != '\0'; ++i) {
        uint8_t c = (uint8_t)s[i];
        if (c == '"') seed_buf_puts(b, "\\\"");
        else if (c == '\\') seed_buf_puts(b, "\\\\");
        else if (c == '\n') seed_buf_puts(b, "\\n");
        else if (c == '\r') seed_buf_puts(b, "\\r");
        else if (c == '\t') seed_buf_puts(b, "\\t");
        else if (c < 0x20U) {
            seed_buf_puts(b, "\\u00");
            seed_buf_putc(b, kHex[(c >> 4U) & 0xFU]);
            seed_buf_putc(b, kHex[c & 0xFU]);
        } else {
            seed_buf_putc(b, (char)c);
        }
    }
    seed_buf_putc(b, '"');
}

static void lsp_send_raw(const char *json, size_t len) {
    fprintf(stdout, "Content-Length: %zu\r\n\r\n", len);
    if (len > 0U) {
        (void)fwrite(json, 1U, len, stdout);
    }
    (void)fflush(stdout);
}

/* Read one Content-Length framed JSON message from stdin. */
static bool lsp_read_msg(char *buf, size_t cap, size_t *out_len) {
    size_t content_len = 0U;
    bool got_len = false;
    char line[512];
    for (;;) {
        if (!fgets(line, (int)sizeof(line), stdin)) {
            return false;
        }
        if (line[0] == '\r' || line[0] == '\n' || line[0] == '\0') {
            break;
        }
        if (lsp_starts_ci(line, "Content-Length:")) {
            const char *p = line + 15U;
            while (*p == ' ' || *p == '\t') p++;
            size_t v = 0U;
            while (lsp_is_digit(*p)) {
                v = v * 10U + (size_t)(*p - '0');
                p++;
            }
            content_len = v;
            got_len = true;
        }
    }
    if (!got_len || content_len == 0U || content_len >= cap) {
        return false;
    }
    size_t got = 0U;
    while (got < content_len) {
        size_t r = fread(buf + got, 1U, content_len - got, stdin);
        if (r == 0U) return false;
        got += r;
    }
    buf[got] = '\0';
    *out_len = got;
    return true;
}

/* Find `"<key>":` anywhere after `start` (respecting JSON strings). */
static const char *lsp_json_find_key(const char *json, const char *key, bool skip_nested) {
    size_t klen = seed_strlen(key);
    const char *p = json;
    uint32_t depth = 0U;
    while (*p != '\0') {
        if (*p == '{' || *p == '[') {
            depth++;
            p++;
            continue;
        }
        if (*p == '}' || *p == ']') {
            if (depth > 0U) depth--;
            p++;
            continue;
        }
        if (*p == '"') {
            const char *ks = p + 1U;
            p++;
            while (*p != '\0' && *p != '"') {
                if (*p == '\\' && *(p + 1U) != '\0') p += 2U;
                else p++;
            }
            size_t slen = (size_t)(p - ks);
            if (*p == '"') p++;
            if ((!skip_nested || depth <= 1U) && slen == klen) {
                bool eq = true;
                for (size_t i = 0U; i < klen; ++i) {
                    if (ks[i] != key[i]) {
                        eq = false;
                        break;
                    }
                }
                if (eq) {
                    while (lsp_is_ws(*p)) p++;
                    if (*p == ':') {
                        p++;
                        while (lsp_is_ws(*p)) p++;
                        return p;
                    }
                }
            }
            continue;
        }
        p++;
    }
    return NULL;
}

static bool lsp_json_read_string(const char *p, char *out, size_t cap, size_t *out_len) {
    if (!p || *p != '"' || cap == 0U) return false;
    p++;
    size_t n = 0U;
    while (*p != '\0' && *p != '"') {
        uint8_t ch = 0U;
        if (*p == '\\' && *(p + 1U) != '\0') {
            p++;
            if (*p == '"') ch = '"';
            else if (*p == '\\') ch = '\\';
            else if (*p == '/') ch = '/';
            else if (*p == 'n') ch = '\n';
            else if (*p == 'r') ch = '\r';
            else if (*p == 't') ch = '\t';
            else if (*p == 'u' && *(p + 1U) && *(p + 2U) && *(p + 3U) && *(p + 4U)) {
                int32_t h0 = lsp_hex_val(p[1]), h1 = lsp_hex_val(p[2]);
                int32_t h2 = lsp_hex_val(p[3]), h3 = lsp_hex_val(p[4]);
                if (h0 >= 0 && h1 >= 0 && h2 >= 0 && h3 >= 0) {
                    uint32_t cp = ((uint32_t)h0 << 12U) | ((uint32_t)h1 << 8U) |
                                  ((uint32_t)h2 << 4U) | (uint32_t)h3;
                    ch = (cp < 0x80U) ? (uint8_t)cp : (uint8_t)'?';
                    p += 4U;
                } else {
                    ch = (uint8_t)'?';
                }
            } else {
                ch = (uint8_t)*p;
            }
            p++;
        } else {
            ch = (uint8_t)*p++;
        }
        if (n + 1U < cap) {
            out[n++] = (char)ch;
        }
    }
    out[n] = '\0';
    if (out_len) *out_len = n;
    return (*p == '"');
}

static bool lsp_json_read_id(const char *json, char *out, size_t cap) {
    const char *p = lsp_json_find_key(json, "id", true);
    if (!p || cap < 4U) return false;
    size_t n = 0U;
    if (*p == '"') {
        out[n++] = *p++;
        while (*p != '\0' && *p != '"' && n + 2U < cap) {
            if (*p == '\\' && *(p + 1U) != '\0' && n + 3U < cap) {
                out[n++] = *p++;
            }
            out[n++] = *p++;
        }
        if (*p == '"') out[n++] = *p;
    } else {
        while ((*p == '-' || lsp_is_digit(*p)) && n + 1U < cap) {
            out[n++] = *p++;
        }
    }
    out[n] = '\0';
    return n > 0U;
}

static bool lsp_json_read_u32(const char *p, uint32_t *out) {
    if (!p || !lsp_is_digit(*p)) return false;
    uint32_t v = 0U;
    while (lsp_is_digit(*p)) {
        v = v * 10U + (uint32_t)(*p - '0');
        p++;
    }
    *out = v;
    return true;
}

static lsp_doc_t *lsp_find_doc(const char *uri, bool create) {
    int32_t free_idx = -1;
    for (uint32_t i = 0U; i < LSP_MAX_DOCS; ++i) {
        if (g_lsp_docs[i].active && seed_streq(g_lsp_docs[i].uri, uri)) {
            return &g_lsp_docs[i];
        }
        if (!g_lsp_docs[i].active && free_idx < 0) free_idx = (int32_t)i;
    }
    if (!create) return NULL;
    uint32_t idx = (free_idx >= 0) ? (uint32_t)free_idx : 0U;
    g_lsp_docs[idx].active = true;
    seed_strcpy_s(g_lsp_docs[idx].uri, sizeof(g_lsp_docs[idx].uri), uri);
    g_lsp_docs[idx].len = 0U;
    g_lsp_docs[idx].text[0] = '\0';
    return &g_lsp_docs[idx];
}

static void lsp_analyze_doc(const lsp_doc_t *doc) {
    if (!doc) return;
    if (seed_parse_source(&g_lsp_unit, doc->text, doc->len) && g_lsp_unit.diag_count == 0U) {
        (void)seed_air_check_and_erase(&g_lsp_unit);
    }
}

static void lsp_publish_diags(const char *uri, const seed_unit_t *u, bool empty) {
    seed_buf_t b;
    seed_buf_init(&b, g_lsp_out, sizeof(g_lsp_out));
    seed_buf_puts(&b, "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/publishDiagnostics\",\"params\":{\"uri\":");
    lsp_json_put_escaped(&b, uri);
    seed_buf_puts(&b, ",\"diagnostics\":[");
    if (!empty && u) {
        for (uint32_t i = 0U; i < u->diag_count; ++i) {
            const seed_diag_t *d = &u->diags[i];
            uint32_t ln = (d->line > 0U) ? (d->line - 1U) : 0U;
            if (i > 0U) seed_buf_putc(&b, ',');
            seed_buf_puts(&b, "{\"range\":{\"start\":{\"line\":");
            seed_buf_put_u64(&b, (uint64_t)ln);
            seed_buf_puts(&b, ",\"character\":0},\"end\":{\"line\":");
            seed_buf_put_u64(&b, (uint64_t)ln);
            seed_buf_puts(&b, ",\"character\":80}},\"severity\":1,\"code\":\"E");
            if (d->code < 1000U) seed_buf_putc(&b, '0');
            if (d->code < 100U) seed_buf_putc(&b, '0');
            if (d->code < 10U) seed_buf_putc(&b, '0');
            seed_buf_put_u64(&b, (uint64_t)d->code);
            seed_buf_puts(&b, "\",\"source\":\"seed\",\"message\":");
            char msg[320];
            seed_buf_t mb;
            seed_buf_init(&mb, msg, sizeof(msg));
            seed_buf_puts(&mb, d->subject);
            seed_buf_puts(&mb, ": ");
            seed_buf_puts(&mb, d->msg);
            seed_buf_puts(&mb, " | fix: ");
            seed_buf_puts(&mb, d->fix);
            lsp_json_put_escaped(&b, msg);
            seed_buf_putc(&b, '}');
        }
    }
    seed_buf_puts(&b, "]}}");
    if (!b.overflow) {
        lsp_send_raw(g_lsp_out, b.len);
    }
}

static bool lsp_ident_at(const char *src, size_t len, uint32_t target_line,
                         uint32_t target_col, char *out, size_t cap) {
    uint32_t ln = 0U;
    size_t i = 0U;
    while (i < len && ln < target_line) {
        if (src[i++] == '\n') ln++;
    }
    if (ln != target_line) return false;
    size_t line_start = i;
    size_t line_end = i;
    while (line_end < len && src[line_end] != '\n') line_end++;
    size_t pos = line_start + (size_t)target_col;
    if (pos >= line_end) {
        if (line_end > line_start) pos = line_end - 1U;
        else return false;
    }
    if (!lsp_is_ident_ch((uint8_t)src[pos])) {
        if (pos > line_start && lsp_is_ident_ch((uint8_t)src[pos - 1U])) pos--;
        else return false;
    }
    size_t st = pos;
    while (st > line_start && lsp_is_ident_ch((uint8_t)src[st - 1U])) st--;
    size_t en = pos;
    while (en < line_end && lsp_is_ident_ch((uint8_t)src[en])) en++;
    size_t n = en - st;
    if (n == 0U || cap == 0U) return false;
    if (n + 1U > cap) n = cap - 1U;
    seed_memcpy_s(out, src + st, n);
    out[n] = '\0';
    return true;
}

static const char *lsp_phase_name(uint8_t pc) {
    if (pc == 0U) return "LINEAR_POD";
    if (pc == 1U) return "TRANSITIONAL";
    return "NONLINEAR_NP";
}

static const char *lsp_intrinsic_doc(const char *name) {
    if (seed_streq(name, "ashr")) return "`ashr(x, k)` — arithmetic right shift (signed i64/Scaled, UB-free)";
    if (seed_streq(name, "sym_shr")) return "`sym_shr(x, k)` — symmetric round-half-away right shift";
    if (seed_streq(name, "mul_shr")) return "`mul_shr(a, b, k)` — 64×64→128 signed multiply then shift right by `k`";
    if (seed_streq(name, "clz")) return "`clz(x)` — count leading zeros (`clz(0) == 64`, Entropy/CT)";
    if (seed_streq(name, "ctz")) return "`ctz(x)` — count trailing zeros (`ctz(0) == 64`)";
    if (seed_streq(name, "popcnt")) return "`popcnt(x)` — branchless population count";
    if (seed_streq(name, "rotl")) return "`rotl(x, k)` — 64-bit rotate left";
    if (seed_streq(name, "rotr")) return "`rotr(x, k)` — 64-bit rotate right";
    if (seed_streq(name, "mux")) return "`mux(cond, val)` — constant-time mask (`cond ? val : 0`)";
    if (seed_streq(name, "select")) return "`select(cond, a, b)` — constant-time branchless select";
    if (seed_streq(name, "slice_len")) return "`slice_len(s)` — element count of `Slice<T>`";
    if (seed_streq(name, "subslice")) return "`subslice(s, off, len)` — bounds-clamped zero-copy view";
    if (seed_streq(name, "slice_of")) return "`slice_of(arena, len)` — stack-arena slice view";
    if (seed_streq(name, "slice_copy")) return "`slice_copy(dst, doff, src, soff, len)` — clamped copy";
    if (seed_streq(name, "slice_load_u32_le")) return "`slice_load_u32_le(s, off)` — bounds-checked LE u32 load";
    if (seed_streq(name, "slice_load_u64_le")) return "`slice_load_u64_le(s, off)` — bounds-checked LE u64 load";
    if (seed_streq(name, "slice_store_u32_le")) return "`slice_store_u32_le(dst, off, v)` — bounds-checked LE u32 store";
    if (seed_streq(name, "slice_store_u64_le")) return "`slice_store_u64_le(dst, off, v)` — bounds-checked LE u64 store";
    if (seed_streq(name, "pack_u64")) return "`pack_u64(\"...\")` — compile-time <=8B LE u64 constant";
    if (seed_streq(name, "host_workspace")) return "`host_workspace() -> mut Slice<u8>` — 4 MiB static RW BSS workspace (HostIO)";
    if (seed_streq(name, "assert_eq")) return "`assert_eq(lhs, rhs)` — KAT assertion (auto-projected to Lean 4 `theorem`)";
    return NULL;
}

static void lsp_send_result(const char *id, const char *result_json) {
    seed_buf_t b;
    seed_buf_init(&b, g_lsp_out, sizeof(g_lsp_out));
    seed_buf_puts(&b, "{\"jsonrpc\":\"2.0\",\"id\":");
    seed_buf_puts(&b, id);
    seed_buf_puts(&b, ",\"result\":");
    seed_buf_puts(&b, result_json);
    seed_buf_putc(&b, '}');
    if (!b.overflow) lsp_send_raw(g_lsp_out, b.len);
}

static void lsp_handle_hover(const char *id, const char *json) {
    char uri[LSP_URI_CAP];
    const char *up = lsp_json_find_key(json, "uri", false);
    if (!up || !lsp_json_read_string(up, uri, sizeof(uri), NULL)) {
        lsp_send_result(id, "null");
        return;
    }
    const lsp_doc_t *doc = lsp_find_doc(uri, false);
    const char *pp = lsp_json_find_key(json, "position", false);
    uint32_t ln = 0U, col = 0U;
    if (!doc || !pp) {
        lsp_send_result(id, "null");
        return;
    }
    const char *lp = lsp_json_find_key(pp, "line", true);
    const char *cp = lsp_json_find_key(pp, "character", true);
    if (!lsp_json_read_u32(lp, &ln) || !lsp_json_read_u32(cp, &col)) {
        lsp_send_result(id, "null");
        return;
    }
    char ident[SEED_MAX_IDENT];
    if (!lsp_ident_at(doc->text, doc->len, ln, col, ident, sizeof(ident))) {
        lsp_send_result(id, "null");
        return;
    }
    lsp_analyze_doc(doc);

    seed_buf_t hb;
    seed_buf_init(&hb, g_lsp_hover, sizeof(g_lsp_hover));
    bool found = false;

    for (uint32_t fi = 0U; fi < g_lsp_unit.fn_count && !found; ++fi) {
        const seed_fn_decl_t *fn = &g_lsp_unit.fns[fi];
        if (fn->is_test || fn->is_prop) continue;
        char fname[SEED_MAX_IDENT];
        seed_sym_read(&g_lsp_unit, fn->name_sym, fname, sizeof(fname));
        if (!seed_streq(fname, ident)) continue;
        found = true;
        seed_buf_puts(&hb, "```seed\n");
        seed_buf_puts(&hb, fn->is_pub ? "pub fn " : "priv fn ");
        seed_buf_puts(&hb, fname);
        seed_buf_putc(&hb, '(');
        for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
            if (pi > 0U) seed_buf_puts(&hb, ", ");
            char pn[SEED_MAX_IDENT];
            seed_sym_read(&g_lsp_unit, fn->params[pi].name_sym, pn, sizeof(pn));
            if (fn->params[pi].is_mut) seed_buf_puts(&hb, "mut ");
            seed_buf_puts(&hb, pn);
        }
        seed_buf_puts(&hb, ")\n```\n");
        seed_buf_puts(&hb, "phase: `");
        seed_buf_puts(&hb, lsp_phase_name(fn->phase_class));
        seed_buf_puts(&hb, "` | magic: `");
        seed_buf_put_u64(&hb, (uint64_t)fn->magic_used);
        seed_buf_putc(&hb, '/');
        seed_buf_put_u64(&hb, (uint64_t)fn->magic_cap);
        seed_buf_puts(&hb, "` | betti1: `");
        seed_buf_put_u64(&hb, (uint64_t)fn->betti1);
        seed_buf_puts(&hb, "` | eff: `");
        seed_buf_put_hex64(&hb, (uint64_t)fn->effect_mask);
        if ((fn->effect_mask & SEED_EFF_ERASE) != 0U) {
            seed_buf_puts(&hb, "` | erase: `");
            seed_buf_put_u64(&hb, (uint64_t)fn->erase_used);
            seed_buf_putc(&hb, '/');
            seed_buf_put_u64(&hb, (uint64_t)fn->erase_cap);
        }
        if ((fn->effect_mask & SEED_EFF_SCALE) != 0U) {
            seed_buf_puts(&hb, "` | scale: `");
            seed_buf_put_u64(&hb, (uint64_t)fn->scale_depth_max);
            seed_buf_puts(&hb, " leaves=");
            seed_buf_put_u64(&hb, (uint64_t)fn->holo_leaves);
        }
        seed_buf_puts(&hb, "` | abi: `");
        seed_buf_put_hex64(&hb, fn->abi_hash);
        seed_buf_putc(&hb, '`');
    }

    for (uint32_t ti = 0U; ti < g_lsp_unit.type_count && !found; ++ti) {
        const seed_type_decl_t *td = &g_lsp_unit.types[ti];
        char tn[SEED_MAX_IDENT];
        seed_sym_read(&g_lsp_unit, td->name_sym, tn, sizeof(tn));
        if (!seed_streq(tn, ident)) continue;
        found = true;
        seed_buf_puts(&hb, "```seed\n");
        seed_buf_puts(&hb, td->is_cell64 ? "cell64 " : (td->is_alias ? "type " : "struct "));
        seed_buf_puts(&hb, tn);
        seed_buf_puts(&hb, "  // ");
        seed_buf_put_u64(&hb, (uint64_t)td->byte_size);
        seed_buf_puts(&hb, " bytes\n");
        for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
            char fn[SEED_MAX_IDENT];
            seed_sym_read(&g_lsp_unit, td->fields[fi].name_sym, fn, sizeof(fn));
            seed_buf_puts(&hb, "  ");
            seed_buf_puts( &hb, fn);
            seed_buf_puts(&hb, " @+");
            seed_buf_put_u64(&hb, (uint64_t)td->fields[fi].byte_offset);
            seed_buf_puts(&hb, " (");
            seed_buf_put_u64(&hb, (uint64_t)td->fields[fi].byte_size);
            seed_buf_puts(&hb, "B)\n");
        }
        seed_buf_puts(&hb, "```");
    }

    if (!found) {
        const char *idoc = lsp_intrinsic_doc(ident);
        if (idoc) {
            seed_buf_puts(&hb, idoc);
            found = true;
        }
    }

    if (!found) {
        lsp_send_result(id, "null");
        return;
    }

    seed_buf_t b;
    seed_buf_init(&b, g_lsp_out, sizeof(g_lsp_out));
    seed_buf_puts(&b, "{\"jsonrpc\":\"2.0\",\"id\":");
    seed_buf_puts(&b, id);
    seed_buf_puts(&b, ",\"result\":{\"contents\":{\"kind\":\"markdown\",\"value\":");
    lsp_json_put_escaped(&b, g_lsp_hover);
    seed_buf_puts(&b, "}}}");
    if (!b.overflow) lsp_send_raw(g_lsp_out, b.len);
}

static void lsp_handle_symbols(const char *id, const char *json) {
    char uri[LSP_URI_CAP];
    const char *up = lsp_json_find_key(json, "uri", false);
    if (!up || !lsp_json_read_string(up, uri, sizeof(uri), NULL)) {
        lsp_send_result(id, "[]");
        return;
    }
    const lsp_doc_t *doc = lsp_find_doc(uri, false);
    if (!doc) {
        lsp_send_result(id, "[]");
        return;
    }
    lsp_analyze_doc(doc);

    seed_buf_t b;
    seed_buf_init(&b, g_lsp_out, sizeof(g_lsp_out));
    seed_buf_puts(&b, "{\"jsonrpc\":\"2.0\",\"id\":");
    seed_buf_puts(&b, id);
    seed_buf_puts(&b, ",\"result\":[");
    uint32_t emitted = 0U;

    for (uint32_t ti = 0U; ti < g_lsp_unit.type_count; ++ti) {
        const seed_type_decl_t *td = &g_lsp_unit.types[ti];
        char tn[SEED_MAX_IDENT];
        seed_sym_read(&g_lsp_unit, td->name_sym, tn, sizeof(tn));
        if (tn[0] == '\0') continue;
        uint32_t ln = (td->line > 0U) ? (td->line - 1U) : 0U;
        if (emitted > 0U) seed_buf_putc(&b, ',');
        seed_buf_puts(&b, "{\"name\":");
        lsp_json_put_escaped(&b, tn);
        seed_buf_puts(&b, ",\"kind\":23,\"range\":{\"start\":{\"line\":");
        seed_buf_put_u64(&b, (uint64_t)ln);
        seed_buf_puts(&b, ",\"character\":0},\"end\":{\"line\":");
        seed_buf_put_u64(&b, (uint64_t)ln);
        seed_buf_puts(&b, ",\"character\":40}},\"selectionRange\":{\"start\":{\"line\":");
        seed_buf_put_u64(&b, (uint64_t)ln);
        seed_buf_puts(&b, ",\"character\":0},\"end\":{\"line\":");
        seed_buf_put_u64(&b, (uint64_t)ln);
        seed_buf_puts(&b, ",\"character\":40}}}");
        emitted++;
    }

    for (uint32_t fi = 0U; fi < g_lsp_unit.fn_count; ++fi) {
        const seed_fn_decl_t *fn = &g_lsp_unit.fns[fi];
        char fname[SEED_MAX_IDENT];
        seed_sym_read(&g_lsp_unit, fn->is_test || fn->is_prop ? fn->recv_sym : fn->name_sym,
                      fname, sizeof(fname));
        if (fname[0] == '\0') continue;
        uint32_t ln = (fn->line > 0U) ? (fn->line - 1U) : 0U;
        if (emitted > 0U) seed_buf_putc(&b, ',');
        seed_buf_puts(&b, "{\"name\":");
        lsp_json_put_escaped(&b, fname);
        seed_buf_puts(&b, ",\"kind\":12,\"range\":{\"start\":{\"line\":");
        seed_buf_put_u64(&b, (uint64_t)ln);
        seed_buf_puts(&b, ",\"character\":0},\"end\":{\"line\":");
        seed_buf_put_u64(&b, (uint64_t)ln);
        seed_buf_puts(&b, ",\"character\":40}},\"selectionRange\":{\"start\":{\"line\":");
        seed_buf_put_u64(&b, (uint64_t)ln);
        seed_buf_puts(&b, ",\"character\":0},\"end\":{\"line\":");
        seed_buf_put_u64(&b, (uint64_t)ln);
        seed_buf_puts(&b, ",\"character\":40}}}");
        emitted++;
    }

    seed_buf_puts(&b, "]}");
    if (!b.overflow) lsp_send_raw(g_lsp_out, b.len);
}

static void lsp_handle_formatting(const char *id, const char *json) {
    char uri[LSP_URI_CAP];
    const char *up = lsp_json_find_key(json, "uri", false);
    if (!up || !lsp_json_read_string(up, uri, sizeof(uri), NULL)) {
        lsp_send_result(id, "[]");
        return;
    }
    const lsp_doc_t *doc = lsp_find_doc(uri, false);
    if (!doc) {
        lsp_send_result(id, "[]");
        return;
    }
    lsp_analyze_doc(doc);
    if (g_lsp_unit.diag_count != 0U) {
        lsp_send_result(id, "[]");
        return;
    }
    seed_buf_t fb;
    seed_buf_init(&fb, g_lsp_fmt, sizeof(g_lsp_fmt));
    if (!seed_lens_emit_seed(&g_lsp_unit, &fb) || fb.overflow) {
        lsp_send_result(id, "[]");
        return;
    }
    uint32_t lines = 1U;
    for (size_t i = 0U; i < doc->len; ++i) {
        if (doc->text[i] == '\n') lines++;
    }
    seed_buf_t b;
    seed_buf_init(&b, g_lsp_out, sizeof(g_lsp_out));
    seed_buf_puts(&b, "{\"jsonrpc\":\"2.0\",\"id\":");
    seed_buf_puts(&b, id);
    seed_buf_puts(&b, ",\"result\":[{\"range\":{\"start\":{\"line\":0,\"character\":0},\"end\":{\"line\":");
    seed_buf_put_u64(&b, (uint64_t)(lines + 1U));
    seed_buf_puts(&b, ",\"character\":0}},\"newText\":");
    lsp_json_put_escaped(&b, g_lsp_fmt);
    seed_buf_puts(&b, "}]}");
    if (!b.overflow) lsp_send_raw(g_lsp_out, b.len);
}

int seed_lsp_cli_main(uint32_t argc, char **argv) {
    (void)argc;
    (void)argv;
    seed_memset_s(g_lsp_docs, 0U, sizeof(g_lsp_docs));
    bool shutdown_requested = false;

    for (;;) {
        size_t mlen = 0U;
        if (!lsp_read_msg(g_lsp_in, sizeof(g_lsp_in), &mlen)) {
            return shutdown_requested ? 0 : 0;
        }
        char method[96];
        method[0] = '\0';
        const char *mp = lsp_json_find_key(g_lsp_in, "method", true);
        if (mp) (void)lsp_json_read_string(mp, method, sizeof(method), NULL);

        char id[64];
        bool has_id = lsp_json_read_id(g_lsp_in, id, sizeof(id));

        if (seed_streq(method, "initialize") && has_id) {
            lsp_send_result(
                id,
                "{\"capabilities\":{\"textDocumentSync\":1,\"hoverProvider\":true,"
                "\"documentSymbolProvider\":true,\"documentFormattingProvider\":true},"
                "\"serverInfo\":{\"name\":\"seed-lsp\",\"version\":\"2.1.0\"}}");
        } else if (seed_streq(method, "initialized")) {
            /* notification */
        } else if (seed_streq(method, "shutdown") && has_id) {
            shutdown_requested = true;
            lsp_send_result(id, "null");
        } else if (seed_streq(method, "exit")) {
            return shutdown_requested ? 0 : 1;
        } else if (seed_streq(method, "textDocument/didOpen") ||
                   seed_streq(method, "textDocument/didChange") ||
                   seed_streq(method, "textDocument/didSave")) {
            char uri[LSP_URI_CAP];
            const char *up = lsp_json_find_key(g_lsp_in, "uri", false);
            if (up && lsp_json_read_string(up, uri, sizeof(uri), NULL)) {
                lsp_doc_t *doc = lsp_find_doc(uri, true);
                const char *tp = lsp_json_find_key(g_lsp_in, "text", false);
                if (tp && *tp == '"') {
                    (void)lsp_json_read_string(tp, doc->text, sizeof(doc->text), &doc->len);
                }
                lsp_analyze_doc(doc);
                lsp_publish_diags(uri, &g_lsp_unit, false);
            }
        } else if (seed_streq(method, "textDocument/didClose")) {
            char uri[LSP_URI_CAP];
            const char *up = lsp_json_find_key(g_lsp_in, "uri", false);
            if (up && lsp_json_read_string(up, uri, sizeof(uri), NULL)) {
                lsp_doc_t *doc = lsp_find_doc(uri, false);
                if (doc) doc->active = false;
                lsp_publish_diags(uri, NULL, true);
            }
        } else if (seed_streq(method, "textDocument/hover") && has_id) {
            lsp_handle_hover(id, g_lsp_in);
        } else if (seed_streq(method, "textDocument/documentSymbol") && has_id) {
            lsp_handle_symbols(id, g_lsp_in);
        } else if (seed_streq(method, "textDocument/formatting") && has_id) {
            lsp_handle_formatting(id, g_lsp_in);
        } else if (has_id) {
            lsp_send_result(id, "null");
        }
    }
}
