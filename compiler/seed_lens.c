/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include <stdlib.h>
#include "seed_common.h"

/* ============================================================================
 * SEED_LENS — Thin Bidirectional `.seed <-> SDAG` Lens (Zero Heap, NSW-Clean)
 * ============================================================================
 * Parses the small LL(1) Seed v0.1 grammar (22 reserved keywords) straight into
 * three-fiber SDAG (De Bruijn Skeleton + Slot + SymTable) and immediately
 * rejects prohibited constructs (`/` division, `NULL`, raw `f32`/`f64`,
 * unbounded `while`/`for`/`loop`, `dyn`, `trait`, `'a` lifetimes, macros).
 * ============================================================================ */

typedef enum {
    TK_EOF = 0,
    TK_IDENT,
    TK_INT,
    TK_STR,
    TK_LBRACE,
    TK_RBRACE,
    TK_LPAREN,
    TK_RPAREN,
    TK_LBRACK,
    TK_RBRACK,
    TK_LANGLE,
    TK_RANGLE,
    TK_COLON,
    TK_SEMI,
    TK_COMMA,
    TK_DOT,
    TK_EQ,
    TK_EQEQ,
    TK_NEQ,
    TK_LE,
    TK_GE,
    TK_SHL,
    TK_SHR,
    TK_ARROW,
    TK_FATARROW,
    TK_PLUS,
    TK_MINUS,
    TK_STAR,
    TK_AMP,
    TK_PIPE,
    TK_CARET,
    TK_BANG,
    TK_TILDE,
    TK_ANDAND,
    TK_OROR,
    TK_SAT_ADD,
    TK_SAT_SUB,
    TK_WRAP_ADD,
    TK_WRAP_SUB,
    TK_WRAP_MUL
} seed_tok_kind_t;

typedef struct {
    uint8_t kind;
    uint8_t pad0;
    uint16_t len;
    uint32_t off;
    uint32_t line;
    uint32_t pad1;
} seed_tok_t;

typedef struct {
    const char *src;
    size_t src_len;
    seed_unit_t *u;
    uint32_t tok_count;
    uint32_t pos;
    uint32_t cur_fn_idx;
    uint32_t local_count;
    char locals[64][SEED_MAX_IDENT];
    uint8_t local_secret[64];
    uint8_t local_uniform[64];
    uint8_t local_lane[64];
    uint8_t local_is_mut[64];
    uint32_t local_slot[64];
    uint32_t local_type_idx[64];
    bool no_struct_lit;
    seed_tok_t toks[SEED_MAX_TOKS];
} seed_parser_t;

static seed_parser_t g_parser;

static bool is_alpha(char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
}
static bool is_digit(char c) { return c >= '0' && c <= '9'; }
static bool is_hex(char c) {
    return is_digit(c) || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F');
}
static bool is_alnum(char c) { return is_alpha(c) || is_digit(c); }

static bool tok_eq(const seed_parser_t *p, const seed_tok_t *t, const char *s) {
    size_t slen = seed_strlen(s);
    if ((size_t)t->len != slen) {
        return false;
    }
    for (size_t i = 0U; i < slen; ++i) {
        if (p->src[t->off + i] != s[i]) {
            return false;
        }
    }
    return true;
}

static void tok_copy(const seed_parser_t *p, const seed_tok_t *t, char *dst, size_t cap) {
    size_t n = (size_t)t->len;
    if (n + 1U > cap) {
        n = cap - 1U;
    }
    for (size_t i = 0U; i < n; ++i) {
        dst[i] = p->src[t->off + i];
    }
    dst[n] = '\0';
}

static bool parse_u64_tok(const seed_parser_t *p, const seed_tok_t *t, uint64_t *out) {
    uint64_t v = UINT64_C(0);
    size_t i = 0U;
    if (t->len >= 2U && p->src[t->off] == '0' &&
        (p->src[t->off + 1U] == 'x' || p->src[t->off + 1U] == 'X')) {
        i = 2U;
        while (i < (size_t)t->len) {
            char c = p->src[t->off + i++];
            if (c == '_') {
                continue;
            }
            uint64_t d = 0U;
            if (c >= '0' && c <= '9') {
                d = (uint64_t)(c - '0');
            } else if (c >= 'a' && c <= 'f') {
                d = (uint64_t)(10 + (c - 'a'));
            } else if (c >= 'A' && c <= 'F') {
                d = (uint64_t)(10 + (c - 'A'));
            }
            v = (v << 4U) | d;
        }
    } else {
        while (i < (size_t)t->len) {
            char c = p->src[t->off + i++];
            if (c == '_') {
                continue;
            }
            v = (v * UINT64_C(10)) + (uint64_t)(c - '0');
        }
    }
    *out = v;
    return true;
}

static bool push_tok(seed_parser_t *p, seed_tok_kind_t k, size_t off, size_t len, uint32_t line) {
    if (p->tok_count >= SEED_MAX_TOKS) {
        seed_add_diag_once(p->u, 603U, line, "cap", "tok cap exceeded", "split module");
        return false;
    }
    seed_tok_t *t = &p->toks[p->tok_count++];
    t->kind = (uint8_t)k;
    t->pad0 = 0U;
    t->len = (uint16_t)(len > 65535U ? 65535U : len);
    t->off = (uint32_t)off;
    t->line = line;
    t->pad1 = 0U;
    return true;
}

static bool seed_lex(seed_parser_t *p) {
    size_t i = 0U;
    uint32_t line = 1U;
    while (i < p->src_len) {
        char c = p->src[i];
        if (c == ' ' || c == '\t' || c == '\r') {
            i++;
            continue;
        }
        if (c == ';') {
            if (!push_tok(p, TK_SEMI, i, 1U, line)) return false;
            i++;
            continue;
        }
        if (c == '\n') {
            line++;
            i++;
            continue;
        }
        if (c == '/' && i + 1U < p->src_len && p->src[i + 1U] == '/') {
            while (i < p->src_len && p->src[i] != '\n') {
                i++;
            }
            continue;
        }
        if (c == '/') {
            seed_add_diag(p->u, 101U, line, "lexer", "banned '/' division",
                          "use Projective<W> or Dyadic shift");
            return false;
        }
        if (c == '\'') {
            seed_add_diag(p->u, 104U, line, "lexer", "banned lifetime/char quote",
                          "remove lifetime annotations");
            return false;
        }
        if (c == '#') {
            seed_add_diag(p->u, 104U, line, "lexer", "banned preprocessor/macro",
                          "use pure SDAG functions");
            return false;
        }
        if (c == '"') {
            size_t st = i++;
            while (i < p->src_len && p->src[i] != '"') {
                if (p->src[i] == '\\' && i + 1U < p->src_len) {
                    i += 2U;
                } else {
                    if (p->src[i] == '\n') {
                        line++;
                    }
                    i++;
                }
            }
            if (i < p->src_len) {
                i++;
            }
            if (!push_tok(p, TK_STR, st, i - st, line)) return false;
            continue;
        }
        if (is_digit(c)) {
            size_t st = i;
            if (c == '0' && i + 1U < p->src_len &&
                (p->src[i + 1U] == 'x' || p->src[i + 1U] == 'X')) {
                i += 2U;
                while (i < p->src_len && (is_hex(p->src[i]) || p->src[i] == '_')) {
                    i++;
                }
            } else {
                while (i < p->src_len && (is_digit(p->src[i]) || p->src[i] == '_')) {
                    i++;
                }
                if (i < p->src_len && p->src[i] == '.' && i + 1U < p->src_len &&
                    is_digit(p->src[i + 1U])) {
                    seed_add_diag(p->u, 103U, line, "lexer", "banned float literal",
                                  "use Scaled<W,K> integer");
                    return false;
                }
            }
            if (!push_tok(p, TK_INT, st, i - st, line)) return false;
            continue;
        }
        if (is_alpha(c)) {
            size_t st = i;
            while (i < p->src_len && is_alnum(p->src[i])) {
                i++;
            }
            size_t len = i - st;
            /* Check word-level wrapping/saturating operators */
            if (len == 3U && i < p->src_len && p->src[st] == 's' && p->src[st + 1U] == 'a' &&
                p->src[st + 2U] == 't' && (p->src[i] == '+' || p->src[i] == '-')) {
                char op = p->src[i++];
                if (!push_tok(p, op == '+' ? TK_SAT_ADD : TK_SAT_SUB, st, 4U, line)) return false;
                continue;
            }
            if (len == 4U && i < p->src_len && p->src[st] == 'w' && p->src[st + 1U] == 'r' &&
                p->src[st + 2U] == 'a' && p->src[st + 3U] == 'p' &&
                (p->src[i] == '+' || p->src[i] == '-' || p->src[i] == '*')) {
                char op = p->src[i++];
                if (!push_tok(p, op == '+' ? TK_WRAP_ADD : (op == '-' ? TK_WRAP_SUB : TK_WRAP_MUL),
                              st, 5U, line)) {
                    return false;
                }
                continue;
            }
            if (!push_tok(p, TK_IDENT, st, len, line)) return false;
            continue;
        }
        char n = (i + 1U < p->src_len) ? p->src[i + 1U] : '\0';
        if (c == '=' && n == '=') { if (!push_tok(p, TK_EQEQ, i, 2U, line)) return false; i += 2U; continue; }
        if (c == '=' && n == '>') { if (!push_tok(p, TK_FATARROW, i, 2U, line)) return false; i += 2U; continue; }
        if (c == '!' && n == '=') { if (!push_tok(p, TK_NEQ, i, 2U, line)) return false; i += 2U; continue; }
        if (c == '<' && n == '=') { if (!push_tok(p, TK_LE, i, 2U, line)) return false; i += 2U; continue; }
        if (c == '>' && n == '=') { if (!push_tok(p, TK_GE, i, 2U, line)) return false; i += 2U; continue; }
        if (c == '<' && n == '<') { if (!push_tok(p, TK_SHL, i, 2U, line)) return false; i += 2U; continue; }
        if (c == '>' && n == '>') { if (!push_tok(p, TK_SHR, i, 2U, line)) return false; i += 2U; continue; }
        if (c == '-' && n == '>') { if (!push_tok(p, TK_ARROW, i, 2U, line)) return false; i += 2U; continue; }
        if (c == '&' && n == '&') { if (!push_tok(p, TK_ANDAND, i, 2U, line)) return false; i += 2U; continue; }
        if (c == '|' && n == '|') { if (!push_tok(p, TK_OROR, i, 2U, line)) return false; i += 2U; continue; }
        seed_tok_kind_t sk = TK_EOF;
        if (c == '{') sk = TK_LBRACE;
        else if (c == '}') sk = TK_RBRACE;
        else if (c == '(') sk = TK_LPAREN;
        else if (c == ')') sk = TK_RPAREN;
        else if (c == '[') sk = TK_LBRACK;
        else if (c == ']') sk = TK_RBRACK;
        else if (c == '<') sk = TK_LANGLE;
        else if (c == '>') sk = TK_RANGLE;
        else if (c == ':') sk = TK_COLON;
        else if (c == ',') sk = TK_COMMA;
        else if (c == '.') sk = TK_DOT;
        else if (c == '=') sk = TK_EQ;
        else if (c == '+') sk = TK_PLUS;
        else if (c == '-') sk = TK_MINUS;
        else if (c == '*') sk = TK_STAR;
        else if (c == '&') sk = TK_AMP;
        else if (c == '|') sk = TK_PIPE;
        else if (c == '^') sk = TK_CARET;
        else if (c == '!') sk = TK_BANG;
        else if (c == '~') sk = TK_TILDE;
        if (sk != TK_EOF) {
            if (!push_tok(p, sk, i, 1U, line)) return false;
            i++;
            continue;
        }
        seed_add_diag(p->u, 105U, line, "lexer", "unexpected char", "remove invalid token");
        return false;
    }
    return push_tok(p, TK_EOF, p->src_len, 0U, line);
}

static const seed_tok_t *peek(const seed_parser_t *p) {
    if (p->pos >= p->tok_count) {
        return &p->toks[p->tok_count > 0U ? p->tok_count - 1U : 0U];
    }
    return &p->toks[p->pos];
}

static const seed_tok_t *advance(seed_parser_t *p) {
    const seed_tok_t *t = peek(p);
    if (p->pos < p->tok_count) {
        p->pos++;
    }
    return t;
}

static bool match_tok(seed_parser_t *p, seed_tok_kind_t k) {
    if (peek(p)->kind == (uint8_t)k) {
        advance(p);
        return true;
    }
    return false;
}

static bool match_kw(seed_parser_t *p, const char *kw) {
    const seed_tok_t *t = peek(p);
    if (t->kind == (uint8_t)TK_IDENT && tok_eq(p, t, kw)) {
        advance(p);
        return true;
    }
    return false;
}

static bool check_banned_ident(seed_parser_t *p, const seed_tok_t *t) {
    if (tok_eq(p, t, "NULL") || tok_eq(p, t, "null") || tok_eq(p, t, "malloc") ||
        tok_eq(p, t, "calloc") || tok_eq(p, t, "free")) {
        seed_add_diag(p->u, 102U, t->line, "parser", "banned NULL/heap identifier",
                      "use value type or Option<T>");
        return true;
    }
    if (tok_eq(p, t, "f32") || tok_eq(p, t, "f64") || tok_eq(p, t, "float") ||
        tok_eq(p, t, "double")) {
        seed_add_diag(p->u, 103U, t->line, "parser", "banned float in L0/L1",
                      "use Scaled<W,K> or ext_f32");
        return true;
    }
    if (tok_eq(p, t, "while") || tok_eq(p, t, "for") || tok_eq(p, t, "loop")) {
        seed_add_diag(p->u, 601U, t->line, "parser", "unbounded loop banned",
                      "use step(N) with const fuel");
        return true;
    }
    if (tok_eq(p, t, "dyn") || tok_eq(p, t, "trait") || tok_eq(p, t, "anytype") ||
        tok_eq(p, t, "unsafe") || tok_eq(p, t, "throw") || tok_eq(p, t, "try")) {
        seed_add_diag(p->u, 104U, t->line, "parser", "banned keyword",
                      "use POD cut or fails [E]");
        return true;
    }
    return false;
}

static uint32_t parse_type_expr(seed_parser_t *p, uint8_t *out_ty, uint8_t *out_bw,
                                int16_t *out_scale, uint8_t *out_elem_ty, uint8_t *out_elem_bw,
                                uint32_t *out_aux, uint8_t *out_sec, uint8_t *out_uni,
                                uint8_t *out_lane) {
    *out_ty = (uint8_t)SEED_TY_I64;
    *out_bw = 64U;
    *out_scale = 0;
    *out_elem_ty = (uint8_t)SEED_TY_U8;
    *out_elem_bw = 8U;
    *out_aux = 0U;
    *out_sec = 0U;
    *out_uni = 0U;
    *out_lane = 0U;
    uint8_t basis_ring = 0U;
    uint16_t eff = 0U;

    const seed_tok_t *t = peek(p);
    if (t->kind != (uint8_t)TK_IDENT) {
        return seed_add_slot(p->u, *out_ty, *out_bw, 0, 0U, 0U, 0U, 0U);
    }
    if (check_banned_ident(p, t)) {
        advance(p);
        return 0U;
    }
    char name[SEED_MAX_IDENT];
    tok_copy(p, t, name, sizeof(name));
    advance(p);

    if (seed_streq(name, "u8")) { *out_ty = SEED_TY_U8; *out_bw = 8U; }
    else if (seed_streq(name, "i8")) { *out_ty = SEED_TY_I8; *out_bw = 8U; }
    else if (seed_streq(name, "u16")) { *out_ty = SEED_TY_U16; *out_bw = 16U; }
    else if (seed_streq(name, "i16")) { *out_ty = SEED_TY_I16; *out_bw = 16U; }
    else if (seed_streq(name, "u32")) { *out_ty = SEED_TY_U32; *out_bw = 32U; }
    else if (seed_streq(name, "i32")) { *out_ty = SEED_TY_I32; *out_bw = 32U; }
    else if (seed_streq(name, "u64")) { *out_ty = SEED_TY_U64; *out_bw = 64U; }
    else if (seed_streq(name, "i64")) { *out_ty = SEED_TY_I64; *out_bw = 64U; }
    else if (seed_streq(name, "u128")) { *out_ty = SEED_TY_U128; *out_bw = 128U; }
    else if (seed_streq(name, "i128")) { *out_ty = SEED_TY_I128; *out_bw = 128U; }
    else if (seed_streq(name, "bool")) { *out_ty = SEED_TY_BOOL; *out_bw = 8U; }
    else if (seed_streq(name, "R4")) { *out_ty = SEED_TY_R4; *out_bw = 128U; }
    else if (seed_streq(name, "Interval64")) { *out_ty = SEED_TY_INTERVAL64; *out_bw = 128U; }
    else if (seed_streq(name, "ext_f32")) { *out_ty = SEED_TY_EXT_F32; *out_bw = 32U; eff |= SEED_EFF_HOST_IO; }
    else if (seed_streq(name, "ext_f64")) { *out_ty = SEED_TY_EXT_F64; *out_bw = 64U; eff |= SEED_EFF_HOST_IO; }
    else if (seed_streq(name, "Scaled")) { *out_ty = SEED_TY_SCALED; *out_bw = 64U; }
    else if (seed_streq(name, "Period")) { *out_ty = SEED_TY_PERIOD; *out_bw = 64U; }
    else if (seed_streq(name, "GaugeConst")) { *out_ty = SEED_TY_GAUGE; *out_bw = 64U; }
    else if (seed_streq(name, "Projective")) { *out_ty = SEED_TY_PROJECTIVE; *out_bw = 64U; }
    else if (seed_streq(name, "Dyadic")) { *out_ty = SEED_TY_DYADIC; *out_bw = 8U; }
    else if (seed_streq(name, "GroupBits")) { *out_ty = SEED_TY_GROUPBITS; *out_bw = 64U; }
    else if (seed_streq(name, "Superpos")) { *out_ty = SEED_TY_SUPERPOS; *out_bw = 64U; }
    else if (seed_streq(name, "Secret")) { *out_ty = SEED_TY_SECRET; *out_sec = 1U; eff |= SEED_EFF_SECRET; }
    else if (seed_streq(name, "Uniform")) { *out_ty = SEED_TY_UNIFORM; *out_bw = 8U; *out_uni = 1U; }
    else if (seed_streq(name, "Lane")) { *out_ty = SEED_TY_LANE; *out_bw = 8U; *out_lane = 1U; }
    else if (seed_streq(name, "Fin")) { *out_ty = SEED_TY_FIN; *out_bw = 32U; }
    else if (seed_streq(name, "Shift")) { *out_ty = SEED_TY_SHIFT; *out_bw = 32U; }
    else if (seed_streq(name, "Vector")) { *out_ty = SEED_TY_VECTOR; *out_bw = 8U; }
    else if (seed_streq(name, "Slice")) { *out_ty = SEED_TY_SLICE; *out_bw = 8U; *out_elem_ty = SEED_TY_U8; *out_elem_bw = 8U; }
    else if (seed_streq(name, "Arena")) { *out_ty = SEED_TY_ARENA; *out_bw = 8U; *out_elem_ty = SEED_TY_U8; *out_elem_bw = 8U; }
    else if (seed_streq(name, "Option")) { *out_ty = SEED_TY_OPTION; *out_bw = 64U; }
    else {
        *out_ty = SEED_TY_STRUCT;
        *out_aux = seed_sym_intern(p->u, name);
        for (uint32_t ti = 0U; ti < p->u->type_count; ++ti) {
            char tn[SEED_MAX_IDENT];
            seed_sym_read(p->u, p->u->types[ti].name_sym, tn, sizeof(tn));
            if (seed_streq(tn, name)) {
                if (p->u->types[ti].is_cell64) {
                    *out_ty = SEED_TY_CELL64;
                }
                *out_aux = ti;
                break;
            }
        }
    }

    if (match_tok(p, TK_LANGLE)) {
        uint32_t arg_idx = 0U;
        while (peek(p)->kind != (uint8_t)TK_RANGLE && peek(p)->kind != (uint8_t)TK_EOF) {
            bool neg = match_tok(p, TK_MINUS);
            const seed_tok_t *at = peek(p);
            if (at->kind == (uint8_t)TK_INT) {
                uint64_t val = 0U;
                parse_u64_tok(p, at, &val);
                advance(p);
                int64_t sv = neg ? -(int64_t)val : (int64_t)val;
                if ((*out_ty == SEED_TY_SCALED || *out_ty == SEED_TY_PERIOD ||
                     *out_ty == SEED_TY_GAUGE) && arg_idx == 1U) {
                    *out_scale = (int16_t)sv;
                } else if (*out_ty == SEED_TY_PERIOD && arg_idx >= 2U && arg_idx <= 4U) {
                    uint32_t sh = (arg_idx - 2U) * 8U;
                    uint32_t byte_v = (uint32_t)((uint32_t)(int32_t)sv & 0xFFU);
                    *out_aux = (*out_aux & ~(0xFFU << sh)) | (byte_v << sh);
                } else if (*out_ty == SEED_TY_VECTOR && arg_idx == 1U) {
                    *out_aux = (uint32_t)val;
                } else if (*out_ty == SEED_TY_ARENA && arg_idx == 0U) {
                    *out_aux = (uint32_t)val;
                } else if ((*out_ty == SEED_TY_FIN || *out_ty == SEED_TY_SHIFT ||
                            *out_ty == SEED_TY_GROUPBITS || *out_ty == SEED_TY_SUPERPOS) &&
                           arg_idx == 0U) {
                    *out_aux = (uint32_t)val;
                    if (*out_ty == SEED_TY_GROUPBITS && val <= 8U) *out_bw = 8U;
                    else if (*out_ty == SEED_TY_GROUPBITS && val <= 16U) *out_bw = 16U;
                    else if (*out_ty == SEED_TY_GROUPBITS && val <= 32U) *out_bw = 32U;
                } else if (*out_ty == SEED_TY_SUPERPOS && arg_idx == 1U) {
                    *out_aux = (uint32_t)val;
                }
            } else if (at->kind == (uint8_t)TK_IDENT) {
                uint8_t st_ty = 0U, st_bw = 0U, se_ty = 0U, se_bw = 0U;
                int16_t st_sc = 0;
                uint32_t st_aux = 0U;
                uint8_t s_sec = 0U, s_uni = 0U, s_lane = 0U;
                char aname[SEED_MAX_IDENT];
                tok_copy(p, at, aname, sizeof(aname));
                if (*out_ty == SEED_TY_SUPERPOS && arg_idx == 0U) {
                    if (seed_streq(aname, "Walsh")) basis_ring = (uint8_t)((SEED_BASIS_WALSH << 4U) | (basis_ring & 0xFU));
                    else if (seed_streq(aname, "GaussV")) basis_ring = (uint8_t)((SEED_BASIS_GAUSS_V << 4U) | (basis_ring & 0xFU));
                    else if (seed_streq(aname, "Lifting")) basis_ring = (uint8_t)((SEED_BASIS_LIFTING << 4U) | (basis_ring & 0xFU));
                    else if (seed_streq(aname, "HoloAME46")) basis_ring = (uint8_t)((SEED_BASIS_HOLO_AME << 4U) | (basis_ring & 0xFU));
                    advance(p);
                } else if (*out_ty == SEED_TY_SUPERPOS && arg_idx == 2U) {
                    if (seed_streq(aname, "Zi")) basis_ring = (uint8_t)((basis_ring & 0xF0U) | SEED_RING_ZI);
                    else if (seed_streq(aname, "Zw")) basis_ring = (uint8_t)((basis_ring & 0xF0U) | SEED_RING_ZW);
                    advance(p);
                } else if (*out_ty == SEED_TY_GROUPBITS && arg_idx == 1U) {
                    advance(p);
                } else if (*out_ty == SEED_TY_GAUGE && arg_idx == 0U) {
                    if (seed_streq(aname, "EulerGamma")) *out_aux = SEED_GAUGE_EULER_GAMMA;
                    else if (seed_streq(aname, "Log2Pi")) *out_aux = SEED_GAUGE_LOG2PI;
                    advance(p);
                } else {
                    (void)parse_type_expr(p, &st_ty, &st_bw, &st_sc, &se_ty, &se_bw, &st_aux,
                                          &s_sec, &s_uni, &s_lane);
                    if (arg_idx == 0U &&
                        (*out_ty == SEED_TY_SCALED || *out_ty == SEED_TY_PERIOD ||
                         *out_ty == SEED_TY_PROJECTIVE ||
                         *out_ty == SEED_TY_DYADIC || *out_ty == SEED_TY_SECRET ||
                         *out_ty == SEED_TY_UNIFORM || *out_ty == SEED_TY_LANE ||
                         *out_ty == SEED_TY_OPTION)) {
                        *out_bw = st_bw;
                        *out_elem_ty = st_ty;
                        *out_elem_bw = st_bw;
                    } else if ((*out_ty == SEED_TY_VECTOR || *out_ty == SEED_TY_SLICE) && arg_idx == 0U) {
                        *out_elem_ty = st_ty;
                        *out_elem_bw = st_bw;
                        *out_bw = st_bw;
                    }
                }
            } else {
                advance(p);
            }
            arg_idx++;
            match_tok(p, TK_COMMA);
        }
        match_tok(p, TK_RANGLE);
    }
    uint32_t sl_idx = seed_add_slot(p->u, *out_ty, *out_bw, *out_scale, basis_ring, eff, 0U, *out_aux);
    if ((*out_ty == SEED_TY_VECTOR || *out_ty == SEED_TY_SLICE) && sl_idx < p->u->slot_count) {
        p->u->slots[sl_idx].pad0 = *out_elem_ty;
    }
    return sl_idx;
}

static uint32_t parse_expr(seed_parser_t *p);
static uint32_t parse_block(seed_parser_t *p);

static int32_t find_local(const seed_parser_t *p, const char *name) {
    for (int32_t i = (int32_t)p->local_count - 1; i >= 0; --i) {
        if (seed_streq(p->locals[i], name)) {
            return i;
        }
    }
    return -1;
}

static uint32_t parse_primary(seed_parser_t *p) {
    const seed_tok_t *t = peek(p);
    if (t->kind == (uint8_t)TK_INT) {
        uint64_t v = 0U;
        parse_u64_tok(p, t, &v);
        advance(p);
        uint32_t slot = seed_add_slot(p->u, SEED_TY_I64, 64U, 0, 0U, 0U, 0U, t->line);
        return seed_add_skel(p->u, SEED_OP_CONST, 0U, (uint16_t)slot,
                             (uint32_t)(v & UINT64_C(0xFFFFFFFF)), (uint32_t)(v >> 32U), t->line);
    }
    if (t->kind == (uint8_t)TK_STR) {
        advance(p);
        return seed_add_skel(p->u, SEED_OP_CONST, 1U, 0U, t->off, (uint32_t)t->len, t->line);
    }
    if (t->kind == (uint8_t)TK_LPAREN) {
        advance(p);
        uint32_t inner = parse_expr(p);
        match_tok(p, TK_RPAREN);
        return inner;
    }
    if (t->kind == (uint8_t)TK_LBRACK) {
        advance(p);
        uint32_t count = 0U;
        uint32_t head = 0U;
        uint32_t tail = 0U;
        uint32_t is_repeat = 0U;
        if (peek(p)->kind != (uint8_t)TK_RBRACK && peek(p)->kind != (uint8_t)TK_EOF) {
            uint32_t first = parse_expr(p);
            if (match_tok(p, TK_SEMI)) {
                uint64_t rep = 1U;
                if (peek(p)->kind == (uint8_t)TK_INT) {
                    parse_u64_tok(p, peek(p), &rep);
                    advance(p);
                }
                head = first;
                count = (uint32_t)rep;
                is_repeat = 1U;
            } else {
                uint32_t arg_n = seed_add_skel(p->u, SEED_OP_ARG, 0U, 0U, first, 0U, 0U);
                head = arg_n;
                tail = arg_n;
                count = 1U;
                match_tok(p, TK_COMMA);
                while (peek(p)->kind != (uint8_t)TK_RBRACK && peek(p)->kind != (uint8_t)TK_EOF) {
                    uint32_t e = parse_expr(p);
                    uint32_t next_n = seed_add_skel(p->u, SEED_OP_ARG, 0U, 0U, e, 0U, count);
                    if (tail > 0U && tail < p->u->skel_count) {
                        p->u->skel[tail].b = next_n;
                    }
                    tail = next_n;
                    count++;
                    match_tok(p, TK_COMMA);
                }
            }
        }
        match_tok(p, TK_RBRACK);
        return seed_add_skel(p->u, SEED_OP_ARRAY_LIT, 0U, 0U, head, count, is_repeat);
    }
    if (t->kind == (uint8_t)TK_LBRACE) {
        return parse_block(p);
    }
    if (t->kind == (uint8_t)TK_IDENT) {
        if (tok_eq(p, t, "true") || tok_eq(p, t, "false")) {
            uint32_t bv = tok_eq(p, t, "true") ? 1U : 0U;
            advance(p);
            return seed_add_skel(p->u, SEED_OP_BOOL, 0U, 0U, bv, 0U, t->line);
        }
        if (tok_eq(p, t, "if")) {
            uint32_t ln = t->line;
            advance(p);
            bool prev_nsl = p->no_struct_lit;
            p->no_struct_lit = true;
            uint32_t cond = parse_expr(p);
            p->no_struct_lit = prev_nsl;
            uint32_t th = parse_block(p);
            uint32_t el = 0U;
            if (match_kw(p, "else")) {
                if (peek(p)->kind == (uint8_t)TK_IDENT && tok_eq(p, peek(p), "if")) {
                    el = parse_primary(p);
                } else {
                    el = parse_block(p);
                }
            }
            return seed_add_skel(p->u, SEED_OP_IF, 0U, 0U, cond, th, el | (ln << 16U));
        }
        if (tok_eq(p, t, "match")) {
            uint32_t ln = t->line;
            advance(p);
            bool prev_nsl = p->no_struct_lit;
            p->no_struct_lit = true;
            uint32_t subj = parse_expr(p);
            p->no_struct_lit = prev_nsl;
            match_tok(p, TK_LBRACE);
            uint32_t arm_head = 0U;
            uint32_t arm_tail = 0U;
            while (peek(p)->kind != (uint8_t)TK_RBRACE && peek(p)->kind != (uint8_t)TK_EOF) {
                uint8_t aflags = 0U;
                uint32_t pat_val = 0U;
                bool neg_pat = match_tok(p, TK_MINUS);
                const seed_tok_t *pt = peek(p);
                if (pt->kind == (uint8_t)TK_IDENT && tok_eq(p, pt, "_")) {
                    aflags = 1U;
                    advance(p);
                } else if (pt->kind == (uint8_t)TK_IDENT && tok_eq(p, pt, "true")) {
                    aflags = 2U;
                    pat_val = 1U;
                    advance(p);
                } else if (pt->kind == (uint8_t)TK_IDENT && tok_eq(p, pt, "false")) {
                    aflags = 2U;
                    pat_val = 0U;
                    advance(p);
                } else if (pt->kind == (uint8_t)TK_INT) {
                    uint64_t pv = 0U;
                    parse_u64_tok(p, pt, &pv);
                    advance(p);
                    if (neg_pat) {
                        aflags = 4U;
                        if (pv <= UINT64_C(0xFFFFFFFF)) {
                            pat_val = (uint32_t)pv;
                        } else {
                            uint64_t nv = UINT64_C(0) - pv;
                            aflags = 8U;
                            uint32_t slot = seed_add_slot(p->u, SEED_TY_I64, 64U, 0, 0U, 0U, 0U, pt->line);
                            pat_val = seed_add_skel(p->u, SEED_OP_CONST, 0U, (uint16_t)slot,
                                                    (uint32_t)(nv & UINT64_C(0xFFFFFFFF)),
                                                    (uint32_t)(nv >> 32U), pt->line);
                        }
                    } else if (pv > UINT64_C(0xFFFFFFFF)) {
                        aflags = 8U;
                        uint32_t slot = seed_add_slot(p->u, SEED_TY_I64, 64U, 0, 0U, 0U, 0U, pt->line);
                        pat_val = seed_add_skel(p->u, SEED_OP_CONST, 0U, (uint16_t)slot,
                                                (uint32_t)(pv & UINT64_C(0xFFFFFFFF)),
                                                (uint32_t)(pv >> 32U), pt->line);
                    } else {
                        pat_val = (uint32_t)pv;
                    }
                } else {
                    advance(p);
                    if (match_tok(p, TK_LPAREN)) {
                        while (peek(p)->kind != (uint8_t)TK_RPAREN &&
                               peek(p)->kind != (uint8_t)TK_EOF) {
                            advance(p);
                        }
                        match_tok(p, TK_RPAREN);
                    }
                    aflags = 1U;
                }
                match_tok(p, TK_FATARROW);
                uint32_t body = parse_expr(p);
                uint32_t arm = seed_add_skel(p->u, SEED_OP_MATCH_ARM, aflags, 0U, pat_val, body, 0U);
                if (arm_head == 0U) {
                    arm_head = arm;
                }
                if (arm_tail > 0U && arm_tail < p->u->skel_count) {
                    p->u->skel[arm_tail].c = arm;
                }
                arm_tail = arm;
                match_tok(p, TK_COMMA);
            }
            match_tok(p, TK_RBRACE);
            return seed_add_skel(p->u, SEED_OP_MATCH, 0U, 0U, subj, arm_head, ln);
        }
        if (check_banned_ident(p, t)) {
            advance(p);
            return 0U;
        }
        char name[SEED_MAX_IDENT];
        tok_copy(p, t, name, sizeof(name));
        uint32_t ln = t->line;
        uint32_t end_ln = t->line;
        advance(p);
        /* Skip generic args on Superpos<Walsh, 4, Int>.uniform(...) */
        uint8_t is_superpos_type = seed_streq(name, "Superpos") ? 1U : 0U;
        uint32_t sp_n = 4U;
        if (is_superpos_type && match_tok(p, TK_LANGLE)) {
            uint32_t ai = 0U;
            while (peek(p)->kind != (uint8_t)TK_RANGLE && peek(p)->kind != (uint8_t)TK_EOF) {
                if (peek(p)->kind == (uint8_t)TK_INT && ai == 1U) {
                    uint64_t nv = 0U;
                    parse_u64_tok(p, peek(p), &nv);
                    sp_n = (uint32_t)nv;
                }
                advance(p);
                match_tok(p, TK_COMMA);
                ai++;
            }
            match_tok(p, TK_RANGLE);
            if (p->pos > 0U) {
                end_ln = p->toks[p->pos - 1U].line;
            }
        }
        if (peek(p)->kind == (uint8_t)TK_LPAREN && peek(p)->line == end_ln &&
            match_tok(p, TK_LPAREN)) {
            if (seed_streq(name, "pack_u64") && peek(p)->kind == (uint8_t)TK_STR) {
                const seed_tok_t *st = peek(p);
                size_t off = (size_t)st->off;
                size_t len = (size_t)st->len;
                if (off <= p->src_len && len <= p->src_len - off &&
                    len >= 2U && p->src[off] == '"' && p->src[off + len - 1U] == '"') {
                    off++;
                    len -= 2U;
                }
                if (off > p->src_len || len > p->src_len - off) {
                    len = 0U;
                }
                uint64_t packed = UINT64_C(0);
                uint32_t out_i = 0U;
                bool bad = false;
                for (size_t si = 0U; si < len; ++si) {
                    uint8_t ch = (uint8_t)p->src[off + si];
                    if (ch == '\\' && si + 1U < len) {
                        uint8_t esc = (uint8_t)p->src[++si];
                        if (esc == 'n') ch = 10U;
                        else if (esc == 'r') ch = 13U;
                        else if (esc == 't') ch = 9U;
                        else if (esc == '0') ch = 0U;
                        else if (esc == '\\') ch = '\\';
                        else if (esc == '"') ch = '"';
                        else ch = esc;
                    }
                    if (out_i >= 8U) { bad = true; break; }
                    packed |= ((uint64_t)ch << (out_i * 8U));
                    out_i++;
                }
                advance(p);
                match_tok(p, TK_RPAREN);
                if (bad) {
                    seed_add_diag(p->u, 105U, ln, "pack_u64", "string > 8 bytes",
                                  "split into <= 8B pack_u64 calls");
                }
                return seed_add_skel(p->u, SEED_OP_CONST, 0U, 0U,
                                     (uint32_t)packed, (uint32_t)(packed >> 32U), ln);
            }
            uint32_t arg_exprs[16];
            uint32_t argc = 0U;
            while (peek(p)->kind != (uint8_t)TK_RPAREN && peek(p)->kind != (uint8_t)TK_EOF) {
                uint32_t ae = parse_expr(p);
                if (argc < 16U) {
                    arg_exprs[argc] = ae;
                }
                argc++;
                match_tok(p, TK_COMMA);
            }
            match_tok(p, TK_RPAREN);
            uint32_t arg0 = (argc >= 1U) ? arg_exprs[0] : 0U;
            uint32_t arg1 = (argc >= 2U) ? arg_exprs[1] : 0U;
            uint32_t arg2 = (argc >= 3U) ? arg_exprs[2] : 0U;
            if (seed_streq(name, "barrier")) {
                uint32_t lane_flag = (p->local_count > 0U && arg0 < p->u->skel_count &&
                                      p->u->skel[arg0].op == SEED_OP_BVAR &&
                                      p->u->skel[arg0].a < p->local_count &&
                                      p->local_lane[p->u->skel[arg0].a])
                                         ? 1U
                                         : 0U;
                return seed_add_skel(p->u, SEED_OP_BARRIER, (uint8_t)lane_flag, 0U, arg0, argc, ln);
            }
            if (seed_streq(name, "mux")) {
                return seed_add_skel(p->u, SEED_OP_MUX, 0U, 0U, arg0, arg1, ln);
            }
            if (seed_streq(name, "observe")) {
                return seed_add_skel(p->u, SEED_OP_OBSERVE, 0U, 0U, arg0, argc, ln);
            }
            if (seed_streq(name, "assert_eq")) {
                return seed_add_skel(p->u, SEED_OP_ASSERT_EQ, 0U, 0U, arg0, arg1, ln);
            }
            if (seed_streq(name, "ashr")) {
                return seed_add_skel(p->u, SEED_OP_ASHR, 0U, 0U, arg0, arg1, ln);
            }
            if (seed_streq(name, "sym_shr")) {
                return seed_add_skel(p->u, SEED_OP_SYM_SHR, 0U, 0U, arg0, arg1, ln);
            }
            if (seed_streq(name, "mul_shr")) {
                return seed_add_skel(p->u, SEED_OP_MUL_SHR, 0U, 0U, arg0, arg1, arg2);
            }
            if (seed_streq(name, "period_mul")) {
                return seed_add_skel(p->u, SEED_OP_PERIOD_MUL, 0U, 0U, arg0, arg1, arg2);
            }
            if (seed_streq(name, "observe_period")) {
                return seed_add_skel(p->u, SEED_OP_OBSERVE_PERIOD, 0U, 0U, arg0, 0U, ln);
            }
            if (seed_streq(name, "uncompute")) {
                return seed_add_skel(p->u, SEED_OP_UNCOMPUTE, 0U, 0U, arg0, 0U, ln);
            }
            if (seed_streq(name, "gauge_const")) {
                uint32_t gid = SEED_GAUGE_EULER_GAMMA;
                if (arg0 > 0U && arg0 < p->u->skel_count &&
                    p->u->skel[arg0].op == SEED_OP_BVAR) {
                    char gname[SEED_MAX_IDENT];
                    seed_sym_read(p->u, p->u->skel[arg0].b, gname, sizeof(gname));
                    if (seed_streq(gname, "Log2Pi")) gid = SEED_GAUGE_LOG2PI;
                } else if (arg0 > 0U && arg0 < p->u->skel_count &&
                           p->u->skel[arg0].op == SEED_OP_FN_REF) {
                    char gname[SEED_MAX_IDENT];
                    seed_sym_read(p->u, p->u->skel[arg0].a, gname, sizeof(gname));
                    if (seed_streq(gname, "Log2Pi")) gid = SEED_GAUGE_LOG2PI;
                }
                int32_t kexp = -48;
                if (arg1 > 0U && arg1 < p->u->skel_count) {
                    const seed_skel_node_t *en = &p->u->skel[arg1];
                    if (en->op == SEED_OP_CONST) {
                        kexp = (int32_t)en->a;
                    } else if (en->op == SEED_OP_NEG && en->a > 0U && en->a < p->u->skel_count &&
                               p->u->skel[en->a].op == SEED_OP_CONST) {
                        kexp = -(int32_t)p->u->skel[en->a].a;
                    }
                }
                return seed_add_skel(p->u, SEED_OP_GAUGE_READ, 0U, 0U, gid, (uint32_t)kexp, ln);
            }
            if (seed_streq(name, "clz")) {
                return seed_add_skel(p->u, SEED_OP_CLZ, 0U, 0U, arg0, 0U, ln);
            }
            if (seed_streq(name, "ctz")) {
                return seed_add_skel(p->u, SEED_OP_CTZ, 0U, 0U, arg0, 0U, ln);
            }
            if (seed_streq(name, "popcnt")) {
                return seed_add_skel(p->u, SEED_OP_POPCNT, 0U, 0U, arg0, 0U, ln);
            }
            if (seed_streq(name, "rotl")) {
                return seed_add_skel(p->u, SEED_OP_ROTL, 0U, 0U, arg0, arg1, ln);
            }
            if (seed_streq(name, "rotr")) {
                return seed_add_skel(p->u, SEED_OP_ROTR, 0U, 0U, arg0, arg1, ln);
            }
            if (seed_streq(name, "select")) {
                return seed_add_skel(p->u, SEED_OP_SELECT, 0U, 0U, arg0, arg1, arg2);
            }
            if (seed_streq(name, "slice_len")) {
                return seed_add_skel(p->u, SEED_OP_SLICE_LEN, 0U, 0U, arg0, 0U, ln);
            }
            if (seed_streq(name, "subslice")) {
                return seed_add_skel(p->u, SEED_OP_SLICE_SUB, 0U, 0U, arg0, arg1, arg2);
            }
            if (seed_streq(name, "slice_of")) {
                return seed_add_skel(p->u, SEED_OP_SLICE_FROM, 0U, 0U, arg0, arg1, ln);
            }
            if (seed_streq(name, "slice_copy")) {
                uint32_t arg3 = (argc >= 4U) ? arg_exprs[3] : 0U;
                uint32_t arg4 = (argc >= 5U) ? arg_exprs[4] : 0U;
                uint32_t n3 = seed_add_skel(p->u, SEED_OP_ARG, 0U, 0U, arg4, 0U, 3U);
                uint32_t n2 = seed_add_skel(p->u, SEED_OP_ARG, 0U, 0U, arg3, n3, 2U);
                uint32_t n1 = seed_add_skel(p->u, SEED_OP_ARG, 0U, 0U, arg2, n2, 1U);
                uint32_t n0 = seed_add_skel(p->u, SEED_OP_ARG, 0U, 0U, arg1, n1, 0U);
                return seed_add_skel(p->u, SEED_OP_SLICE_COPY, 0U, 0U, arg0, n0, ln);
            }
            if (seed_streq(name, "slice_load_u32_le")) {
                return seed_add_skel(p->u, SEED_OP_SLICE_LOAD_U32, 0U, 0U, arg0, arg1, ln);
            }
            if (seed_streq(name, "slice_load_u64_le")) {
                return seed_add_skel(p->u, SEED_OP_SLICE_LOAD_U64, 0U, 0U, arg0, arg1, ln);
            }
            if (seed_streq(name, "slice_store_u32_le")) {
                return seed_add_skel(p->u, SEED_OP_SLICE_STORE_U32, 0U, 0U, arg0, arg1, arg2);
            }
            if (seed_streq(name, "slice_store_u64_le")) {
                return seed_add_skel(p->u, SEED_OP_SLICE_STORE_U64, 0U, 0U, arg0, arg1, arg2);
            }
            if (seed_streq(name, "r4_pack")) {
                uint32_t arg3 = (argc >= 4U) ? arg_exprs[3] : 0U;
                uint32_t n3 = seed_add_skel(p->u, SEED_OP_ARG, 0U, 0U, arg3, 0U, 3U);
                uint32_t n2 = seed_add_skel(p->u, SEED_OP_ARG, 0U, 0U, arg2, n3, 2U);
                uint32_t n1 = seed_add_skel(p->u, SEED_OP_ARG, 0U, 0U, arg1, n2, 1U);
                uint32_t n0 = seed_add_skel(p->u, SEED_OP_ARG, 0U, 0U, arg0, n1, 0U);
                return seed_add_skel(p->u, SEED_OP_R4_PACK, 0U, 0U, n0, 0U, 0U);
            }
            if (seed_streq(name, "r4_lane")) {
                return seed_add_skel(p->u, SEED_OP_R4_LANE, 0U, 0U, arg0, arg1, 0U);
            }
            if (seed_streq(name, "r4_add")) {
                return seed_add_skel(p->u, SEED_OP_R4_ADD, 0U, 0U, arg0, arg1, 0U);
            }
            if (seed_streq(name, "r4_xor")) {
                return seed_add_skel(p->u, SEED_OP_R4_XOR, 0U, 0U, arg0, arg1, 0U);
            }
            if (seed_streq(name, "r4_rotl")) {
                return seed_add_skel(p->u, SEED_OP_R4_ROTL, 0U, 0U, arg0, arg1, 0U);
            }
            if (seed_streq(name, "r4_rotr")) {
                return seed_add_skel(p->u, SEED_OP_R4_ROTR, 0U, 0U, arg0, arg1, 0U);
            }
            if (seed_streq(name, "r4_shuf")) {
                return seed_add_skel(p->u, SEED_OP_R4_SHUF, 0U, 0U, arg0, arg1, 0U);
            }
            if (seed_streq(name, "r4_load")) {
                return seed_add_skel(p->u, SEED_OP_R4_LOAD, 0U, 0U, arg0, arg1, 0U);
            }
            if (seed_streq(name, "r4_store")) {
                return seed_add_skel(p->u, SEED_OP_R4_STORE, 0U, 0U, arg0, arg1, arg2);
            }
            if (seed_streq(name, "rescale")) {
                int32_t target_exp = 0;
                if (arg1 > 0U && arg1 < p->u->skel_count) {
                    const seed_skel_node_t *en = &p->u->skel[arg1];
                    if (en->op == SEED_OP_CONST) {
                        target_exp = (int32_t)en->a;
                    } else if (en->op == SEED_OP_NEG && en->a > 0U && en->a < p->u->skel_count &&
                               p->u->skel[en->a].op == SEED_OP_CONST) {
                        target_exp = -(int32_t)p->u->skel[en->a].a;
                    }
                }
                return seed_add_skel(p->u, SEED_OP_RESCALE, 0U, 0U, arg0, (uint32_t)target_exp, ln);
            }
            if (seed_streq(name, "convolve")) {
                return seed_add_skel(p->u, SEED_OP_CONVOLVE, 0U, 0U, arg0, arg1, ln);
            }
            if (seed_streq(name, "host_workspace")) {
                uint32_t sym = seed_sym_intern(p->u, name);
                uint32_t slot = seed_add_slot(p->u, SEED_TY_SLICE, 8U, 0, 0U, SEED_EFF_HOST_IO, 0U, ln);
                if (slot < p->u->slot_count) {
                    p->u->slots[slot].pad0 = (uint8_t)SEED_TY_U8;
                }
                return seed_add_skel(p->u, SEED_OP_CALL, 1U, (uint16_t)slot, sym, 0U, 0U);
            }
            if (seed_streq(name, "host_print") || seed_streq(name, "host_read") ||
                seed_streq(name, "host_stdin_read") || seed_streq(name, "host_stdout_write")) {
                uint32_t sym = seed_sym_intern(p->u, name);
                uint32_t slot = seed_add_slot(p->u, SEED_TY_U64, 64U, 0, 0U, SEED_EFF_HOST_IO, 0U, ln);
                return seed_add_skel(p->u, SEED_OP_CALL, 1U, (uint16_t)slot, sym, arg0, argc);
            }
            if (is_superpos_type) {
                return seed_add_skel(p->u, SEED_OP_SUPERPOS_UNIFORM, 0U, 0U, sp_n, arg0, ln);
            }
            uint32_t clamped_argc = argc > 16U ? 16U : argc;
            uint32_t arg_head = 0U;
            uint32_t arg_tail = 0U;
            for (uint32_t ai = 0U; ai < clamped_argc; ++ai) {
                uint32_t an = seed_add_skel(p->u, SEED_OP_ARG, 0U, 0U, arg_exprs[ai], 0U, ai);
                if (arg_head == 0U) arg_head = an;
                if (arg_tail > 0U && arg_tail < p->u->skel_count) p->u->skel[arg_tail].b = an;
                arg_tail = an;
            }
            uint32_t sym = seed_sym_intern(p->u, name);
            uint32_t slot = seed_add_slot(p->u, SEED_TY_I64, 64U, 0, 0U, 0U, 0U, ln);
            return seed_add_skel(p->u, SEED_OP_CALL, 0U, (uint16_t)slot, sym, arg_head, clamped_argc);
        }
        if (!p->no_struct_lit && peek(p)->kind == (uint8_t)TK_LBRACE &&
            peek(p)->line == end_ln && match_tok(p, TK_LBRACE)) {
            uint32_t sym = seed_sym_intern(p->u, name);
            uint32_t resolved_ti = 0U;
            uint8_t lit_flags = 0U;
            for (uint32_t ti = 0U; ti < p->u->type_count; ++ti) {
                char tn[SEED_MAX_IDENT];
                seed_sym_read(p->u, p->u->types[ti].name_sym, tn, sizeof(tn));
                if (seed_streq(tn, name)) {
                    resolved_ti = ti;
                    lit_flags = 1U;
                    break;
                }
            }
            uint32_t count = 0U;
            uint32_t head = 0U;
            uint32_t tail = 0U;
            while (peek(p)->kind != (uint8_t)TK_RBRACE && peek(p)->kind != (uint8_t)TK_EOF) {
                char fname[SEED_MAX_IDENT];
                fname[0] = '\0';
                if (peek(p)->kind == (uint8_t)TK_IDENT) {
                    tok_copy(p, peek(p), fname, sizeof(fname));
                    advance(p);
                }
                match_tok(p, TK_COLON);
                uint32_t fe = parse_expr(p);
                uint32_t fsym = seed_sym_intern(p->u, fname);
                uint32_t an = seed_add_skel(p->u, SEED_OP_ARG, 0U, 0U, fe, 0U, fsym);
                if (head == 0U) head = an;
                if (tail > 0U && tail < p->u->skel_count) p->u->skel[tail].b = an;
                tail = an;
                count++;
                match_tok(p, TK_COMMA);
            }
            match_tok(p, TK_RBRACE);
            return seed_add_skel(p->u, SEED_OP_STRUCT_LIT, lit_flags, (uint16_t)resolved_ti,
                                 sym, head, count);
        }
        int32_t loc = find_local(p, name);
        if (loc >= 0) {
            /* De Bruijn index: distance from top of local stack */
            uint32_t db_idx = (p->local_count - 1U) - (uint32_t)loc;
            uint8_t flags = (uint8_t)((p->local_secret[loc] ? 1U : 0U) |
                                      (p->local_lane[loc] ? 2U : 0U) |
                                      (p->local_uniform[loc] ? 4U : 0U));
            return seed_add_skel(p->u, SEED_OP_BVAR, flags, (uint16_t)p->local_slot[loc],
                                 (uint32_t)loc, db_idx, ln);
        }
        uint32_t sym = seed_sym_intern(p->u, name);
        return seed_add_skel(p->u, SEED_OP_FN_REF, 0U, 0U, sym, sp_n, ln);
    }
    advance(p);
    return 0U;
}

static uint32_t parse_postfix(seed_parser_t *p) {
    uint32_t node = parse_primary(p);
    for (;;) {
        if (match_tok(p, TK_DOT)) {
            const seed_tok_t *mt = peek(p);
            if (mt->kind != (uint8_t)TK_IDENT) {
                break;
            }
            char mname[SEED_MAX_IDENT];
            tok_copy(p, mt, mname, sizeof(mname));
            uint32_t ln = mt->line;
            advance(p);
            if (peek(p)->kind == (uint8_t)TK_LPAREN && peek(p)->line == ln &&
                match_tok(p, TK_LPAREN)) {
                uint32_t arg_exprs[16];
                uint32_t argc = 0U;
                while (peek(p)->kind != (uint8_t)TK_RPAREN && peek(p)->kind != (uint8_t)TK_EOF) {
                    uint32_t ae = parse_expr(p);
                    if (argc < 16U) arg_exprs[argc] = ae;
                    argc++;
                    match_tok(p, TK_COMMA);
                }
                match_tok(p, TK_RPAREN);
                uint32_t arg0 = (argc >= 1U) ? arg_exprs[0] : 0U;
                if (seed_streq(mname, "uniform")) {
                    node = seed_add_skel(p->u, SEED_OP_SUPERPOS_UNIFORM, 0U, 0U, node, arg0, ln);
                } else if (seed_streq(mname, "project")) {
                    node = seed_add_skel(p->u, SEED_OP_SUPERPOS_PROJ, 0U, 0U, node, arg0, ln);
                } else if (seed_streq(mname, "next_u64")) {
                    node = seed_add_skel(p->u, SEED_OP_ENTROPY, 0U, 0U, node, arg0, ln);
                } else if (seed_streq(mname, "to_lifting") || seed_streq(mname, "rotate")) {
                    node = seed_add_skel(p->u, SEED_OP_LIFT3_FWD, 0U, 0U, node, arg0, ln);
                } else if (seed_streq(mname, "inv_lifting")) {
                    node = seed_add_skel(p->u, SEED_OP_LIFT3_INV, 0U, 0U, node, arg0, ln);
                } else if (seed_streq(mname, "fwht")) {
                    node = seed_add_skel(p->u, SEED_OP_FWHT_STEP, 0U, 0U, node, arg0, ln);
                } else {
                    uint32_t sym = seed_sym_intern(p->u, mname);
                    uint32_t slot = seed_add_slot(p->u, SEED_TY_I64, 64U, 0, 0U, 0U, 0U, ln);
                    uint32_t arg_head = seed_add_skel(p->u, SEED_OP_ARG, 0U, 0U, node, 0U, 0U);
                    uint32_t arg_tail = arg_head;
                    uint32_t clamped = argc > 15U ? 15U : argc;
                    for (uint32_t ai = 0U; ai < clamped; ++ai) {
                        uint32_t an = seed_add_skel(p->u, SEED_OP_ARG, 0U, 0U, arg_exprs[ai], 0U, ai + 1U);
                        if (arg_tail < p->u->skel_count) p->u->skel[arg_tail].b = an;
                        arg_tail = an;
                    }
                    node = seed_add_skel(p->u, SEED_OP_CALL, 0U, (uint16_t)slot, sym, arg_head, clamped + 1U);
                }
            } else {
                uint32_t sym = seed_sym_intern(p->u, mname);
                node = seed_add_skel(p->u, SEED_OP_FIELD_GET, 0U, 0U, node, sym, ln);
            }
            continue;
        }
        uint32_t prev_ln = (p->pos > 0U) ? p->toks[p->pos - 1U].line : 0U;
        if (peek(p)->kind == (uint8_t)TK_LBRACK && peek(p)->line == prev_ln &&
            match_tok(p, TK_LBRACK)) {
            uint32_t ln = peek(p)->line;
            uint32_t idx = parse_expr(p);
            match_tok(p, TK_RBRACK);
            node = seed_add_skel(p->u, SEED_OP_INDEX_GET, 0U, 0U, node, idx, ln);
            continue;
        }
        break;
    }
    return node;
}

static uint32_t parse_unary(seed_parser_t *p) {
    const seed_tok_t *t = peek(p);
    if (match_tok(p, TK_MINUS)) {
        return seed_add_skel(p->u, SEED_OP_NEG, 0U, 0U, parse_unary(p), 0U, t->line);
    }
    if (match_tok(p, TK_BANG)) {
        return seed_add_skel(p->u, SEED_OP_LNOT, 0U, 0U, parse_unary(p), 0U, t->line);
    }
    if (match_tok(p, TK_TILDE)) {
        return seed_add_skel(p->u, SEED_OP_BNOT, 0U, 0U, parse_unary(p), 0U, t->line);
    }
    if (match_kw(p, "move")) {
        return parse_unary(p);
    }
    return parse_postfix(p);
}

static uint32_t parse_mul(seed_parser_t *p) {
    uint32_t lhs = parse_unary(p);
    for (;;) {
        const seed_tok_t *t = peek(p);
        if (match_tok(p, TK_STAR)) {
            lhs = seed_add_skel(p->u, SEED_OP_MUL, 0U, 0U, lhs, parse_unary(p), t->line);
        } else if (match_tok(p, TK_WRAP_MUL)) {
            lhs = seed_add_skel(p->u, SEED_OP_MUL_WRAP, 0U, 0U, lhs, parse_unary(p), t->line);
        } else {
            break;
        }
    }
    return lhs;
}

static uint32_t parse_add(seed_parser_t *p) {
    uint32_t lhs = parse_mul(p);
    for (;;) {
        const seed_tok_t *t = peek(p);
        if (match_tok(p, TK_PLUS)) lhs = seed_add_skel(p->u, SEED_OP_ADD, 0U, 0U, lhs, parse_mul(p), t->line);
        else if (match_tok(p, TK_MINUS)) lhs = seed_add_skel(p->u, SEED_OP_SUB, 0U, 0U, lhs, parse_mul(p), t->line);
        else if (match_tok(p, TK_SAT_ADD)) lhs = seed_add_skel(p->u, SEED_OP_ADD_SAT, 0U, 0U, lhs, parse_mul(p), t->line);
        else if (match_tok(p, TK_SAT_SUB)) lhs = seed_add_skel(p->u, SEED_OP_SUB_SAT, 0U, 0U, lhs, parse_mul(p), t->line);
        else if (match_tok(p, TK_WRAP_ADD)) lhs = seed_add_skel(p->u, SEED_OP_ADD_WRAP, 0U, 0U, lhs, parse_mul(p), t->line);
        else if (match_tok(p, TK_WRAP_SUB)) lhs = seed_add_skel(p->u, SEED_OP_SUB_WRAP, 0U, 0U, lhs, parse_mul(p), t->line);
        else break;
    }
    return lhs;
}

static uint32_t parse_shift(seed_parser_t *p) {
    uint32_t lhs = parse_add(p);
    for (;;) {
        const seed_tok_t *t = peek(p);
        if (match_tok(p, TK_SHL)) lhs = seed_add_skel(p->u, SEED_OP_SHL, 0U, 0U, lhs, parse_add(p), t->line);
        else if (match_tok(p, TK_SHR)) lhs = seed_add_skel(p->u, SEED_OP_SHR, 0U, 0U, lhs, parse_add(p), t->line);
        else break;
    }
    return lhs;
}

static uint32_t parse_band(seed_parser_t *p) {
    uint32_t lhs = parse_shift(p);
    while (match_tok(p, TK_AMP)) {
        lhs = seed_add_skel(p->u, SEED_OP_BAND, 0U, 0U, lhs, parse_shift(p), peek(p)->line);
    }
    return lhs;
}

static uint32_t parse_bxor(seed_parser_t *p) {
    uint32_t lhs = parse_band(p);
    while (match_tok(p, TK_CARET)) {
        lhs = seed_add_skel(p->u, SEED_OP_BXOR, 0U, 0U, lhs, parse_band(p), peek(p)->line);
    }
    return lhs;
}

static uint32_t parse_bor(seed_parser_t *p) {
    uint32_t lhs = parse_bxor(p);
    while (match_tok(p, TK_PIPE)) {
        lhs = seed_add_skel(p->u, SEED_OP_BOR, 0U, 0U, lhs, parse_bxor(p), peek(p)->line);
    }
    return lhs;
}

static uint32_t parse_cmp(seed_parser_t *p) {
    uint32_t lhs = parse_bor(p);
    for (;;) {
        const seed_tok_t *t = peek(p);
        if (match_tok(p, TK_LANGLE)) lhs = seed_add_skel(p->u, SEED_OP_CMP_LT, 0U, 0U, lhs, parse_bor(p), t->line);
        else if (match_tok(p, TK_LE)) lhs = seed_add_skel(p->u, SEED_OP_CMP_LE, 0U, 0U, lhs, parse_bor(p), t->line);
        else if (match_tok(p, TK_RANGLE)) lhs = seed_add_skel(p->u, SEED_OP_CMP_GT, 0U, 0U, lhs, parse_bor(p), t->line);
        else if (match_tok(p, TK_GE)) lhs = seed_add_skel(p->u, SEED_OP_CMP_GE, 0U, 0U, lhs, parse_bor(p), t->line);
        else break;
    }
    return lhs;
}

static uint32_t parse_eq(seed_parser_t *p) {
    uint32_t lhs = parse_cmp(p);
    for (;;) {
        const seed_tok_t *t = peek(p);
        if (match_tok(p, TK_EQEQ)) lhs = seed_add_skel(p->u, SEED_OP_CMP_EQ, 0U, 0U, lhs, parse_cmp(p), t->line);
        else if (match_tok(p, TK_NEQ)) lhs = seed_add_skel(p->u, SEED_OP_CMP_NE, 0U, 0U, lhs, parse_cmp(p), t->line);
        else break;
    }
    return lhs;
}

static uint32_t parse_land(seed_parser_t *p) {
    uint32_t lhs = parse_eq(p);
    while (match_tok(p, TK_ANDAND) || match_kw(p, "and")) {
        lhs = seed_add_skel(p->u, SEED_OP_LAND, 0U, 0U, lhs, parse_eq(p), peek(p)->line);
    }
    return lhs;
}

static uint32_t parse_expr(seed_parser_t *p) {
    uint32_t lhs = parse_land(p);
    while (match_tok(p, TK_OROR) || match_kw(p, "or")) {
        lhs = seed_add_skel(p->u, SEED_OP_LOR, 0U, 0U, lhs, parse_land(p), peek(p)->line);
    }
    return lhs;
}

static uint32_t parse_block(seed_parser_t *p) {
    uint32_t ln = peek(p)->line;
    if (!match_tok(p, TK_LBRACE)) {
        seed_add_diag(p->u, 105U, ln, "parser", "expected '{'", "add opening brace");
        return 0U;
    }
    uint32_t saved_locals = p->local_count;
    uint32_t last = 0U;
    uint32_t head = 0U;
    uint32_t prev = 0U;
    while (peek(p)->kind != (uint8_t)TK_RBRACE && peek(p)->kind != (uint8_t)TK_EOF) {
        if (match_tok(p, TK_SEMI)) {
            continue;
        }
        uint32_t stmt = 0U;
        if (match_kw(p, "let")) {
            bool is_mut = match_kw(p, "mut");
            const seed_tok_t *nt = peek(p);
            char lname[SEED_MAX_IDENT];
            tok_copy(p, nt, lname, sizeof(lname));
            uint32_t sln = nt->line;
            advance(p);
            uint8_t ty = SEED_TY_I64, bw = 64U, ety = 0U, ebw = 0U, sec = 0U, uni = 0U, lane = 0U;
            int16_t sc = 0;
            uint32_t aux = 0U;
            uint32_t slot = 0U;
            if (match_tok(p, TK_COLON)) {
                slot = parse_type_expr(p, &ty, &bw, &sc, &ety, &ebw, &aux, &sec, &uni, &lane);
            }
            uint32_t rhs = 0U;
            if (match_tok(p, TK_EQ)) {
                rhs = parse_expr(p);
            } else if (ty != SEED_TY_ARENA) {
                rhs = parse_expr(p);
            }
            uint32_t lidx = p->local_count;
            if (p->local_count < 64U) {
                seed_strcpy_s(p->locals[lidx], SEED_MAX_IDENT, lname);
                p->local_secret[lidx] = sec;
                p->local_uniform[lidx] = uni;
                p->local_lane[lidx] = lane;
                p->local_is_mut[lidx] = is_mut ? 1U : 0U;
                p->local_slot[lidx] = slot;
                p->local_type_idx[lidx] = (ty == SEED_TY_STRUCT || ty == SEED_TY_CELL64)
                                              ? aux
                                              : UINT32_C(0xFFFFFFFF);
                p->local_count++;
            } else {
                seed_add_diag_once(p->u, 603U, sln, "cap", "local cap > 64", "split function");
            }
            stmt = seed_add_skel(p->u, SEED_OP_LET, is_mut ? 1U : 0U, (uint16_t)slot, lidx, rhs, sln);
        } else if (match_kw(p, "provide")) {
            char cap_name[SEED_MAX_IDENT];
            cap_name[0] = '\0';
            if (peek(p)->kind == (uint8_t)TK_IDENT) {
                tok_copy(p, peek(p), cap_name, sizeof(cap_name));
                advance(p);
            }
            match_tok(p, TK_EQ);
            uint32_t val_expr = parse_expr(p);
            uint32_t body_expr = parse_block(p);
            uint32_t cap_sym = seed_sym_intern(p->u, cap_name);
            stmt = seed_add_skel(p->u, SEED_OP_PROVIDE_SCOPE, 0U, 0U, cap_sym, val_expr, body_expr);
        } else if (match_kw(p, "step")) {
            uint32_t sln = peek(p)->line;
            match_tok(p, TK_LPAREN);
            uint64_t fuel = 1U;
            if (peek(p)->kind == (uint8_t)TK_INT) {
                parse_u64_tok(p, peek(p), &fuel);
                advance(p);
            }
            uint8_t has_lim = 0U;
            uint32_t lim_expr = 0U;
            if (match_tok(p, TK_COMMA)) {
                lim_expr = parse_expr(p);
                has_lim = 1U;
            }
            match_tok(p, TK_RPAREN);
            char iname[SEED_MAX_IDENT];
            iname[0] = '_';
            iname[1] = '\0';
            if (peek(p)->kind == (uint8_t)TK_IDENT && !tok_eq(p, peek(p), "let")) {
                tok_copy(p, peek(p), iname, sizeof(iname));
                advance(p);
            }
            uint32_t saved_step = p->local_count;
            uint32_t loop_lidx = p->local_count;
            uint32_t fin_slot = seed_add_slot(p->u, SEED_TY_FIN, 64U, 0, 0U, 0U, 0U, (uint32_t)fuel);
            if (p->local_count < 64U) {
                seed_strcpy_s(p->locals[loop_lidx], SEED_MAX_IDENT, iname);
                p->local_secret[loop_lidx] = 0U;
                p->local_uniform[loop_lidx] = 1U;
                p->local_lane[loop_lidx] = 0U;
                p->local_is_mut[loop_lidx] = 0U;
                p->local_slot[loop_lidx] = fin_slot;
                p->local_type_idx[loop_lidx] = UINT32_C(0xFFFFFFFF);
                p->local_count++;
            } else {
                seed_add_diag_once(p->u, 603U, sln, "cap", "local cap > 64", "split function");
            }
            uint8_t has_where = 0U;
            uint32_t where_expr = 0U;
            if (match_kw(p, "where")) {
                bool saved_nsl = p->no_struct_lit;
                p->no_struct_lit = true;
                where_expr = parse_expr(p);
                p->no_struct_lit = saved_nsl;
                has_where = 1U;
            }
            uint32_t body = parse_block(p);
            p->local_count = saved_step;
            uint32_t step_b = has_where
                                  ? seed_add_skel(p->u, SEED_OP_ARG, 0U, 0U, where_expr, body, sln)
                                  : body;
            uint8_t sflags = (uint8_t)((has_lim ? 1U : 0U) | (has_where ? 2U : 0U));
            uint16_t step_aux = has_lim ? (uint16_t)lim_expr : (uint16_t)fin_slot;
            stmt = seed_add_skel(p->u, SEED_OP_STEP, sflags, step_aux,
                                 (uint32_t)fuel, step_b, (loop_lidx & 0xFFFFU) | (sln << 16U));
        } else if (peek(p)->kind == (uint8_t)TK_IDENT && check_banned_ident(p, peek(p))) {
            advance(p);
            continue;
        } else {
            stmt = parse_expr(p);
            if (match_tok(p, TK_EQ)) {
                uint32_t rhs = parse_expr(p);
                uint32_t aln = peek(p)->line;
                if (stmt > 0U && stmt < p->u->skel_count &&
                    p->u->skel[stmt].op == SEED_OP_FIELD_GET) {
                    uint32_t base = p->u->skel[stmt].a;
                    uint32_t fsym = p->u->skel[stmt].b;
                    stmt = seed_add_skel(p->u, SEED_OP_FIELD_SET, 0U, 0U, base, fsym, rhs);
                } else if (stmt > 0U && stmt < p->u->skel_count &&
                           p->u->skel[stmt].op == SEED_OP_INDEX_GET) {
                    uint32_t arr = p->u->skel[stmt].a;
                    uint32_t idx = p->u->skel[stmt].b;
                    stmt = seed_add_skel(p->u, SEED_OP_INDEX_SET, 0U, 0U, arr, idx, rhs);
                } else {
                    stmt = seed_add_skel(p->u, SEED_OP_ASSIGN, 0U, 0U, stmt, rhs, aln);
                }
            }
        }
        if (head == 0U) {
            head = stmt;
        }
        if (prev != 0U) {
            last = seed_add_skel(p->u, SEED_OP_BLOCK, 0U, 0U, prev, stmt, ln);
            prev = last;
        } else {
            prev = stmt;
            last = stmt;
        }
    }
    match_tok(p, TK_RBRACE);
    p->local_count = saved_locals;
    return last;
}

static bool parse_struct_or_cell(seed_parser_t *p, bool is_pub, bool is_cell64,
                                 uint32_t decl_start) {
    const seed_tok_t *nt = peek(p);
    if (nt->kind != (uint8_t)TK_IDENT) {
        return false;
    }
    if (p->u->type_count >= SEED_MAX_TYPES) {
        seed_add_diag_once(p->u, 603U, nt->line, "cap", "type cap exceeded", "split module");
        return false;
    }
    seed_type_decl_t *td = &p->u->types[p->u->type_count++];
    seed_memset_s(td, 0U, sizeof(*td));
    char name[SEED_MAX_IDENT];
    tok_copy(p, nt, name, sizeof(name));
    td->name_sym = seed_sym_intern(p->u, name);
    td->is_pub = is_pub ? 1U : 0U;
    td->is_cell64 = is_cell64 ? 1U : 0U;
    td->line = nt->line;
    td->src_start = decl_start;
    advance(p);

    if (!match_tok(p, TK_LBRACE)) {
        seed_add_diag(p->u, 105U, nt->line, name, "expected '{'", "add struct body");
        return false;
    }
    while (peek(p)->kind != (uint8_t)TK_RBRACE && peek(p)->kind != (uint8_t)TK_EOF) {
        const seed_tok_t *ft = peek(p);
        if (ft->kind != (uint8_t)TK_IDENT || td->field_count >= SEED_MAX_FIELDS) {
            advance(p);
            continue;
        }
        seed_field_t *f = &td->fields[td->field_count++];
        char fname[SEED_MAX_IDENT];
        tok_copy(p, ft, fname, sizeof(fname));
        f->name_sym = seed_sym_intern(p->u, fname);
        f->line = ft->line;
        advance(p);
        match_tok(p, TK_COLON);
        f->type_ref = parse_type_expr(p, &f->type_kind, &f->bit_width, &f->scale_exp,
                                      &f->elem_kind, &f->elem_width, &f->array_len,
                                      &f->is_secret, &f->is_uniform, &f->is_lane);
        if (f->type_kind != (uint8_t)SEED_TY_VECTOR) {
            f->elem_kind = f->type_kind;
            f->elem_width = f->bit_width;
            f->array_len = 0U;
        }
        match_tok(p, TK_COMMA);
    }
    match_tok(p, TK_RBRACE);
    if (match_kw(p, "invariant")) {
        td->has_inv = 1U;
        td->inv_node = parse_block(p);
    }
    td->src_end = (p->pos > 0U) ? (p->toks[p->pos - 1U].off + p->toks[p->pos - 1U].len) : decl_start;
    return true;
}

static bool parse_fn(seed_parser_t *p, bool is_pub, uint32_t decl_start) {
    const seed_tok_t *nt = peek(p);
    if (nt->kind != (uint8_t)TK_IDENT) {
        return false;
    }
    if (p->u->fn_count >= SEED_MAX_FNS) {
        seed_add_diag_once(p->u, 603U, nt->line, "cap", "fn cap exceeded", "split module");
        return false;
    }
    uint32_t fi = p->u->fn_count++;
    seed_fn_decl_t *fn = &p->u->fns[fi];
    seed_memset_s(fn, 0U, sizeof(*fn));
    char fname[SEED_MAX_IDENT];
    tok_copy(p, nt, fname, sizeof(fname));
    fn->line = nt->line;
    fn->src_start = decl_start;
    fn->is_pub = is_pub ? 1U : 0U;
    advance(p);
    if (match_tok(p, TK_DOT)) {
        fn->recv_sym = seed_sym_intern(p->u, fname);
        if (peek(p)->kind == (uint8_t)TK_IDENT) {
            tok_copy(p, peek(p), fname, sizeof(fname));
            advance(p);
        }
    }
    fn->name_sym = seed_sym_intern(p->u, fname);
    p->cur_fn_idx = fi;
    p->local_count = 0U;

    match_tok(p, TK_LPAREN);
    while (peek(p)->kind != (uint8_t)TK_RPAREN && peek(p)->kind != (uint8_t)TK_EOF) {
        bool is_mut = match_kw(p, "mut");
        const seed_tok_t *pt = peek(p);
        if (pt->kind != (uint8_t)TK_IDENT) {
            advance(p);
            continue;
        }
        char pname[SEED_MAX_IDENT];
        tok_copy(p, pt, pname, sizeof(pname));
        uint32_t pln = pt->line;
        advance(p);
        match_tok(p, TK_COLON);
        uint8_t ty = 0U, bw = 64U, ety = 0U, ebw = 0U, sec = 0U, uni = 0U, lane = 0U;
        int16_t sc = 0;
        uint32_t aux = 0U;
        uint32_t slot = parse_type_expr(p, &ty, &bw, &sc, &ety, &ebw, &aux, &sec, &uni, &lane);
        uint32_t tidx = (ty == SEED_TY_STRUCT || ty == SEED_TY_CELL64)
                            ? aux
                            : UINT32_C(0xFFFFFFFF);
        if (fn->param_count < SEED_MAX_PARAMS) {
            seed_param_t *pr = &fn->params[fn->param_count++];
            pr->name_sym = seed_sym_intern(p->u, pname);
            pr->slot_idx = slot;
            pr->type_idx = tidx;
            pr->is_mut = is_mut ? 1U : 0U;
            pr->is_secret = sec;
            pr->is_uniform = uni;
            pr->is_lane = lane;
            pr->line = pln;
        }
        if (p->local_count < 64U) {
            uint32_t li = p->local_count++;
            seed_strcpy_s(p->locals[li], SEED_MAX_IDENT, pname);
            p->local_secret[li] = sec;
            p->local_uniform[li] = uni;
            p->local_lane[li] = lane;
            p->local_is_mut[li] = is_mut ? 1U : 0U;
            p->local_slot[li] = slot;
            p->local_type_idx[li] = tidx;
        } else {
            seed_add_diag_once(p->u, 603U, pln, "cap", "local cap > 64", "split function");
        }
        match_tok(p, TK_COMMA);
    }
    match_tok(p, TK_RPAREN);

    if (match_kw(p, "needs")) {
        match_tok(p, TK_LBRACK);
        while (peek(p)->kind != (uint8_t)TK_RBRACK && peek(p)->kind != (uint8_t)TK_EOF) {
            const seed_tok_t *et = peek(p);
            if (et->kind == (uint8_t)TK_IDENT) {
                if (tok_eq(p, et, "Observe")) fn->effect_mask |= SEED_EFF_OBSERVE;
                else if (tok_eq(p, et, "Entropy")) fn->effect_mask |= SEED_EFF_ENTROPY;
                else if (tok_eq(p, et, "HostIO")) fn->effect_mask |= SEED_EFF_HOST_IO;
                else if (tok_eq(p, et, "Gpu")) fn->effect_mask |= SEED_EFF_GPU;
                else if (tok_eq(p, et, "Magic")) {
                    fn->effect_mask |= SEED_EFF_MAGIC;
                    advance(p);
                    if (match_tok(p, TK_LPAREN)) {
                        if (peek(p)->kind == (uint8_t)TK_INT) {
                            uint64_t mc = 0U;
                            parse_u64_tok(p, peek(p), &mc);
                            fn->magic_cap = (uint16_t)mc;
                            advance(p);
                        }
                        match_tok(p, TK_RPAREN);
                    }
                    match_tok(p, TK_COMMA);
                    continue;
                }
                else if (tok_eq(p, et, "Erase")) {
                    fn->effect_mask |= SEED_EFF_ERASE;
                    advance(p);
                    if (match_tok(p, TK_LPAREN)) {
                        if (peek(p)->kind == (uint8_t)TK_INT) {
                            uint64_t ec = 0U;
                            parse_u64_tok(p, peek(p), &ec);
                            fn->erase_cap = (ec > UINT64_C(0xFFFFFFFF))
                                                ? UINT32_C(0xFFFFFFFF)
                                                : (uint32_t)ec;
                            advance(p);
                        }
                        match_tok(p, TK_RPAREN);
                    }
                    match_tok(p, TK_COMMA);
                    continue;
                }
                else if (tok_eq(p, et, "Scale")) {
                    fn->effect_mask |= SEED_EFF_SCALE;
                    fn->scale_param_idx = 0xFFU;
                    advance(p);
                    if (match_tok(p, TK_LPAREN)) {
                        if (peek(p)->kind == (uint8_t)TK_INT) {
                            uint64_t sc = 0U;
                            parse_u64_tok(p, peek(p), &sc);
                            fn->scale_depth_max = (sc > 255U) ? 255U : (uint8_t)sc;
                            advance(p);
                        }
                        match_tok(p, TK_RPAREN);
                    }
                    match_tok(p, TK_COMMA);
                    continue;
                }
            }
            advance(p);
            match_tok(p, TK_COMMA);
        }
        match_tok(p, TK_RBRACK);
    }
    if (match_kw(p, "fails")) {
        match_tok(p, TK_LBRACK);
        while (peek(p)->kind != (uint8_t)TK_RBRACK && peek(p)->kind != (uint8_t)TK_EOF) {
            fn->fails_count++;
            advance(p);
            match_tok(p, TK_COMMA);
        }
        match_tok(p, TK_RBRACK);
    }
    if (match_tok(p, TK_ARROW)) {
        uint8_t ty = 0U, bw = 64U, ety = 0U, ebw = 0U, sec = 0U, uni = 0U, lane = 0U;
        int16_t sc = 0;
        uint32_t aux = 0U;
        fn->ret_slot = parse_type_expr(p, &ty, &bw, &sc, &ety, &ebw, &aux, &sec, &uni, &lane);
    }
    fn->body_root = parse_block(p);
    fn->src_end = (p->pos > 0U) ? (p->toks[p->pos - 1U].off + p->toks[p->pos - 1U].len) : decl_start;
    return true;
}

static void skip_balanced_braces(seed_parser_t *p) {
    if (!match_tok(p, TK_LBRACE)) {
        return;
    }
    uint32_t depth = 1U;
    while (depth > 0U && peek(p)->kind != (uint8_t)TK_EOF) {
        const seed_tok_t *t = advance(p);
        if (t->kind == (uint8_t)TK_LBRACE) depth++;
        else if (t->kind == (uint8_t)TK_RBRACE) depth--;
    }
}

static bool has_type_name(const seed_unit_t *u, const char *name) {
    for (uint32_t ti = 0U; ti < u->type_count; ++ti) {
        char tn[SEED_MAX_IDENT];
        seed_sym_read(u, u->types[ti].name_sym, tn, sizeof(tn));
        if (seed_streq(tn, name)) return true;
    }
    return false;
}

static bool has_fn_name(const seed_unit_t *u, const char *name) {
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        if (u->fns[fi].is_test || u->fns[fi].is_prop) continue;
        char fn[SEED_MAX_IDENT];
        seed_sym_read(u, u->fns[fi].name_sym, fn, sizeof(fn));
        if (seed_streq(fn, name)) return true;
    }
    return false;
}

static void tok_copy_unquoted(const seed_parser_t *p, const seed_tok_t *t, char *dst, size_t cap) {
    if (!dst || cap == 0U) return;
    size_t off = (size_t)t->off;
    size_t len = (size_t)t->len;
    if (len >= 2U && p->src[off] == '"' && p->src[off + len - 1U] == '"') {
        off++;
        len -= 2U;
    }
    if (len + 1U > cap) len = cap - 1U;
    for (size_t i = 0U; i < len; ++i) {
        dst[i] = p->src[off + i];
    }
    dst[len] = '\0';
}

static void sanitize_test_ident(const char *prefix, uint32_t idx, const char *raw,
                                char *dst, size_t cap) {
    seed_buf_t b;
    seed_buf_init(&b, dst, cap);
    seed_buf_puts(&b, prefix);
    seed_buf_put_u64(&b, (uint64_t)idx);
    if (raw && raw[0] != '\0') {
        seed_buf_putc(&b, '_');
        for (size_t i = 0U; raw[i] != '\0' && b.len + 2U < cap; ++i) {
            char c = raw[i];
            if (is_alnum(c)) {
                seed_buf_putc(&b, c);
            } else {
                seed_buf_putc(&b, '_');
            }
        }
    }
}

static bool parse_test_or_prop(seed_parser_t *p, bool is_prop, uint32_t kw_line,
                               uint32_t decl_start, bool keep_decl) {
    char raw_name[SEED_MAX_IDENT];
    seed_strcpy_s(raw_name, sizeof(raw_name), is_prop ? "prop" : "test");
    if (peek(p)->kind == (uint8_t)TK_STR) {
        tok_copy_unquoted(p, peek(p), raw_name, sizeof(raw_name));
        advance(p);
    }
    if (!keep_decl) {
        if (match_tok(p, TK_LPAREN)) {
            while (peek(p)->kind != (uint8_t)TK_RPAREN && peek(p)->kind != (uint8_t)TK_EOF) {
                advance(p);
            }
            match_tok(p, TK_RPAREN);
        }
        skip_balanced_braces(p);
        return true;
    }
    if (p->u->fn_count >= SEED_MAX_FNS) {
        seed_add_diag_once(p->u, 603U, kw_line, "cap", "fn cap exceeded", "split module");
        return false;
    }
    uint32_t fi = p->u->fn_count++;
    seed_fn_decl_t *fn = &p->u->fns[fi];
    seed_memset_s(fn, 0U, sizeof(*fn));
    char ident[SEED_MAX_IDENT];
    sanitize_test_ident(is_prop ? "prop_" : "test_", p->u->test_count, raw_name,
                        ident, sizeof(ident));
    fn->name_sym = seed_sym_intern(p->u, ident);
    fn->recv_sym = seed_sym_intern(p->u, raw_name);
    fn->is_pub = 0U;
    fn->is_test = is_prop ? 0U : 1U;
    fn->is_prop = is_prop ? 1U : 0U;
    fn->line = kw_line;
    fn->src_start = decl_start;
    fn->ret_slot = seed_add_slot(p->u, SEED_TY_U64, 64U, 0, 0U, 0U, 0U, kw_line);
    p->u->test_count++;
    p->cur_fn_idx = fi;
    p->local_count = 0U;

    if (match_tok(p, TK_LPAREN)) {
        while (peek(p)->kind != (uint8_t)TK_RPAREN && peek(p)->kind != (uint8_t)TK_EOF) {
            bool is_mut = match_kw(p, "mut");
            const seed_tok_t *pt = peek(p);
            if (pt->kind != (uint8_t)TK_IDENT) {
                advance(p);
                continue;
            }
            char pname[SEED_MAX_IDENT];
            tok_copy(p, pt, pname, sizeof(pname));
            uint32_t pln = pt->line;
            advance(p);
            uint8_t ty = SEED_TY_U64, bw = 64U, ety = 0U, ebw = 0U, sec = 0U, uni = 0U, lane = 0U;
            int16_t sc = 0;
            uint32_t aux = 0U;
            uint32_t slot = 0U;
            if (match_tok(p, TK_COLON)) {
                slot = parse_type_expr(p, &ty, &bw, &sc, &ety, &ebw, &aux, &sec, &uni, &lane);
            } else {
                slot = seed_add_slot(p->u, SEED_TY_U64, 64U, 0, 0U, 0U, 0U, pln);
            }
            uint32_t tidx = (ty == SEED_TY_STRUCT || ty == SEED_TY_CELL64)
                                ? aux
                                : UINT32_C(0xFFFFFFFF);
            if (fn->param_count < SEED_MAX_PARAMS) {
                seed_param_t *pr = &fn->params[fn->param_count++];
                pr->name_sym = seed_sym_intern(p->u, pname);
                pr->slot_idx = slot;
                pr->type_idx = tidx;
                pr->is_mut = is_mut ? 1U : 0U;
                pr->is_secret = sec;
                pr->is_uniform = uni;
                pr->is_lane = lane;
                pr->line = pln;
            }
            if (p->local_count < 64U) {
                uint32_t li = p->local_count++;
                seed_strcpy_s(p->locals[li], SEED_MAX_IDENT, pname);
                p->local_secret[li] = sec;
                p->local_uniform[li] = uni;
                p->local_lane[li] = lane;
                p->local_is_mut[li] = is_mut ? 1U : 0U;
                p->local_slot[li] = slot;
                p->local_type_idx[li] = tidx;
            } else {
                seed_add_diag_once(p->u, 603U, pln, "cap", "local cap > 64", "split function");
            }
            match_tok(p, TK_COMMA);
        }
        match_tok(p, TK_RPAREN);
    }
    fn->body_root = parse_block(p);
    fn->src_end = (p->pos > 0U) ? (p->toks[p->pos - 1U].off + p->toks[p->pos - 1U].len) : decl_start;
    return true;
}

static bool parse_source_into_unit(seed_unit_t *u, const char *src, size_t src_len, bool is_root) {
    if (!u || !src) {
        return false;
    }
    if (is_root && u->skel_count == 0U) {
        u->skel_count = 1U;
    }
    g_parser.src = src;
    g_parser.src_len = src_len;
    g_parser.u = u;
    g_parser.tok_count = 0U;
    g_parser.pos = 0U;
    g_parser.local_count = 0U;
    g_parser.no_struct_lit = false;

    if (!seed_lex(&g_parser)) {
        return false;
    }
    while (peek(&g_parser)->kind != (uint8_t)TK_EOF) {
        if (match_tok(&g_parser, TK_SEMI)) {
            continue;
        }
        if (match_kw(&g_parser, "namespace")) {
            if (peek(&g_parser)->kind == (uint8_t)TK_IDENT) {
                if (is_root) {
                    tok_copy(&g_parser, peek(&g_parser), u->ns_name, sizeof(u->ns_name));
                }
                advance(&g_parser);
            }
            continue;
        }
        if (match_kw(&g_parser, "provide")) {
            if (peek(&g_parser)->kind == (uint8_t)TK_STR) {
                char ipath[96];
                tok_copy_unquoted(&g_parser, peek(&g_parser), ipath, sizeof(ipath));
                if (is_root && u->import_count < 16U) {
                    seed_strcpy_s(u->imports[u->import_count++], 96U, ipath);
                }
                advance(&g_parser);
            }
            continue;
        }
        uint32_t decl_start = peek(&g_parser)->off;
        uint32_t decl_line = peek(&g_parser)->line;
        bool is_pub = false;
        if (match_kw(&g_parser, "pub")) {
            is_pub = true;
        } else {
            (void)match_kw(&g_parser, "priv");
        }
        if (match_kw(&g_parser, "type")) {
            const seed_tok_t *nt = peek(&g_parser);
            if (nt->kind == (uint8_t)TK_IDENT) {
                char name[SEED_MAX_IDENT];
                tok_copy(&g_parser, nt, name, sizeof(name));
                if (!is_root && has_type_name(u, name)) {
                    advance(&g_parser);
                    match_tok(&g_parser, TK_EQ);
                    uint8_t ty = 0U, bw = 64U, ety = 0U, ebw = 0U, sec = 0U, uni = 0U, lane = 0U;
                    int16_t sc = 0;
                    uint32_t aux = 0U;
                    (void)parse_type_expr(&g_parser, &ty, &bw, &sc, &ety, &ebw, &aux,
                                          &sec, &uni, &lane);
                    if (match_kw(&g_parser, "where")) {
                        skip_balanced_braces(&g_parser);
                    }
                    continue;
                }
                if (u->type_count < SEED_MAX_TYPES) {
                    seed_type_decl_t *td = &u->types[u->type_count++];
                    seed_memset_s(td, 0U, sizeof(*td));
                    td->name_sym = seed_sym_intern(u, name);
                    td->is_pub = is_pub ? 1U : 0U;
                    td->is_alias = 1U;
                    td->line = nt->line;
                    td->src_start = decl_start;
                    advance(&g_parser);
                    match_tok(&g_parser, TK_EQ);
                    uint8_t ty = 0U, bw = 64U, ety = 0U, ebw = 0U, sec = 0U, uni = 0U, lane = 0U;
                    int16_t sc = 0;
                    uint32_t aux = 0U;
                    td->alias_slot = parse_type_expr(&g_parser, &ty, &bw, &sc, &ety, &ebw, &aux,
                                                     &sec, &uni, &lane);
                    if (match_kw(&g_parser, "where")) {
                        td->where_node = parse_block(&g_parser);
                    }
                    td->src_end = (g_parser.pos > 0U)
                                      ? (g_parser.toks[g_parser.pos - 1U].off +
                                         g_parser.toks[g_parser.pos - 1U].len)
                                      : decl_start;
                } else {
                    seed_add_diag_once(u, 603U, nt->line, "cap", "type cap exceeded", "split module");
                    return false;
                }
            }
            continue;
        }
        if (match_kw(&g_parser, "struct") || false) {
            const seed_tok_t *nt = peek(&g_parser);
            char name[SEED_MAX_IDENT];
            name[0] = '\0';
            if (nt->kind == (uint8_t)TK_IDENT) tok_copy(&g_parser, nt, name, sizeof(name));
            if (!is_root && name[0] && has_type_name(u, name)) {
                advance(&g_parser);
                skip_balanced_braces(&g_parser);
                if (match_kw(&g_parser, "invariant")) skip_balanced_braces(&g_parser);
                continue;
            }
            if (!parse_struct_or_cell(&g_parser, is_pub, false, decl_start)) return false;
            continue;
        }
        if (match_kw(&g_parser, "cell64")) {
            const seed_tok_t *nt = peek(&g_parser);
            char name[SEED_MAX_IDENT];
            name[0] = '\0';
            if (nt->kind == (uint8_t)TK_IDENT) tok_copy(&g_parser, nt, name, sizeof(name));
            if (!is_root && name[0] && has_type_name(u, name)) {
                advance(&g_parser);
                skip_balanced_braces(&g_parser);
                if (match_kw(&g_parser, "invariant")) skip_balanced_braces(&g_parser);
                continue;
            }
            if (!parse_struct_or_cell(&g_parser, is_pub, true, decl_start)) return false;
            continue;
        }
        if (match_kw(&g_parser, "fn")) {
            const seed_tok_t *nt = peek(&g_parser);
            char name[SEED_MAX_IDENT];
            name[0] = '\0';
            if (nt->kind == (uint8_t)TK_IDENT) tok_copy(&g_parser, nt, name, sizeof(name));
            if (!is_root && name[0] && has_fn_name(u, name)) {
                while (peek(&g_parser)->kind != (uint8_t)TK_LBRACE &&
                       peek(&g_parser)->kind != (uint8_t)TK_EOF) {
                    advance(&g_parser);
                }
                skip_balanced_braces(&g_parser);
                continue;
            }
            if (!parse_fn(&g_parser, is_pub, decl_start)) return false;
            continue;
        }
        if (match_kw(&g_parser, "test")) {
            if (!parse_test_or_prop(&g_parser, false, decl_line, decl_start, is_root)) return false;
            continue;
        }
        if (match_kw(&g_parser, "property")) {
            if (!parse_test_or_prop(&g_parser, true, decl_line, decl_start, is_root)) return false;
            continue;
        }
        if (match_kw(&g_parser, "lean_proj")) {
            if (peek(&g_parser)->kind == (uint8_t)TK_STR) {
                advance(&g_parser);
            }
            if (match_tok(&g_parser, TK_LPAREN)) {
                while (peek(&g_parser)->kind != (uint8_t)TK_RPAREN &&
                       peek(&g_parser)->kind != (uint8_t)TK_EOF) {
                    advance(&g_parser);
                }
                match_tok(&g_parser, TK_RPAREN);
            }
            skip_balanced_braces(&g_parser);
            continue;
        }
        if (peek(&g_parser)->kind == (uint8_t)TK_IDENT) {
            (void)check_banned_ident(&g_parser, peek(&g_parser));
        }
        advance(&g_parser);
    }
    return u->diag_count == 0U;
}

bool seed_parse_source(seed_unit_t *u, const char *src, size_t src_len) {
    if (!u || !src) {
        return false;
    }
    seed_memset_s(u, 0U, sizeof(*u));
    u->skel_count = 1U; /* reserve index 0 as NOP sentinel */
    seed_strcpy_s(u->ns_name, sizeof(u->ns_name), "main");
    bool ok = parse_source_into_unit(u, src, src_len, true);
    seed_sdag_compute_hashes(u);
    return ok && u->diag_count == 0U;
}

/* --- Cross-file import loader (zero heap, static buffers) --- */
#define SEED_IMP_MAX_FILES 32U
#define SEED_IMP_PATH_CAP  256U

static char g_imp_src[SEED_MAX_SRC];
static char g_imp_visited[SEED_IMP_MAX_FILES][SEED_IMP_PATH_CAP];
static uint32_t g_imp_visited_cnt;
static char g_imp_order[SEED_IMP_MAX_FILES][SEED_IMP_PATH_CAP];
static uint32_t g_imp_order_cnt;

static size_t imp_read_file(const char *path, char *buf, size_t cap) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        return 0U;
    }
    size_t n = fread(buf, 1U, cap - 1U, fp);
    fclose(fp);
    buf[n] = '\0';
    return n;
}

static bool imp_file_exists(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        return false;
    }
    fclose(fp);
    return true;
}

static void imp_dirname(const char *path, char *out, size_t cap) {
    size_t len = seed_strlen(path);
    size_t last_slash = 0U;
    bool found = false;
    for (size_t i = 0U; i < len; ++i) {
        if (path[i] == '/') {
            last_slash = i;
            found = true;
        }
    }
    if (!found) {
        seed_strcpy_s(out, cap, ".");
        return;
    }
    if (last_slash == 0U) {
        seed_strcpy_s(out, cap, "/");
        return;
    }
    size_t n = last_slash;
    if (n + 1U > cap) n = cap - 1U;
    for (size_t i = 0U; i < n; ++i) out[i] = path[i];
    out[n] = '\0';
}

static void imp_normalize_path(const char *in, char *out, size_t cap) {
    char segs[32][64];
    uint32_t nsegs = 0U;
    bool abs_p = (in[0] == '/');
    size_t i = 0U;
    while (in[i] != '\0') {
        while (in[i] == '/') i++;
        if (in[i] == '\0') break;
        size_t st = i;
        while (in[i] != '\0' && in[i] != '/') i++;
        size_t slen = i - st;
        if (slen == 1U && in[st] == '.') {
            continue;
        }
        if (slen == 2U && in[st] == '.' && in[st + 1U] == '.') {
            if (nsegs > 0U && !seed_streq(segs[nsegs - 1U], "..")) {
                nsegs--;
            } else if (!abs_p && nsegs < 32U) {
                seed_strcpy_s(segs[nsegs++], 64U, "..");
            }
            continue;
        }
        if (nsegs < 32U) {
            size_t cn = (slen > 63U) ? 63U : slen;
            for (size_t k = 0U; k < cn; ++k) segs[nsegs][k] = in[st + k];
            segs[nsegs][cn] = '\0';
            nsegs++;
        }
    }
    seed_buf_t b;
    seed_buf_init(&b, out, cap);
    if (abs_p) seed_buf_putc(&b, '/');
    for (uint32_t k = 0U; k < nsegs; ++k) {
        if (k > 0U) seed_buf_putc(&b, '/');
        seed_buf_puts(&b, segs[k]);
    }
    if (b.len == 0U) seed_buf_putc(&b, '.');
}

static bool imp_resolve_path(const char *from_file, const char *imp, char *out, size_t cap) {
    char cand[SEED_IMP_PATH_CAP];
    if (imp[0] == '/') {
        imp_normalize_path(imp, cand, sizeof(cand));
        if (imp_file_exists(cand)) {
            seed_strcpy_s(out, cap, cand);
            return true;
        }
        return false;
    }
    char dir[SEED_IMP_PATH_CAP];
    imp_dirname(from_file, dir, sizeof(dir));
    char joined[SEED_IMP_PATH_CAP];
    seed_buf_t b;
    seed_buf_init(&b, joined, sizeof(joined));
    seed_buf_puts(&b, dir);
    if (!seed_streq(dir, "/")) seed_buf_putc(&b, '/');
    seed_buf_puts(&b, imp);
    imp_normalize_path(joined, cand, sizeof(cand));
    if (imp_file_exists(cand)) {
        seed_strcpy_s(out, cap, cand);
        return true;
    }
    /* Portable fallbacks for std/ paths: CWD-relative, parent walk, SEED_HOME */
    imp_normalize_path(imp, cand, sizeof(cand));
    if (imp_file_exists(cand)) {
        seed_strcpy_s(out, cap, cand);
        return true;
    }
    for (uint32_t up = 1U; up <= 6U; ++up) {
        seed_buf_init(&b, joined, sizeof(joined));
        seed_buf_puts(&b, dir);
        for (uint32_t k = 0U; k < up; ++k) {
            seed_buf_puts(&b, "/..");
        }
        seed_buf_putc(&b, '/');
        seed_buf_puts(&b, imp);
        imp_normalize_path(joined, cand, sizeof(cand));
        if (imp_file_exists(cand)) {
            seed_strcpy_s(out, cap, cand);
            return true;
        }
    }
    const char *sh = getenv("SEED_HOME");
    if (sh && sh[0] != '\0') {
        seed_buf_init(&b, joined, sizeof(joined));
        seed_buf_puts(&b, sh);
        seed_buf_putc(&b, '/');
        seed_buf_puts(&b, imp);
        imp_normalize_path(joined, cand, sizeof(cand));
        if (imp_file_exists(cand)) {
            seed_strcpy_s(out, cap, cand);
            return true;
        }
        seed_buf_init(&b, joined, sizeof(joined));
        seed_buf_puts(&b, sh);
        seed_buf_puts(&b, "/share/seed/");
        seed_buf_puts(&b, imp);
        imp_normalize_path(joined, cand, sizeof(cand));
        if (imp_file_exists(cand)) {
            seed_strcpy_s(out, cap, cand);
            return true;
        }
    }
    return false;
}

static bool imp_is_visited(const char *norm_path) {
    for (uint32_t i = 0U; i < g_imp_visited_cnt; ++i) {
        if (seed_streq(g_imp_visited[i], norm_path)) return true;
    }
    return false;
}

static uint32_t imp_scan_top_imports(const char *src, size_t len, char out_imps[16][96]) {
    uint32_t count = 0U;
    uint32_t depth = 0U;
    size_t i = 0U;
    while (i < len) {
        char c = src[i];
        if (c == '/' && i + 1U < len && src[i + 1U] == '/') {
            while (i < len && src[i] != '\n') i++;
            continue;
        }
        if (c == '"') {
            i++;
            while (i < len && src[i] != '"') {
                if (src[i] == '\\' && i + 1U < len) i += 2U;
                else i++;
            }
            if (i < len) i++;
            continue;
        }
        if (c == '{') { depth++; i++; continue; }
        if (c == '}') { if (depth > 0U) depth--; i++; continue; }
        if (depth == 0U && is_alpha(c)) {
            size_t st = i;
            while (i < len && is_alnum(src[i])) i++;
            size_t wlen = i - st;
            if (wlen == 7U && src[st] == 'p' && src[st + 1U] == 'r' && src[st + 2U] == 'o' &&
                src[st + 3U] == 'v' && src[st + 4U] == 'i' && src[st + 5U] == 'd' &&
                src[st + 6U] == 'e') {
                size_t j = i;
                while (j < len && (src[j] == ' ' || src[j] == '\t' || src[j] == '\r')) j++;
                if (j < len && src[j] == '"') {
                    j++;
                    size_t sst = j;
                    while (j < len && src[j] != '"') j++;
                    size_t slen = j - sst;
                    if (count < 16U) {
                        size_t cn = (slen > 95U) ? 95U : slen;
                        for (size_t k = 0U; k < cn; ++k) out_imps[count][k] = src[sst + k];
                        out_imps[count][cn] = '\0';
                        count++;
                    }
                    i = (j < len) ? (j + 1U) : j;
                }
            }
            continue;
        }
        i++;
    }
    return count;
}

static bool imp_collect_dfs(seed_unit_t *u, const char *path, uint32_t depth) {
    if (depth > 16U) {
        seed_add_diag(u, 100U, 0U, "import", "import depth > 16", "flatten provide graph");
        return false;
    }
    char norm[SEED_IMP_PATH_CAP];
    imp_normalize_path(path, norm, sizeof(norm));
    if (imp_is_visited(norm)) {
        return true;
    }
    if (g_imp_visited_cnt >= SEED_IMP_MAX_FILES) {
        seed_add_diag(u, 100U, 0U, "import", "too many imported files", "reduce imports <= 32");
        return false;
    }
    seed_strcpy_s(g_imp_visited[g_imp_visited_cnt++], SEED_IMP_PATH_CAP, norm);

    size_t n = imp_read_file(norm, g_imp_src, sizeof(g_imp_src));
    if (n == 0U) {
        seed_add_diag(u, 100U, 0U, "io", "cannot read file", norm);
        return false;
    }
    char local_imps[16][96];
    uint32_t icnt = imp_scan_top_imports(g_imp_src, n, local_imps);
    for (uint32_t i = 0U; i < icnt; ++i) {
        char resolved[SEED_IMP_PATH_CAP];
        if (!imp_resolve_path(norm, local_imps[i], resolved, sizeof(resolved))) {
            seed_add_diag(u, 100U, 0U, "import", "cannot resolve provide path", local_imps[i]);
            return false;
        }
        if (!imp_collect_dfs(u, resolved, depth + 1U)) {
            return false;
        }
    }
    if (g_imp_order_cnt < SEED_IMP_MAX_FILES) {
        seed_strcpy_s(g_imp_order[g_imp_order_cnt++], SEED_IMP_PATH_CAP, norm);
    }
    return true;
}

bool seed_parse_file_with_imports(seed_unit_t *u, const char *path) {
    if (!u || !path) {
        return false;
    }
    seed_memset_s(u, 0U, sizeof(*u));
    u->skel_count = 1U;
    seed_strcpy_s(u->ns_name, sizeof(u->ns_name), "main");
    g_imp_visited_cnt = 0U;
    g_imp_order_cnt = 0U;

    if (!imp_collect_dfs(u, path, 0U)) {
        return false;
    }
    bool ok = true;
    for (uint32_t i = 0U; i < g_imp_order_cnt; ++i) {
        bool is_root = (i + 1U == g_imp_order_cnt);
        size_t n = imp_read_file(g_imp_order[i], g_imp_src, sizeof(g_imp_src));
        if (n == 0U) {
            seed_add_diag(u, 100U, 0U, "io", "cannot read file", g_imp_order[i]);
            ok = false;
            break;
        }
        if (!parse_source_into_unit(u, g_imp_src, n, is_root)) {
            ok = false;
            break;
        }
    }
    seed_sdag_compute_hashes(u);
    return ok && u->diag_count == 0U;
}

static void emit_prim_bw(seed_buf_t *out, uint8_t ty, uint8_t bw) {
    if (ty == (uint8_t)SEED_TY_BOOL) { seed_buf_puts(out, "bool"); return; }
    if (ty == (uint8_t)SEED_TY_R4) { seed_buf_puts(out, "R4"); return; }
    bool is_u = (ty == SEED_TY_U8 || ty == SEED_TY_U16 || ty == SEED_TY_U32 ||
                 ty == SEED_TY_U64 || ty == SEED_TY_U128 || ty == SEED_TY_GROUPBITS ||
                 ty == SEED_TY_SECRET);
    seed_buf_putc(out, is_u ? 'u' : 'i');
    if (bw == 8U) seed_buf_puts(out, "8");
    else if (bw == 16U) seed_buf_puts(out, "16");
    else if (bw == 32U) seed_buf_puts(out, "32");
    else if (bw == 128U) seed_buf_puts(out, "128");
    else seed_buf_puts(out, "64");
}

static void emit_type_slot_seed(const seed_unit_t *u, uint32_t slot_idx, seed_buf_t *out) {
    if (!u || slot_idx >= u->slot_count) {
        seed_buf_puts(out, "i64");
        return;
    }
    const seed_slot_rec_t *s = &u->slots[slot_idx];
    switch ((seed_ty_kind_t)s->type_kind) {
    case SEED_TY_U8:   seed_buf_puts(out, "u8"); return;
    case SEED_TY_I8:   seed_buf_puts(out, "i8"); return;
    case SEED_TY_U16:  seed_buf_puts(out, "u16"); return;
    case SEED_TY_I16:  seed_buf_puts(out, "i16"); return;
    case SEED_TY_U32:  seed_buf_puts(out, "u32"); return;
    case SEED_TY_I32:  seed_buf_puts(out, "i32"); return;
    case SEED_TY_U64:  seed_buf_puts(out, "u64"); return;
    case SEED_TY_I64:  seed_buf_puts(out, "i64"); return;
    case SEED_TY_U128: seed_buf_puts(out, "u128"); return;
    case SEED_TY_I128: seed_buf_puts(out, "i128"); return;
    case SEED_TY_BOOL: seed_buf_puts(out, "bool"); return;
    case SEED_TY_R4: seed_buf_puts(out, "R4"); return;
    case SEED_TY_INTERVAL64: seed_buf_puts(out, "Interval64"); return;
    case SEED_TY_EXT_F32: seed_buf_puts(out, "ext_f32"); return;
    case SEED_TY_EXT_F64: seed_buf_puts(out, "ext_f64"); return;
    case SEED_TY_SCALED:
        seed_buf_puts(out, "Scaled<");
        emit_prim_bw(out, SEED_TY_I64, s->bit_width > 0U ? s->bit_width : 64U);
        seed_buf_puts(out, ", ");
        seed_buf_put_i64(out, (int64_t)s->scale_exp);
        seed_buf_putc(out, '>');
        return;
    case SEED_TY_PERIOD:
        seed_buf_puts(out, "Period<i64, ");
        seed_buf_put_i64(out, (int64_t)s->scale_exp);
        seed_buf_puts(out, ", ");
        seed_buf_put_i64(out, (int64_t)(int8_t)(s->aux & 0xFFU));
        seed_buf_puts(out, ", ");
        seed_buf_put_i64(out, (int64_t)(int8_t)((s->aux >> 8U) & 0xFFU));
        seed_buf_puts(out, ", ");
        seed_buf_put_i64(out, (int64_t)(int8_t)((s->aux >> 16U) & 0xFFU));
        seed_buf_putc(out, '>');
        return;
    case SEED_TY_GAUGE:
        seed_buf_puts(out, "GaugeConst<");
        seed_buf_puts(out, (s->aux == SEED_GAUGE_LOG2PI) ? "Log2Pi" : "EulerGamma");
        seed_buf_puts(out, ", ");
        seed_buf_put_i64(out, (int64_t)s->scale_exp);
        seed_buf_putc(out, '>');
        return;
    case SEED_TY_VECTOR:
        seed_buf_puts(out, "Vector<");
        emit_prim_bw(out, s->pad0 > 0U ? s->pad0 : SEED_TY_U8, s->bit_width > 0U ? s->bit_width : 8U);
        seed_buf_puts(out, ", ");
        seed_buf_put_u64(out, (uint64_t)(s->aux > 0U ? s->aux : 1U));
        seed_buf_putc(out, '>');
        return;
    case SEED_TY_SLICE:
        seed_buf_puts(out, "Slice<");
        emit_prim_bw(out, s->pad0 > 0U ? s->pad0 : SEED_TY_U8, s->bit_width > 0U ? s->bit_width : 8U);
        seed_buf_putc(out, '>');
        return;
    case SEED_TY_ARENA:
        seed_buf_puts(out, "Arena<");
        seed_buf_put_u64(out, (uint64_t)(s->aux > 0U ? s->aux : 1U));
        seed_buf_putc(out, '>');
        return;
    case SEED_TY_SECRET:
        seed_buf_puts(out, "Secret<i64>");
        return;
    case SEED_TY_UNIFORM:
        seed_buf_puts(out, "Uniform<bool>");
        return;
    case SEED_TY_LANE:
        seed_buf_puts(out, "Lane<bool>");
        return;
    case SEED_TY_FIN:
        seed_buf_puts(out, "Fin<");
        seed_buf_put_u64(out, (uint64_t)(s->aux > 0U ? s->aux : 1U));
        seed_buf_putc(out, '>');
        return;
    case SEED_TY_SHIFT:
        seed_buf_puts(out, "Shift<");
        seed_buf_put_u64(out, (uint64_t)(s->aux > 0U ? s->aux : 64U));
        seed_buf_putc(out, '>');
        return;
    case SEED_TY_SUPERPOS: {
        static const char *kBasis[5] = {"Time", "Walsh", "GaussV", "Lifting", "HoloAME46"};
        static const char *kRing[3] = {"Int", "Zi", "Zw"};
        uint32_t bi = (uint32_t)(s->basis_ring >> 4U);
        uint32_t ri = (uint32_t)(s->basis_ring & 0xFU);
        seed_buf_puts(out, "Superpos<");
        seed_buf_puts(out, bi < 5U ? kBasis[bi] : "Walsh");
        seed_buf_puts(out, ", ");
        seed_buf_put_u64(out, (uint64_t)(s->aux > 0U ? s->aux : 4U));
        seed_buf_puts(out, ", ");
        seed_buf_puts(out, ri < 3U ? kRing[ri] : "Int");
        seed_buf_putc(out, '>');
        return;
    }
    case SEED_TY_PROJECTIVE:
        seed_buf_puts(out, "Projective<i64>");
        return;
    case SEED_TY_DYADIC:
        seed_buf_puts(out, "Dyadic<0>");
        return;
    case SEED_TY_GROUPBITS:
        seed_buf_puts(out, "GroupBits<");
        seed_buf_put_u64(out, (uint64_t)(s->aux > 0U ? s->aux : 64U));
        seed_buf_puts(out, ", GF2>");
        return;
    case SEED_TY_STRUCT:
    case SEED_TY_CELL64: {
        char tn[SEED_MAX_IDENT];
        if (u->type_count > 0U && s->aux < u->type_count) {
            seed_sym_read(u, u->types[s->aux].name_sym, tn, sizeof(tn));
        } else {
            seed_sym_read(u, s->aux, tn, sizeof(tn));
        }
        seed_buf_puts(out, tn[0] ? tn : "i64");
        return;
    }
    default:
        seed_buf_puts(out, "i64");
        return;
    }
}

static void emit_bvar_seed(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t lidx,
                           seed_buf_t *out) {
    if (fn && lidx < fn->param_count) {
        char pn[SEED_MAX_IDENT];
        seed_sym_read(u, fn->params[lidx].name_sym, pn, sizeof(pn));
        seed_buf_puts(out, pn);
    } else {
        seed_buf_putc(out, 'v');
        seed_buf_put_u64(out, (uint64_t)lidx);
    }
}

static void emit_stmt_seed(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t node,
                           seed_buf_t *out, uint32_t indent, uint32_t depth);

static void emit_indent(seed_buf_t *out, uint32_t indent) {
    for (uint32_t i = 0U; i < indent; ++i) seed_buf_puts(out, "    ");
}

static void emit_stmt_seed(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t node,
                           seed_buf_t *out, uint32_t indent, uint32_t depth);

static void emit_expr_seed(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t node,
                           seed_buf_t *out, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 256U) {
        seed_buf_putc(out, '0');
        return;
    }
    const seed_skel_node_t *n = &u->skel[node];
    switch ((seed_op_t)n->op) {
    case SEED_OP_NOP:
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        return;
    case SEED_OP_CONST: {
        uint64_t v = (uint64_t)n->a | ((uint64_t)n->b << 32U);
        seed_buf_put_u64(out, v);
        return;
    }
    case SEED_OP_BOOL:
        seed_buf_puts(out, n->a ? "true" : "false");
        return;
    case SEED_OP_BVAR:
        emit_bvar_seed(u, fn, n->a, out);
        return;
    case SEED_OP_FN_REF: {
        char rn[SEED_MAX_IDENT];
        seed_sym_read(u, n->a, rn, sizeof(rn));
        if (seed_streq(rn, "Superpos")) {
            seed_buf_puts(out, "Superpos<Walsh, ");
            seed_buf_put_u64(out, (uint64_t)(n->b > 0U ? n->b : 4U));
            seed_buf_puts(out, ", Int>");
        } else {
            seed_buf_puts(out, rn);
        }
        return;
    }
    case SEED_OP_NEG:
        seed_buf_puts(out, "(-");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_BNOT:
        seed_buf_puts(out, "(~");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_LNOT:
        seed_buf_puts(out, "(!");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_CLZ:
        seed_buf_puts(out, "clz(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_CTZ:
        seed_buf_puts(out, "ctz(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_POPCNT:
        seed_buf_puts(out, "popcnt(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_ROTL:
        seed_buf_puts(out, "rotl(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_ROTR:
        seed_buf_puts(out, "rotr(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SELECT:
        seed_buf_puts(out, "select(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SLICE_LEN:
        seed_buf_puts(out, "slice_len(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SLICE_SUB:
        seed_buf_puts(out, "subslice(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SLICE_FROM:
        seed_buf_puts(out, "slice_of(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SLICE_COPY: {
        seed_buf_puts(out, "slice_copy(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        uint32_t cur = n->b;
        for (uint32_t ai = 0U; ai < 4U; ++ai) {
            seed_buf_puts(out, ", ");
            if (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_ARG) {
                emit_expr_seed(u, fn, u->skel[cur].a, out, depth + 1U);
                cur = u->skel[cur].b;
            } else {
                seed_buf_putc(out, '0');
                cur = 0U;
            }
        }
        seed_buf_putc(out, ')');
        return;
    }
    case SEED_OP_SLICE_LOAD_U32:
        seed_buf_puts(out, "slice_load_u32_le(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SLICE_LOAD_U64:
        seed_buf_puts(out, "slice_load_u64_le(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SLICE_STORE_U32:
        seed_buf_puts(out, "slice_store_u32_le(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SLICE_STORE_U64:
        seed_buf_puts(out, "slice_store_u64_le(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_R4_PACK: {
        seed_buf_puts(out, "r4_pack(");
        uint32_t cur = n->a;
        for (uint32_t ai = 0U; ai < 4U; ++ai) {
            if (ai > 0U) seed_buf_puts(out, ", ");
            if (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_ARG) {
                emit_expr_seed(u, fn, u->skel[cur].a, out, depth + 1U);
                cur = u->skel[cur].b;
            } else {
                seed_buf_putc(out, '0');
                cur = 0U;
            }
        }
        seed_buf_putc(out, ')');
        return;
    }
    case SEED_OP_R4_LANE:
        seed_buf_puts(out, "r4_lane(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_R4_ADD:
        seed_buf_puts(out, "r4_add(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_R4_XOR:
        seed_buf_puts(out, "r4_xor(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_R4_ROTL:
        seed_buf_puts(out, "r4_rotl(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_R4_ROTR:
        seed_buf_puts(out, "r4_rotr(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_R4_SHUF:
        seed_buf_puts(out, "r4_shuf(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_R4_LOAD:
        seed_buf_puts(out, "r4_load(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_R4_STORE:
        seed_buf_puts(out, "r4_store(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_ASHR:
        seed_buf_puts(out, "ashr(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SYM_SHR:
        seed_buf_puts(out, "sym_shr(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_MUL_SHR:
        seed_buf_puts(out, "mul_shr(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_PERIOD_MUL:
        seed_buf_puts(out, "period_mul(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_OBSERVE_PERIOD:
        seed_buf_puts(out, "observe_period(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_UNCOMPUTE:
        seed_buf_puts(out, "uncompute(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_GAUGE_READ:
        seed_buf_puts(out, "gauge_const(");
        seed_buf_puts(out, (n->a == SEED_GAUGE_LOG2PI) ? "Log2Pi" : "EulerGamma");
        seed_buf_puts(out, ", ");
        seed_buf_put_i64(out, (int64_t)(int32_t)n->b);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_RESCALE:
        seed_buf_puts(out, "rescale(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        seed_buf_put_i64(out, (int64_t)(int32_t)n->b);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_CONVOLVE:
        seed_buf_puts(out, "convolve(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_MUX:
        seed_buf_puts(out, "mux(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_OBSERVE:
        seed_buf_puts(out, "observe(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_ASSERT_EQ:
        seed_buf_puts(out, "assert_eq(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ", ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_STRUCT_LIT: {
        char tname[SEED_MAX_IDENT];
        seed_sym_read(u, n->a, tname, sizeof(tname));
        seed_buf_puts(out, tname);
        seed_buf_puts(out, " { ");
        uint32_t cur = n->b;
        uint32_t idx = 0U;
        while (cur > 0U && cur < u->skel_count && idx < n->c && idx < 64U) {
            if (idx > 0U) seed_buf_puts(out, ", ");
            char fname[SEED_MAX_IDENT];
            seed_sym_read(u, u->skel[cur].c, fname, sizeof(fname));
            seed_buf_puts(out, fname);
            seed_buf_puts(out, ": ");
            emit_expr_seed(u, fn, u->skel[cur].a, out, depth + 1U);
            cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
            idx++;
        }
        seed_buf_puts(out, " }");
        return;
    }
    case SEED_OP_MATCH: {
        seed_buf_puts(out, "match ");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " { ");
        uint32_t cur = n->b;
        uint32_t idx = 0U;
        while (cur > 0U && cur < u->skel_count && idx < 64U) {
            const seed_skel_node_t *arm = &u->skel[cur];
            if (arm->op != SEED_OP_MATCH_ARM) break;
            if (idx > 0U) seed_buf_puts(out, ", ");
            if (arm->flags & 1U) {
                seed_buf_putc(out, '_');
            } else if (arm->flags & 2U) {
                seed_buf_puts(out, arm->a ? "true" : "false");
            } else if (arm->flags & 4U) {
                seed_buf_putc(out, '-');
                seed_buf_put_u64(out, (uint64_t)arm->a);
            } else if (arm->flags & 8U) {
                emit_expr_seed(u, fn, arm->a, out, depth + 1U);
            } else {
                seed_buf_put_u64(out, (uint64_t)arm->a);
            }
            seed_buf_puts(out, " => ");
            emit_expr_seed(u, fn, arm->b, out, depth + 1U);
            cur = arm->c;
            idx++;
        }
        seed_buf_puts(out, " }");
        return;
    }
    case SEED_OP_BARRIER:
        seed_buf_puts(out, "barrier(");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_ENTROPY:
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ".next_u64()");
        return;
    case SEED_OP_SUPERPOS_UNIFORM:
        if (n->a > 0U && n->a < u->skel_count && u->skel[n->a].op == SEED_OP_FN_REF) {
            emit_expr_seed(u, fn, n->a, out, depth + 1U);
        } else {
            seed_buf_puts(out, "Superpos<Walsh, ");
            seed_buf_put_u64(out, (uint64_t)(n->a > 0U ? n->a : 4U));
            seed_buf_puts(out, ", Int>");
        }
        seed_buf_puts(out, ".uniform(");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SUPERPOS_PROJ:
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ".project(");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_LIFT3_FWD:
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ".to_lifting(");
        if (n->b != 0U) emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_LIFT3_INV:
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ".inv_lifting(");
        if (n->b != 0U) emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_FWHT_STEP:
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ".fwht(");
        if (n->b != 0U) emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_FIELD_GET: {
        char fname[SEED_MAX_IDENT];
        seed_sym_read(u, n->b, fname, sizeof(fname));
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, '.');
        seed_buf_puts(out, fname);
        return;
    }
    case SEED_OP_INDEX_GET:
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, '[');
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ']');
        return;
    case SEED_OP_ARRAY_LIT:
        seed_buf_putc(out, '[');
        if (n->c == 1U) {
            emit_expr_seed(u, fn, n->a, out, depth + 1U);
            seed_buf_puts(out, "; ");
            seed_buf_put_u64(out, (uint64_t)n->b);
        } else {
            uint32_t cur = n->a;
            uint32_t idx = 0U;
            while (cur > 0U && cur < u->skel_count && idx < n->b && idx < 64U) {
                if (idx > 0U) seed_buf_puts(out, ", ");
                emit_expr_seed(u, fn, u->skel[cur].a, out, depth + 1U);
                cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
                idx++;
            }
        }
        seed_buf_putc(out, ']');
        return;
    case SEED_OP_CALL: {
        char cname[SEED_MAX_IDENT];
        seed_sym_read(u, n->a, cname, sizeof(cname));
        seed_buf_puts(out, cname);
        seed_buf_putc(out, '(');
        uint32_t cur = n->b;
        uint32_t idx = 0U;
        while (cur > 0U && cur < u->skel_count && idx < 16U) {
            if (idx > 0U) seed_buf_puts(out, ", ");
            if (u->skel[cur].op == SEED_OP_ARG) {
                emit_expr_seed(u, fn, u->skel[cur].a, out, depth + 1U);
                cur = u->skel[cur].b;
            } else {
                emit_expr_seed(u, fn, cur, out, depth + 1U);
                cur = 0U;
            }
            idx++;
        }
        seed_buf_putc(out, ')');
        return;
    }
    case SEED_OP_IF: {
        uint32_t el = n->c & 0xFFFFU;
        seed_buf_puts(out, "if ");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " { ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, " }");
        if (el != 0U) {
            seed_buf_puts(out, " else { ");
            emit_expr_seed(u, fn, el, out, depth + 1U);
            seed_buf_puts(out, " }");
        }
        return;
    }
    case SEED_OP_ADD:
    case SEED_OP_ADD_WRAP:
    case SEED_OP_ADD_SAT:
    case SEED_OP_SUB:
    case SEED_OP_SUB_WRAP:
    case SEED_OP_SUB_SAT:
    case SEED_OP_MUL:
    case SEED_OP_MUL_WRAP:
    case SEED_OP_BAND:
    case SEED_OP_BOR:
    case SEED_OP_BXOR:
    case SEED_OP_SHL:
    case SEED_OP_SHR:
    case SEED_OP_CMP_EQ:
    case SEED_OP_CMP_NE:
    case SEED_OP_CMP_LT:
    case SEED_OP_CMP_LE:
    case SEED_OP_CMP_GT:
    case SEED_OP_CMP_GE:
    case SEED_OP_LAND:
    case SEED_OP_LOR: {
        const char *op = "+";
        switch ((seed_op_t)n->op) {
        case SEED_OP_ADD:      op = " + "; break;
        case SEED_OP_ADD_WRAP: op = " wrap+ "; break;
        case SEED_OP_ADD_SAT:  op = " sat+ "; break;
        case SEED_OP_SUB:      op = " - "; break;
        case SEED_OP_SUB_WRAP: op = " wrap- "; break;
        case SEED_OP_SUB_SAT:  op = " sat- "; break;
        case SEED_OP_MUL:      op = " * "; break;
        case SEED_OP_MUL_WRAP: op = " wrap* "; break;
        case SEED_OP_BAND:     op = " & "; break;
        case SEED_OP_BOR:      op = " | "; break;
        case SEED_OP_BXOR:     op = " ^ "; break;
        case SEED_OP_SHL:      op = " << "; break;
        case SEED_OP_SHR:      op = " >> "; break;
        case SEED_OP_CMP_EQ:   op = " == "; break;
        case SEED_OP_CMP_NE:   op = " != "; break;
        case SEED_OP_CMP_LT:   op = " < "; break;
        case SEED_OP_CMP_LE:   op = " <= "; break;
        case SEED_OP_CMP_GT:   op = " > "; break;
        case SEED_OP_CMP_GE:   op = " >= "; break;
        case SEED_OP_LAND:     op = " && "; break;
        case SEED_OP_LOR:      op = " || "; break;
        default: break;
        }
        seed_buf_putc(out, '(');
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, op);
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    }
    case SEED_OP_BLOCK: {
        uint32_t stmts[256];
        uint32_t cnt = 0U;
        uint32_t cur = node;
        while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK && cnt < 255U) {
            stmts[cnt++] = u->skel[cur].b;
            cur = u->skel[cur].a;
        }
        stmts[cnt++] = cur;
        if (cnt == 1U) {
            emit_expr_seed(u, fn, stmts[0], out, depth + 1U);
            return;
        }
        seed_buf_puts(out, "{\n");
        for (uint32_t si = cnt; si > 0U; --si) {
            emit_stmt_seed(u, fn, stmts[si - 1U], out, 2U, depth + 1U);
        }
        seed_buf_putc(out, '}');
        return;
    }
    default:
        seed_buf_putc(out, '0');
        return;
    }
}

static void emit_stmt_seed(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t node,
                           seed_buf_t *out, uint32_t indent, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 256U) {
        return;
    }
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_BLOCK) {
        uint32_t stmts[256];
        uint32_t cnt = 0U;
        uint32_t cur = node;
        while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK && cnt < 255U) {
            stmts[cnt++] = u->skel[cur].b;
            cur = u->skel[cur].a;
        }
        stmts[cnt++] = cur;
        for (uint32_t si = cnt; si > 0U; --si) {
            emit_stmt_seed(u, fn, stmts[si - 1U], out, indent, depth + 1U);
        }
        return;
    }
    emit_indent(out, indent);
    if (n->op == SEED_OP_LET) {
        seed_buf_puts(out, (n->flags & 1U) ? "let mut v" : "let v");
        seed_buf_put_u64(out, (uint64_t)n->a);
        if (n->slot_idx > 0U && n->slot_idx < u->slot_count) {
            seed_buf_puts(out, ": ");
            emit_type_slot_seed(u, n->slot_idx, out);
        }
        seed_buf_puts(out, " = ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, '\n');
        return;
    }
    if (n->op == SEED_OP_ASSIGN) {
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " = ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, '\n');
        return;
    }
    if (n->op == SEED_OP_FIELD_SET) {
        char fname[SEED_MAX_IDENT];
        seed_sym_read(u, n->b, fname, sizeof(fname));
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, '.');
        seed_buf_puts(out, fname);
        seed_buf_puts(out, " = ");
        emit_expr_seed(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, '\n');
        return;
    }
    if (n->op == SEED_OP_INDEX_SET) {
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, '[');
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, "] = ");
        emit_expr_seed(u, fn, n->c, out, depth + 1U);
        seed_buf_putc(out, '\n');
        return;
    }
    if (n->op == SEED_OP_PROVIDE_SCOPE) {
        char cname[SEED_MAX_IDENT];
        seed_sym_read(u, n->a, cname, sizeof(cname));
        seed_buf_puts(out, "provide ");
        seed_buf_puts(out, cname);
        seed_buf_puts(out, " = ");
        emit_expr_seed(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, " {\n");
        emit_stmt_seed(u, fn, n->c, out, indent + 1U, depth + 1U);
        emit_indent(out, indent);
        seed_buf_puts(out, "}\n");
        return;
    }
    if (n->op == SEED_OP_STEP) {
        uint32_t lv = n->c & 0xFFFFU;
        uint32_t where_expr = 0U;
        uint32_t body_node = n->b;
        if ((n->flags & 2U) != 0U && n->b > 0U && n->b < u->skel_count &&
            u->skel[n->b].op == SEED_OP_ARG) {
            where_expr = u->skel[n->b].a;
            body_node = u->skel[n->b].b;
        }
        seed_buf_puts(out, "step(");
        seed_buf_put_u64(out, (uint64_t)n->a);
        if ((n->flags & 1U) != 0U && n->slot_idx > 0U) {
            seed_buf_puts(out, ", ");
            emit_expr_seed(u, fn, n->slot_idx, out, depth + 1U);
        }
        seed_buf_puts(out, ") v");
        seed_buf_put_u64(out, (uint64_t)lv);
        if (where_expr > 0U) {
            seed_buf_puts(out, " where ");
            emit_expr_seed(u, fn, where_expr, out, depth + 1U);
        }
        seed_buf_puts(out, " {\n");
        emit_stmt_seed(u, fn, body_node, out, indent + 1U, depth + 1U);
        emit_indent(out, indent);
        seed_buf_puts(out, "}\n");
        return;
    }
    if (n->op == SEED_OP_IF) {
        uint32_t el = n->c & 0xFFFFU;
        seed_buf_puts(out, "if ");
        emit_expr_seed(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " {\n");
        emit_stmt_seed(u, fn, n->b, out, indent + 1U, depth + 1U);
        emit_indent(out, indent);
        if (el != 0U) {
            seed_buf_puts(out, "} else {\n");
            emit_stmt_seed(u, fn, el, out, indent + 1U, depth + 1U);
            emit_indent(out, indent);
        }
        seed_buf_puts(out, "}\n");
        return;
    }
    emit_expr_seed(u, fn, node, out, depth + 1U);
    seed_buf_putc(out, '\n');
}

bool seed_lens_emit_type_decl(const seed_unit_t *u, uint32_t ti, seed_buf_t *out) {
    if (!u || !out || ti >= u->type_count) {
        return false;
    }
    const seed_type_decl_t *td = &u->types[ti];
    char tn[SEED_MAX_IDENT];
    seed_sym_read(u, td->name_sym, tn, sizeof(tn));
    seed_buf_puts(out, td->is_pub ? "pub " : "priv ");
    if (td->is_alias) {
        seed_buf_puts(out, "type ");
        seed_buf_puts(out, tn);
        seed_buf_puts(out, " = ");
        emit_type_slot_seed(u, td->alias_slot, out);
        seed_buf_putc(out, '\n');
        return !out->overflow;
    }
    seed_buf_puts(out, td->is_cell64 ? "cell64 " : "struct ");
    seed_buf_puts(out, tn);
    seed_buf_puts(out, " {\n");
    for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
        const seed_field_t *f = &td->fields[fi];
        char fn[SEED_MAX_IDENT];
        seed_sym_read(u, f->name_sym, fn, sizeof(fn));
        seed_buf_puts(out, "    ");
        seed_buf_puts(out, fn);
        seed_buf_puts(out, ": ");
        if (f->type_kind == (uint8_t)SEED_TY_VECTOR) {
            seed_buf_puts(out, "Vector<");
            emit_prim_bw(out, f->elem_kind, f->elem_width);
            seed_buf_puts(out, ", ");
            seed_buf_put_u64(out, (uint64_t)(f->array_len > 0U ? f->array_len : 1U));
            seed_buf_putc(out, '>');
        } else if (f->type_kind == (uint8_t)SEED_TY_SCALED) {
            seed_buf_puts(out, "Scaled<");
            emit_prim_bw(out, SEED_TY_I64, f->bit_width > 0U ? f->bit_width : 64U);
            seed_buf_puts(out, ", ");
            seed_buf_put_i64(out, (int64_t)f->scale_exp);
            seed_buf_putc(out, '>');
        } else if (f->type_kind == (uint8_t)SEED_TY_BOOL) {
            seed_buf_puts(out, "bool");
        } else if (f->type_kind == (uint8_t)SEED_TY_R4) {
            seed_buf_puts(out, "R4");
        } else {
            emit_prim_bw(out, f->type_kind, f->bit_width);
        }
        seed_buf_putc(out, '\n');
    }
    seed_buf_puts(out, "}\n");
    return !out->overflow;
}

bool seed_lens_emit_fn_decl(const seed_unit_t *u, uint32_t fi, seed_buf_t *out) {
    if (!u || !out || fi >= u->fn_count) {
        return false;
    }
    const seed_fn_decl_t *fn = &u->fns[fi];
    if (fn->is_test || fn->is_prop) {
        char dname[SEED_MAX_IDENT];
        seed_sym_read(u, fn->recv_sym, dname, sizeof(dname));
        seed_buf_puts(out, fn->is_prop ? "property \"" : "test \"");
        seed_buf_puts(out, dname[0] ? dname : "unnamed");
        seed_buf_putc(out, '"');
        if (fn->is_prop) {
            seed_buf_puts(out, " (");
            for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
                const seed_param_t *p = &fn->params[pi];
                char pn[SEED_MAX_IDENT];
                seed_sym_read(u, p->name_sym, pn, sizeof(pn));
                if (pi > 0U) seed_buf_puts(out, ", ");
                seed_buf_puts(out, pn);
                seed_buf_puts(out, ": ");
                emit_type_slot_seed(u, p->slot_idx, out);
            }
            seed_buf_putc(out, ')');
        }
        seed_buf_puts(out, " {\n");
        emit_stmt_seed(u, fn, fn->body_root, out, 1U, 0U);
        seed_buf_puts(out, "}\n");
        return !out->overflow;
    }
    char fname[SEED_MAX_IDENT];
    seed_sym_read(u, fn->name_sym, fname, sizeof(fname));
    seed_buf_puts(out, fn->is_pub ? "pub fn " : "priv fn ");
    seed_buf_puts(out, fname);
    seed_buf_putc(out, '(');
    for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
        const seed_param_t *p = &fn->params[pi];
        char pn[SEED_MAX_IDENT];
        seed_sym_read(u, p->name_sym, pn, sizeof(pn));
        if (pi > 0U) seed_buf_puts(out, ", ");
        if (p->is_mut) seed_buf_puts(out, "mut ");
        seed_buf_puts(out, pn);
        seed_buf_puts(out, ": ");
        emit_type_slot_seed(u, p->slot_idx, out);
    }
    seed_buf_putc(out, ')');
    if (fn->effect_mask != 0U) {
        seed_buf_puts(out, " needs [");
        bool first = true;
        if (fn->effect_mask & SEED_EFF_OBSERVE) { seed_buf_puts(out, "Observe"); first = false; }
        if (fn->effect_mask & SEED_EFF_MAGIC) {
            if (!first) seed_buf_puts(out, ", ");
            seed_buf_puts(out, "Magic(");
            seed_buf_put_u64(out, (uint64_t)fn->magic_cap);
            seed_buf_putc(out, ')');
            first = false;
        }
        if (fn->effect_mask & SEED_EFF_ENTROPY) {
            if (!first) seed_buf_puts(out, ", ");
            seed_buf_puts(out, "Entropy");
            first = false;
        }
        if (fn->effect_mask & SEED_EFF_HOST_IO) {
            if (!first) seed_buf_puts(out, ", ");
            seed_buf_puts(out, "HostIO");
            first = false;
        }
        if (fn->effect_mask & SEED_EFF_GPU) {
            if (!first) seed_buf_puts(out, ", ");
            seed_buf_puts(out, "Gpu");
            first = false;
        }
        if (fn->effect_mask & SEED_EFF_ERASE) {
            if (!first) seed_buf_puts(out, ", ");
            seed_buf_puts(out, "Erase(");
            seed_buf_put_u64(out, (uint64_t)fn->erase_cap);
            seed_buf_putc(out, ')');
            first = false;
        }
        if (fn->effect_mask & SEED_EFF_SCALE) {
            if (!first) seed_buf_puts(out, ", ");
            seed_buf_puts(out, "Scale(");
            seed_buf_put_u64(out, (uint64_t)fn->scale_depth_max);
            seed_buf_putc(out, ')');
        }
        seed_buf_putc(out, ']');
    }
    seed_buf_puts(out, " -> ");
    emit_type_slot_seed(u, fn->ret_slot, out);
    seed_buf_puts(out, " {\n");
    emit_stmt_seed(u, fn, fn->body_root, out, 1U, 0U);
    seed_buf_puts(out, "}\n");
    return !out->overflow;
}

bool seed_lens_emit_seed(const seed_unit_t *u, seed_buf_t *out) {
    if (!u || !out) {
        return false;
    }
    seed_buf_puts(out, "namespace ");
    seed_buf_puts(out, u->ns_name[0] ? u->ns_name : "main");
    seed_buf_puts(out, "\n\n");
    for (uint32_t ii = 0U; ii < u->import_count; ++ii) {
        seed_buf_puts(out, "provide \"");
        seed_buf_puts(out, u->imports[ii]);
        seed_buf_puts(out, "\"\n");
    }
    if (u->import_count > 0U) seed_buf_putc(out, '\n');
    for (uint32_t ti = 0U; ti < u->type_count; ++ti) {
        if (!seed_lens_emit_type_decl(u, ti, out)) return false;
        seed_buf_putc(out, '\n');
    }
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        if (!seed_lens_emit_fn_decl(u, fi, out)) return false;
        seed_buf_putc(out, '\n');
    }
    return !out->overflow;
}
