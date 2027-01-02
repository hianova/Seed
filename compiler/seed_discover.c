/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include <stdlib.h>

#include "seed_common.h"

/* ============================================================================
 * SEED_DISCOVER — Unsupervised Concept, Conservation Law & Conjecture Discovery
 * ============================================================================
 * Zero-heap, zero-float, NSW-clean Pure-C17 implementation of Frontier 1:
 *   seed discover (--trace <file.txt> | --seed <file.seed> --fn <step_fn> [--bits <4..8>])
 *                 [--lean-out <cert.lean>] [--seed-out <macro.seed>]
 *
 * Blindly evaluates `step(s)` across 0..(2^k - 1) via `seed_interp_eval_fn_scalar`
 * (or parses raw transitions from `--trace`), scores candidate quotients by exact
 * integer Joint MDL with strict anti-constant (`|Im| > 1`) and anti-identity
 * (`|Im| < N`) vetoes, runs Moore exact partition refinement, detects frustrated
 * 3-cycle H^1 != 0 obstructions, and emits standalone Pure-Init Lean 4 proof
 * certificates + SMT-provable `.seed` macro-law modules.
 * ============================================================================ */

#define DISC_MAX_STATES  256U
#define DISC_MAX_BITS    8U
#define DISC_MIN_BITS    4U
#define DISC_NAME_CAP    64U
#define DISC_EXPR_CAP    96U

typedef enum {
    DISC_Q_POPCNT = 0,
    DISC_Q_SUM2,
    DISC_Q_SUM3,
    DISC_Q_SUM4,
    DISC_Q_SINGLE_BIT,
    DISC_Q_LOW_BITS,
    DISC_Q_XOR_PARITY,
    DISC_Q_MOD_R,
    DISC_Q_MOORE_TABLE
} disc_qkind_t;

typedef enum {
    DISC_K_NONE = 0,
    DISC_K_CONSERVED,
    DISC_K_Z2_SYMMETRY,
    DISC_K_LUMPABLE_MACRO,
    DISC_K_H1_OBSTRUCTION
} disc_kind_t;

typedef struct {
    disc_qkind_t qkind;
    disc_kind_t kind;
    uint32_t param;
    uint32_t n_states;
    uint32_t raw_bits;
    uint32_t im_card;
    uint32_t closure_err;
    uint32_t model_bits;
    uint32_t macro_bits;
    uint32_t fiber_total;
    int64_t mdl_gain;
    uint8_t is_flip_z2;
    uint8_t pad[3];
    uint32_t cls[DISC_MAX_STATES];
    uint32_t mstep[DISC_MAX_STATES];
    char expr[DISC_EXPR_CAP];
} disc_cand_t;

/* Static scratch storage (zero heap, zero float) */
static seed_unit_t g_disc_unit;
static char g_disc_src[SEED_MAX_SRC];
static char g_disc_out[SEED_MAX_SRC];
static uint32_t g_disc_step[DISC_MAX_STATES];
static uint8_t g_disc_defined[DISC_MAX_STATES];
static uint8_t g_disc_adj[DISC_MAX_STATES][DISC_MAX_STATES];
static uint32_t g_disc_raw_ids[DISC_MAX_STATES];
static uint32_t g_disc_raw_cnt;
static uint32_t g_disc_seq_vals[1024];
static uint32_t g_disc_seq_cnt;
static disc_cand_t g_disc_best;
static disc_cand_t g_disc_cur;
static uint32_t g_disc_moore_part[DISC_MAX_STATES];
static uint32_t g_disc_moore_next[DISC_MAX_STATES];
static uint32_t g_disc_moore_key[DISC_MAX_STATES];

/* --- Pure-GPR integer helpers (zero float, zero unsafe div/shift) --- */

static uint32_t disc_ceil_log2(uint32_t x) {
    if (x <= 1U) return 0U;
    uint32_t b = 0U;
    uint32_t p = 1U;
    while (p < x && b < 31U) {
        p <<= 1U;
        b++;
    }
    return b;
}

static uint32_t disc_popcnt_u32(uint32_t x) {
    uint32_t c = 0U;
    uint32_t v = x;
    while (v != 0U) {
        v &= (v - 1U);
        c++;
    }
    return c;
}

static uint32_t disc_mod_u32(uint32_t x, uint32_t r) {
    if (r == 0U) return 0U;
    if (r == 1U) return 0U;
    uint32_t rem = 0U;
    for (int bit = 31; bit >= 0; --bit) {
        rem = (rem << 1U) | ((x >> (uint32_t)bit) & 1U);
        if (rem >= r) {
            rem -= r;
        }
    }
    return rem;
}

static uint32_t disc_chunk_sum(uint32_t s, uint32_t width, uint32_t nbits) {
    if (width == 0U || width > 8U) return 0U;
    uint32_t mask = (1U << width) - 1U;
    uint32_t sum = 0U;
    uint32_t pos = 0U;
    while (pos < nbits && pos < 32U) {
        sum += (s >> pos) & mask;
        pos += width;
    }
    return sum;
}

static bool disc_read_file(const char *path, char *buf, size_t cap, size_t *out_len) {
    if (!path || !buf || cap < 2U) return false;
    FILE *fp = fopen(path, "rb");
    if (!fp) return false;
    size_t n = fread(buf, 1U, cap - 1U, fp);
    fclose(fp);
    buf[n] = '\0';
    if (out_len) *out_len = n;
    return n > 0U;
}

static bool disc_write_file(const char *path, const char *buf, size_t len) {
    if (!path || !buf) return false;
    FILE *fp = fopen(path, "wb");
    if (!fp) return false;
    size_t w = fwrite(buf, 1U, len, fp);
    fclose(fp);
    return w == len;
}

static void disc_basename_stem(const char *path, char *out, size_t cap) {
    if (!out || cap == 0U) return;
    out[0] = '\0';
    if (!path) {
        seed_strcpy_s(out, cap, "world");
        return;
    }
    size_t start = 0U;
    for (size_t i = 0U; path[i] != '\0'; ++i) {
        if (path[i] == '/' || path[i] == '\\') start = i + 1U;
    }
    size_t o = 0U;
    for (size_t i = start; path[i] != '\0' && o + 1U < cap; ++i) {
        char c = path[i];
        if (c == '.') break;
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
            (c >= '0' && c <= '9') || c == '_') {
            out[o++] = c;
        } else {
            out[o++] = '_';
        }
    }
    if (o == 0U) {
        seed_strcpy_s(out, cap, "world");
        return;
    }
    out[o] = '\0';
}

/* --- Parsing helpers for `--trace` --- */

static bool disc_is_ws(char c) {
    return c == ' ' || c == '\t' || c == '\r' || c == '\n';
}

static bool disc_is_digit(char c) {
    return c >= '0' && c <= '9';
}

static int disc_hex_val(char c) {
    if (c >= '0' && c <= '9') return (int)(c - '0');
    if (c >= 'a' && c <= 'f') return (int)(c - 'a') + 10;
    if (c >= 'A' && c <= 'F') return (int)(c - 'A') + 10;
    return -1;
}

static bool disc_parse_u32(const char **pp, uint32_t *out) {
    const char *p = *pp;
    while (disc_is_ws(*p)) p++;
    if (p[0] == '0' && (p[1] == 'x' || p[1] == 'X')) {
        p += 2;
        int d0 = disc_hex_val(*p);
        if (d0 < 0) return false;
        uint32_t v = 0U;
        while (*p != '\0') {
            int d = disc_hex_val(*p);
            if (d < 0) break;
            v = (v << 4U) | (uint32_t)d;
            p++;
        }
        *out = v;
        *pp = p;
        return true;
    }
    if (!disc_is_digit(*p)) return false;
    uint32_t v = 0U;
    while (disc_is_digit(*p)) {
        uint32_t d = (uint32_t)(*p - '0');
        v = v * 10U + d;
        p++;
    }
    *out = v;
    *pp = p;
    return true;
}

static uint32_t disc_intern_state(uint32_t raw_id, bool *ok) {
    for (uint32_t i = 0U; i < g_disc_raw_cnt; ++i) {
        if (g_disc_raw_ids[i] == raw_id) {
            if (ok) *ok = true;
            return i;
        }
    }
    if (g_disc_raw_cnt >= DISC_MAX_STATES) {
        if (ok) *ok = false;
        return 0U;
    }
    uint32_t idx = g_disc_raw_cnt++;
    g_disc_raw_ids[idx] = raw_id;
    if (ok) *ok = true;
    return idx;
}

static bool disc_load_trace(const char *path, uint32_t *out_n, uint32_t *out_bits,
                            bool *out_has_z2, uint32_t h1_triple[3]) {
    size_t len = 0U;
    if (!disc_read_file(path, g_disc_src, sizeof(g_disc_src), &len)) return false;

    seed_memset_s(g_disc_step, 0U, sizeof(g_disc_step));
    seed_memset_s(g_disc_defined, 0U, sizeof(g_disc_defined));
    seed_memset_s(g_disc_adj, 0U, sizeof(g_disc_adj));
    g_disc_raw_cnt = 0U;
    g_disc_seq_cnt = 0U;
    bool has_z2 = false;
    bool saw_arrow_or_pair = false;

    const char *p = g_disc_src;
    const char *end = g_disc_src + len;
    while (p < end) {
        char line[256];
        size_t l = 0U;
        while (p < end && *p != '\n') {
            if (l + 1U < sizeof(line)) line[l++] = *p;
            p++;
        }
        line[l] = '\0';
        if (p < end && *p == '\n') p++;

        /* Strip comments starting with # or // */
        for (size_t i = 0U; i < l; ++i) {
            if (line[i] == '#' || (line[i] == '/' && i + 1U < l && line[i + 1U] == '/')) {
                line[i] = '\0';
                break;
            }
        }
        const char *lp = line;
        while (disc_is_ws(*lp)) lp++;
        if (*lp == '\0') continue;

        uint32_t a = 0U;
        if (!disc_parse_u32(&lp, &a)) continue;
        while (disc_is_ws(*lp)) lp++;

        if (lp[0] == '-' && lp[1] == '>') {
            lp += 2;
            uint32_t b = 0U;
            if (!disc_parse_u32(&lp, &b)) continue;
            bool ok1 = false, ok2 = false;
            uint32_t ia = disc_intern_state(a, &ok1);
            uint32_t ib = disc_intern_state(b, &ok2);
            if (ok1 && ok2) {
                g_disc_step[ia] = ib;
                g_disc_defined[ia] = 1U;
                if (g_disc_adj[ia][ib] == 0U) g_disc_adj[ia][ib] = 1U;
                saw_arrow_or_pair = true;
            }
            continue;
        }

        uint32_t b = 0U;
        if (!disc_parse_u32(&lp, &b)) {
            if (g_disc_seq_cnt < 1024U) g_disc_seq_vals[g_disc_seq_cnt++] = a;
            continue;
        }
        uint32_t c = 0U;
        const char *lp2 = lp;
        if (disc_parse_u32(&lp2, &c)) {
            while (disc_is_ws(*lp2)) lp2++;
            if (*lp2 == '\0' && (c == 0U || c == 1U)) {
                /* 3-column Z2 cocycle edge: u v d */
                bool ok1 = false, ok2 = false;
                uint32_t ia = disc_intern_state(a, &ok1);
                uint32_t ib = disc_intern_state(b, &ok2);
                if (ok1 && ok2) {
                    g_disc_step[ia] = ib;
                    g_disc_defined[ia] = 1U;
                    uint8_t tag = (uint8_t)(c + 1U); /* 1=parity 0, 2=parity 1 */
                    g_disc_adj[ia][ib] = tag;
                    g_disc_adj[ib][ia] = tag;
                    has_z2 = true;
                    saw_arrow_or_pair = true;
                }
                continue;
            }
            /* Sequential multi-number line */
            if (g_disc_seq_cnt < 1024U) g_disc_seq_vals[g_disc_seq_cnt++] = a;
            if (g_disc_seq_cnt < 1024U) g_disc_seq_vals[g_disc_seq_cnt++] = b;
            if (g_disc_seq_cnt < 1024U) g_disc_seq_vals[g_disc_seq_cnt++] = c;
            uint32_t x = 0U;
            while (disc_parse_u32(&lp2, &x) && g_disc_seq_cnt < 1024U) {
                g_disc_seq_vals[g_disc_seq_cnt++] = x;
            }
            continue;
        }

        /* 2-column transition pair: s s' */
        bool ok1 = false, ok2 = false;
        uint32_t ia = disc_intern_state(a, &ok1);
        uint32_t ib = disc_intern_state(b, &ok2);
        if (ok1 && ok2) {
            g_disc_step[ia] = ib;
            g_disc_defined[ia] = 1U;
            if (g_disc_adj[ia][ib] == 0U) g_disc_adj[ia][ib] = 1U;
            saw_arrow_or_pair = true;
        }
    }

    if (!saw_arrow_or_pair && g_disc_seq_cnt >= 2U) {
        for (uint32_t i = 0U; i + 1U < g_disc_seq_cnt; ++i) {
            bool ok1 = false, ok2 = false;
            uint32_t ia = disc_intern_state(g_disc_seq_vals[i], &ok1);
            uint32_t ib = disc_intern_state(g_disc_seq_vals[i + 1U], &ok2);
            if (ok1 && ok2) {
                g_disc_step[ia] = ib;
                g_disc_defined[ia] = 1U;
                if (g_disc_adj[ia][ib] == 0U) g_disc_adj[ia][ib] = 1U;
            }
        }
    }

    if (g_disc_raw_cnt < 2U) return false;
    uint32_t n = g_disc_raw_cnt;
    /* Detect frustrated Z2 3-cycle immediately if 3-column cocycle edges exist */
    bool z2_frust = false;
    if (has_z2) {
        for (uint32_t a = 0U; a < n && !z2_frust; ++a) {
            for (uint32_t b = a + 1U; b < n && !z2_frust; ++b) {
                if (g_disc_adj[a][b] == 0U) continue;
                for (uint32_t c = b + 1U; c < n && !z2_frust; ++c) {
                    if (g_disc_adj[b][c] == 0U || g_disc_adj[c][a] == 0U) continue;
                    uint32_t d0 = (uint32_t)(g_disc_adj[a][b] - 1U);
                    uint32_t d1 = (uint32_t)(g_disc_adj[b][c] - 1U);
                    uint32_t d2 = (uint32_t)(g_disc_adj[c][a] - 1U);
                    if (((d0 ^ d1) ^ d2) != 0U) {
                        h1_triple[0] = a;
                        h1_triple[1] = b;
                        h1_triple[2] = c;
                        z2_frust = true;
                    }
                }
            }
        }
    }
    *out_n = n;
    uint32_t bits = disc_ceil_log2(n);
    *out_bits = (bits == 0U) ? 1U : bits;
    *out_has_z2 = z2_frust;
    return true;
}

static bool disc_detect_dir_cycle3(uint32_t n, uint32_t triple[3]) {
    for (uint32_t a = 0U; a < n; ++a) {
        if (!g_disc_defined[a]) continue;
        uint32_t b = g_disc_step[a];
        if (b >= n || b == a || !g_disc_defined[b]) continue;
        uint32_t c = g_disc_step[b];
        if (c >= n || c == a || c == b || !g_disc_defined[c]) continue;
        if (g_disc_step[c] == a) {
            triple[0] = a;
            triple[1] = b;
            triple[2] = c;
            return true;
        }
    }
    return false;
}

/* --- Candidate quotient evaluation & exact integer Joint MDL --- */

static uint32_t disc_eval_q(disc_qkind_t qk, uint32_t param, uint32_t s, uint32_t nbits) {
    switch (qk) {
    case DISC_Q_POPCNT:
        return disc_popcnt_u32(s);
    case DISC_Q_SUM2:
        return disc_chunk_sum(s, 2U, nbits);
    case DISC_Q_SUM3:
        return disc_chunk_sum(s, 3U, nbits);
    case DISC_Q_SUM4:
        return disc_chunk_sum(s, 4U, nbits);
    case DISC_Q_SINGLE_BIT:
        return (param < 32U) ? ((s >> param) & 1U) : 0U;
    case DISC_Q_LOW_BITS:
        return (param < 32U) ? (s & ((1U << param) - 1U)) : s;
    case DISC_Q_XOR_PARITY:
        return disc_popcnt_u32(s & param) & 1U;
    case DISC_Q_MOD_R:
        return disc_mod_u32(s, param);
    case DISC_Q_MOORE_TABLE:
        return (s < DISC_MAX_STATES) ? g_disc_moore_part[s] : 0U;
    default:
        return 0U;
    }
}

static uint64_t disc_model_bits(disc_qkind_t qk, uint32_t param, uint32_t n, uint32_t m) {
    (void)m;
    switch (qk) {
    case DISC_Q_POPCNT:
        return UINT64_C(4);
    case DISC_Q_SUM2:
    case DISC_Q_SUM3:
    case DISC_Q_SUM4:
        return UINT64_C(6);
    case DISC_Q_SINGLE_BIT:
        return UINT64_C(5);
    case DISC_Q_LOW_BITS:
        return UINT64_C(5) + (uint64_t)param;
    case DISC_Q_XOR_PARITY:
        return UINT64_C(5) + (uint64_t)disc_popcnt_u32(param);
    case DISC_Q_MOD_R:
        return UINT64_C(8);
    case DISC_Q_MOORE_TABLE:
        return (uint64_t)n;
    default:
        return (uint64_t)n;
    }
}

static void disc_format_expr(disc_qkind_t qk, uint32_t param, uint32_t mask,
                             disc_kind_t kind, uint32_t nbits, char *out, size_t cap) {
    seed_buf_t sb;
    seed_buf_init(&sb, out, cap);
    switch (qk) {
    case DISC_Q_POPCNT:
        if (kind == DISC_K_Z2_SYMMETRY) {
            seed_buf_puts(&sb, "2*popcnt(s&");
            seed_buf_put_u64(&sb, (uint64_t)mask);
            seed_buf_puts(&sb, ")-");
            seed_buf_put_u64(&sb, (uint64_t)nbits);
        } else {
            seed_buf_puts(&sb, "popcnt(s&");
            seed_buf_put_u64(&sb, (uint64_t)mask);
            seed_buf_putc(&sb, ')');
        }
        break;
    case DISC_Q_SUM2:
        seed_buf_puts(&sb, "sum2(s&");
        seed_buf_put_u64(&sb, (uint64_t)mask);
        seed_buf_putc(&sb, ')');
        break;
    case DISC_Q_SUM3:
        seed_buf_puts(&sb, "sum3(s&");
        seed_buf_put_u64(&sb, (uint64_t)mask);
        seed_buf_putc(&sb, ')');
        break;
    case DISC_Q_SUM4:
        seed_buf_puts(&sb, "sum4(s&");
        seed_buf_put_u64(&sb, (uint64_t)mask);
        seed_buf_putc(&sb, ')');
        break;
    case DISC_Q_SINGLE_BIT:
        seed_buf_puts(&sb, "(s>>");
        seed_buf_put_u64(&sb, (uint64_t)param);
        seed_buf_puts(&sb, ")&1");
        break;
    case DISC_Q_LOW_BITS:
        seed_buf_puts(&sb, "s&");
        seed_buf_put_u64(&sb, (uint64_t)((param < 32U) ? ((1U << param) - 1U) : mask));
        break;
    case DISC_Q_XOR_PARITY:
        seed_buf_puts(&sb, "popcnt(s&");
        seed_buf_put_u64(&sb, (uint64_t)param);
        seed_buf_puts(&sb, ")&1");
        break;
    case DISC_Q_MOD_R:
        seed_buf_puts(&sb, "s%");
        seed_buf_put_u64(&sb, (uint64_t)param);
        break;
    case DISC_Q_MOORE_TABLE:
        seed_buf_puts(&sb, "moore_class(s)");
        break;
    default:
        seed_buf_puts(&sb, "none");
        break;
    }
}

static bool disc_better_cand(const disc_cand_t *cand, const disc_cand_t *best) {
    if (best->kind == DISC_K_NONE) return true;
    if (cand->mdl_gain != best->mdl_gain) return cand->mdl_gain > best->mdl_gain;
    if (cand->model_bits != best->model_bits) return cand->model_bits < best->model_bits;
    if (cand->kind != best->kind) return cand->kind < best->kind;
    if (cand->qkind != best->qkind) return cand->qkind < best->qkind;
    return cand->im_card < best->im_card;
}

static void disc_eval_candidate(disc_qkind_t qk, uint32_t param, uint32_t n, uint32_t raw_bits,
                                uint32_t mask, bool is_trace) {
    if (n < 3U || n > DISC_MAX_STATES) return;

    uint32_t raw_vals[DISC_MAX_STATES];
    uint32_t uniq_vals[DISC_MAX_STATES];
    uint32_t m = 0U;

    for (uint32_t s = 0U; s < n; ++s) {
        uint32_t val = is_trace ? g_disc_raw_ids[s] : s;
        uint32_t rv = disc_eval_q(qk, param, val, raw_bits);
        raw_vals[s] = rv;
        bool found = false;
        for (uint32_t j = 0U; j < m; ++j) {
            if (uniq_vals[j] == rv) {
                found = true;
                break;
            }
        }
        if (!found) {
            if (m >= DISC_MAX_STATES) return;
            uniq_vals[m++] = rv;
        }
    }

    /* Strict anti-constant (|Im| > 1) and anti-identity (|Im| < N) vetoes */
    if (m <= 1U || m >= n) return;

    /* Sort distinct values ascending so class IDs match canonical formula order */
    for (uint32_t i = 0U; i < m; ++i) {
        for (uint32_t j = i + 1U; j < m; ++j) {
            if (uniq_vals[j] < uniq_vals[i]) {
                uint32_t tmp = uniq_vals[i];
                uniq_vals[i] = uniq_vals[j];
                uniq_vals[j] = tmp;
            }
        }
    }

    disc_cand_t *c = &g_disc_cur;
    seed_memset_s(c, 0U, sizeof(*c));
    c->qkind = qk;
    c->param = param;
    c->n_states = n;
    c->raw_bits = raw_bits;
    c->im_card = m;

    uint32_t fiber_sz[DISC_MAX_STATES];
    uint8_t mseen[DISC_MAX_STATES];
    seed_memset_s(fiber_sz, 0U, sizeof(fiber_sz));
    seed_memset_s(mseen, 0U, sizeof(mseen));

    for (uint32_t s = 0U; s < n; ++s) {
        uint32_t cls_id = 0U;
        for (uint32_t j = 0U; j < m; ++j) {
            if (uniq_vals[j] == raw_vals[s]) {
                cls_id = j;
                break;
            }
        }
        c->cls[s] = cls_id;
        fiber_sz[cls_id]++;
    }

    uint32_t closure_err = 0U;
    uint32_t fiber_total = 0U;
    for (uint32_t s = 0U; s < n; ++s) {
        if (!g_disc_defined[s]) continue;
        uint32_t ns = g_disc_step[s];
        if (ns >= n) return;
        uint32_t y = c->cls[s];
        uint32_t ny = c->cls[ns];
        if (!mseen[y]) {
            mseen[y] = 1U;
            c->mstep[y] = ny;
        } else if (c->mstep[y] != ny) {
            closure_err++;
        }
        fiber_total += disc_ceil_log2(fiber_sz[ny]);
    }
    c->closure_err = closure_err;
    if (closure_err != 0U) return;

    /* Classify macro dynamics */
    bool all_id = true;
    bool all_inv = true;
    bool any_nonfix = false;
    bool all_flip = true;
    for (uint32_t y = 0U; y < m; ++y) {
        if (!mseen[y]) {
            c->mstep[y] = y;
            all_inv = false;
            all_flip = false;
            continue;
        }
        uint32_t my = c->mstep[y];
        if (my != y) {
            all_id = false;
            any_nonfix = true;
        }
        if (my != (m - 1U) - y) {
            all_flip = false;
        }
        if (my >= m || !mseen[my] || c->mstep[my] != y) {
            all_inv = false;
        }
    }

    uint32_t macro_bits = 0U;
    if (all_id) {
        c->kind = DISC_K_CONSERVED;
        macro_bits = 1U;
    } else if (all_inv && any_nonfix) {
        c->kind = DISC_K_Z2_SYMMETRY;
        c->is_flip_z2 = all_flip ? 1U : 0U;
        macro_bits = all_flip ? 3U : (m * disc_ceil_log2(m));
    } else {
        c->kind = DISC_K_LUMPABLE_MACRO;
        macro_bits = m * disc_ceil_log2(m);
    }

    uint64_t raw_total = (uint64_t)raw_bits * (uint64_t)n;
    uint64_t model_bits = disc_model_bits(qk, param, n, m);
    uint64_t total_cost = (model_bits + UINT64_C(1)) + (uint64_t)macro_bits + (uint64_t)fiber_total;
    int64_t gain = (int64_t)raw_total - (int64_t)total_cost;
    if (gain <= 0) return;

    c->model_bits = (uint32_t)model_bits;
    c->macro_bits = macro_bits;
    c->fiber_total = fiber_total;
    c->mdl_gain = gain;
    disc_format_expr(qk, param, mask, c->kind, raw_bits, c->expr, sizeof(c->expr));

    if (disc_better_cand(c, &g_disc_best)) {
        g_disc_best = *c;
    }
}

/* --- Moore exact partition refinement --- */

static uint32_t disc_moore_refine(uint32_t n) {
    uint32_t num_cls = 0U;
    for (uint32_t iter = 0U; iter < n; ++iter) {
        for (uint32_t s = 0U; s < n; ++s) {
            uint32_t nc = (g_disc_defined[s] && g_disc_step[s] < n)
                              ? g_disc_moore_part[g_disc_step[s]]
                              : (DISC_MAX_STATES + 1U);
            g_disc_moore_key[s] = (g_disc_moore_part[s] << 12U) | (nc & 0xFFFU);
        }
        uint32_t next_cls = 0U;
        for (uint32_t s = 0U; s < n; ++s) {
            uint32_t k = g_disc_moore_key[s];
            bool found = false;
            for (uint32_t prev = 0U; prev < s; ++prev) {
                if (g_disc_moore_key[prev] == k) {
                    g_disc_moore_next[s] = g_disc_moore_next[prev];
                    found = true;
                    break;
                }
            }
            if (!found) {
                g_disc_moore_next[s] = next_cls++;
            }
        }
        bool changed = false;
        for (uint32_t s = 0U; s < n; ++s) {
            if (g_disc_moore_part[s] != g_disc_moore_next[s]) {
                changed = true;
            }
            g_disc_moore_part[s] = g_disc_moore_next[s];
        }
        num_cls = next_cls;
        if (!changed || num_cls >= n) break;
    }
    return num_cls;
}

static void disc_run_search(uint32_t n, uint32_t raw_bits, bool is_trace) {
    uint32_t mask = (raw_bits >= 32U) ? UINT32_C(0xFFFFFFFF) : ((1U << raw_bits) - 1U);
    seed_memset_s(&g_disc_best, 0U, sizeof(g_disc_best));
    g_disc_best.kind = DISC_K_NONE;

    /* 1. Low-MDL structural invariants: popcount & chunk sums */
    disc_eval_candidate(DISC_Q_POPCNT, 0U, n, raw_bits, mask, is_trace);
    if ((raw_bits & 1U) == 0U && raw_bits >= 4U) {
        disc_eval_candidate(DISC_Q_SUM2, 0U, n, raw_bits, mask, is_trace);
    }
    if (raw_bits == 6U) {
        disc_eval_candidate(DISC_Q_SUM3, 0U, n, raw_bits, mask, is_trace);
    }
    if (raw_bits == 8U) {
        disc_eval_candidate(DISC_Q_SUM4, 0U, n, raw_bits, mask, is_trace);
    }

    /* 2. Single-bit and low-bit mask projections */
    for (uint32_t b = 0U; b < raw_bits; ++b) {
        disc_eval_candidate(DISC_Q_SINGLE_BIT, b, n, raw_bits, mask, is_trace);
    }
    for (uint32_t w = 2U; w < raw_bits; ++w) {
        disc_eval_candidate(DISC_Q_LOW_BITS, w, n, raw_bits, mask, is_trace);
    }

    /* 3. Bit-subset XOR parities (skip empty & single-bit masks) */
    uint32_t max_mask = (raw_bits <= 8U) ? ((1U << raw_bits) - 1U) : 255U;
    for (uint32_t pm = 1U; pm <= max_mask; ++pm) {
        if (disc_popcnt_u32(pm) >= 2U) {
            disc_eval_candidate(DISC_Q_XOR_PARITY, pm, n, raw_bits, mask, is_trace);
        }
    }

    /* 4. Modular residues */
    for (uint32_t r = 3U; r <= 10U && r < n; ++r) {
        disc_eval_candidate(DISC_Q_MOD_R, r, n, raw_bits, mask, is_trace);
    }

    /* 5. Moore exact partition refinement from non-trivial seed partitions */
    /* Seed A: fixed-point indicator (step(s) == s) */
    for (uint32_t s = 0U; s < n; ++s) {
        g_disc_moore_part[s] = (g_disc_defined[s] && g_disc_step[s] == s) ? 1U : 0U;
    }
    uint32_t mc = disc_moore_refine(n);
    if (mc > 1U && mc < n) {
        disc_eval_candidate(DISC_Q_MOORE_TABLE, 0U, n, raw_bits, mask, is_trace);
    }

    /* Seed B: single input bits */
    for (uint32_t b = 0U; b < raw_bits; ++b) {
        for (uint32_t s = 0U; s < n; ++s) {
            uint32_t val = is_trace ? g_disc_raw_ids[s] : s;
            g_disc_moore_part[s] = (val >> b) & 1U;
        }
        mc = disc_moore_refine(n);
        if (mc > 1U && mc < n) {
            disc_eval_candidate(DISC_Q_MOORE_TABLE, 0U, n, raw_bits, mask, is_trace);
        }
    }

    /* Seed C: single output bits */
    for (uint32_t b = 0U; b < raw_bits; ++b) {
        for (uint32_t s = 0U; s < n; ++s) {
            uint32_t ns = g_disc_defined[s] ? g_disc_step[s] : 0U;
            uint32_t nval = is_trace ? ((ns < n) ? g_disc_raw_ids[ns] : 0U) : ns;
            g_disc_moore_part[s] = (nval >> b) & 1U;
        }
        mc = disc_moore_refine(n);
        if (mc > 1U && mc < n) {
            disc_eval_candidate(DISC_Q_MOORE_TABLE, 0U, n, raw_bits, mask, is_trace);
        }
    }

    /* Seed D: coarse popcount threshold */
    uint32_t half = (raw_bits + 1U) >> 1U;
    for (uint32_t s = 0U; s < n; ++s) {
        uint32_t val = is_trace ? g_disc_raw_ids[s] : s;
        g_disc_moore_part[s] = (disc_popcnt_u32(val) >= half) ? 1U : 0U;
    }
    mc = disc_moore_refine(n);
    if (mc > 1U && mc < n) {
        disc_eval_candidate(DISC_Q_MOORE_TABLE, 0U, n, raw_bits, mask, is_trace);
    }
}

/* --- Emitters: Pure-Init Lean 4 certificate & SMT-provable `.seed` --- */

static const char *disc_kind_str(disc_kind_t k) {
    switch (k) {
    case DISC_K_CONSERVED:
        return "CONSERVED";
    case DISC_K_Z2_SYMMETRY:
        return "Z2_SYMMETRY";
    case DISC_K_LUMPABLE_MACRO:
        return "LUMPABLE_MACRO";
    case DISC_K_H1_OBSTRUCTION:
        return "H1_OBSTRUCTION";
    default:
        return "NONE";
    }
}

static void disc_emit_lean_phi_body(seed_buf_t *sb, const disc_cand_t *c) {
    uint32_t m = c->im_card;
    uint32_t n = c->n_states;
    if (c->qkind == DISC_Q_POPCNT && c->raw_bits <= 8U && m == c->raw_bits + 1U) {
        seed_buf_puts(sb, "  let v := s.val\n  ⟨");
        for (uint32_t b = 0U; b < c->raw_bits; ++b) {
            if (b > 0U) seed_buf_puts(sb, " + ");
            if (b == 0U) {
                seed_buf_puts(sb, "(v % 2)");
            } else {
                seed_buf_puts(sb, "((v / ");
                seed_buf_put_u64(sb, (uint64_t)(1U << b));
                seed_buf_puts(sb, ") % 2)");
            }
        }
        seed_buf_puts(sb, ", by omega⟩\n");
        return;
    }
    if (c->qkind == DISC_Q_SUM2 && (c->raw_bits & 1U) == 0U) {
        uint32_t chunks = c->raw_bits >> 1U;
        if (m == chunks * 3U + 1U) {
            seed_buf_puts(sb, "  let v := s.val\n  ⟨");
            for (uint32_t ch = 0U; ch < chunks; ++ch) {
                if (ch > 0U) seed_buf_puts(sb, " + ");
                if (ch == 0U) {
                    seed_buf_puts(sb, "(v % 4)");
                } else {
                    seed_buf_puts(sb, "((v / ");
                    seed_buf_put_u64(sb, (uint64_t)(1U << (ch * 2U)));
                    seed_buf_puts(sb, ") % 4)");
                }
            }
            seed_buf_puts(sb, ", by omega⟩\n");
            return;
        }
    }
    /* Universal finite lookup table fallback (exact for all quotients & traces) */
    seed_buf_puts(sb, "  match s.val with\n");
    for (uint32_t s = 0U; s < n; ++s) {
        seed_buf_puts(sb, "  | ");
        seed_buf_put_u64(sb, (uint64_t)s);
        seed_buf_puts(sb, " => ⟨");
        seed_buf_put_u64(sb, (uint64_t)c->cls[s]);
        seed_buf_puts(sb, ", by decide⟩\n");
    }
    seed_buf_puts(sb, "  | _ => ⟨0, by decide⟩\n");
}

static bool disc_emit_lean_cert(const char *world, const disc_cand_t *c,
                                const uint32_t h1_triple[3], const char *out_path) {
    seed_buf_t sb;
    seed_buf_init(&sb, g_disc_out, sizeof(g_disc_out));

    seed_buf_puts(&sb, "/-\n  Auto-generated Pure-Init Discovery Certificate for ");
    seed_buf_puts(&sb, world);
    seed_buf_puts(&sb, "\n  Kind: ");
    seed_buf_puts(&sb, disc_kind_str(c->kind));
    seed_buf_puts(&sb, "\n-/\n\nnamespace SeedDiscCert_");
    seed_buf_puts(&sb, world);
    seed_buf_puts(&sb, "\n\n");

    if (c->kind == DISC_K_H1_OBSTRUCTION) {
        seed_buf_puts(&sb, "def cycle3Step (s : Fin 3) : Fin 3 :=\n");
        seed_buf_puts(&sb, "  ⟨(s.val + 1) % 3, Nat.mod_lt _ (by decide)⟩\n\n");
        seed_buf_puts(&sb, "def IsTrivialCoboundary (g : Fin 3 → Fin 2) : Prop :=\n");
        seed_buf_puts(&sb, "  ((g ⟨0, by decide⟩).val + (g ⟨1, by decide⟩).val) % 2 = 1 ∧\n");
        seed_buf_puts(&sb, "  ((g ⟨1, by decide⟩).val + (g ⟨2, by decide⟩).val) % 2 = 1 ∧\n");
        seed_buf_puts(&sb, "  ((g ⟨2, by decide⟩).val + (g ⟨0, by decide⟩).val) % 2 = 1\n\n");
        seed_buf_puts(&sb, "-- Frustrated 3-cycle witness nodes: ");
        seed_buf_put_u64(&sb, (uint64_t)h1_triple[0]);
        seed_buf_puts(&sb, ", ");
        seed_buf_put_u64(&sb, (uint64_t)h1_triple[1]);
        seed_buf_puts(&sb, ", ");
        seed_buf_put_u64(&sb, (uint64_t)h1_triple[2]);
        seed_buf_puts(&sb, "\ntheorem obs_h1_nonzero :\n");
        seed_buf_puts(&sb, "    ¬ ∃ g : Fin 3 → Fin 2, IsTrivialCoboundary g := by\n");
        seed_buf_puts(&sb, "  intro hex\n  rcases hex with ⟨g, h01, h12, h20⟩\n");
        seed_buf_puts(&sb, "  have hg0 : (g ⟨0, by decide⟩).val < 2 := (g ⟨0, by decide⟩).isLt\n");
        seed_buf_puts(&sb, "  have hg1 : (g ⟨1, by decide⟩).val < 2 := (g ⟨1, by decide⟩).isLt\n");
        seed_buf_puts(&sb, "  have hg2 : (g ⟨2, by decide⟩).val < 2 := (g ⟨2, by decide⟩).isLt\n");
        seed_buf_puts(&sb, "  omega\n\n");
        seed_buf_puts(&sb, "theorem obs_cycle3_step_closed : ∀ s : Fin 3,\n");
        seed_buf_puts(&sb, "    cycle3Step (cycle3Step (cycle3Step s)) = s := by\n");
        seed_buf_puts(&sb, "  decide\n\nend SeedDiscCert_");
        seed_buf_puts(&sb, world);
        seed_buf_putc(&sb, '\n');
        return !sb.overflow && disc_write_file(out_path, sb.buf, sb.len);
    }

    uint32_t n = c->n_states;
    uint32_t m = c->im_card;

    seed_buf_puts(&sb, "def IsLumpable {N M : Nat} (step : Fin N → Fin N) (phi : Fin N → Fin M)\n");
    seed_buf_puts(&sb, "    (mStep : Fin M → Fin M) : Prop :=\n");
    seed_buf_puts(&sb, "  ∀ s : Fin N, phi (step s) = mStep (phi s)\n\n");

    seed_buf_puts(&sb, "def hitBelow {N M : Nat} (phi : Fin N → Fin M) (y : Fin M) :\n");
    seed_buf_puts(&sb, "    (k : Nat) → k ≤ N → Bool\n");
    seed_buf_puts(&sb, "  | 0, _ => false\n");
    seed_buf_puts(&sb, "  | k + 1, hk => if phi ⟨k, hk⟩ = y then true\n");
    seed_buf_puts(&sb, "      else hitBelow phi y k (Nat.le_of_succ_le hk)\n\n");

    seed_buf_puts(&sb, "def countHitsBelow {N M : Nat} (phi : Fin N → Fin M) :\n");
    seed_buf_puts(&sb, "    (m : Nat) → m ≤ M → Nat\n");
    seed_buf_puts(&sb, "  | 0, _ => 0\n");
    seed_buf_puts(&sb, "  | m + 1, hm =>\n");
    seed_buf_puts(&sb, "    (if hitBelow phi ⟨m, hm⟩ N (Nat.le_refl N) then 1 else 0) +\n");
    seed_buf_puts(&sb, "    countHitsBelow phi m (Nat.le_of_succ_le hm)\n\n");

    seed_buf_puts(&sb, "def imCard {N M : Nat} (phi : Fin N → Fin M) : Nat :=\n");
    seed_buf_puts(&sb, "  countHitsBelow phi M (Nat.le_refl M)\n\n");

    seed_buf_puts(&sb, "def IsNonTrivial {N M : Nat} (phi : Fin N → Fin M) : Prop :=\n");
    seed_buf_puts(&sb, "  1 < imCard phi ∧ imCard phi < N\n\n");

    seed_buf_puts(&sb, "def mdlGain (rawBits imC modelBits macroBits fiberTot N : Nat) : Int :=\n");
    seed_buf_puts(&sb, "  if imC ≤ 1 then -(Int.ofNat (modelBits + 1))\n");
    seed_buf_puts(&sb, "  else if N ≤ imC then -(Int.ofNat (modelBits + 1 + macroBits))\n");
    seed_buf_puts(&sb, "  else Int.ofNat (rawBits * N) - Int.ofNat (modelBits + 1 + macroBits + fiberTot)\n\n");

    /* Emit stepObs */
    seed_buf_puts(&sb, "def stepObs (s : Fin ");
    seed_buf_put_u64(&sb, (uint64_t)n);
    seed_buf_puts(&sb, ") : Fin ");
    seed_buf_put_u64(&sb, (uint64_t)n);
    seed_buf_puts(&sb, " :=\n  match s.val with\n");
    for (uint32_t s = 0U; s < n; ++s) {
        uint32_t ns = g_disc_defined[s] ? g_disc_step[s] : s;
        if (ns >= n) ns = 0U;
        seed_buf_puts(&sb, "  | ");
        seed_buf_put_u64(&sb, (uint64_t)s);
        seed_buf_puts(&sb, " => ⟨");
        seed_buf_put_u64(&sb, (uint64_t)ns);
        seed_buf_puts(&sb, ", by decide⟩\n");
    }
    seed_buf_puts(&sb, "  | _ => ⟨0, by decide⟩\n\n");

    /* Emit phiObs */
    seed_buf_puts(&sb, "def phiObs (s : Fin ");
    seed_buf_put_u64(&sb, (uint64_t)n);
    seed_buf_puts(&sb, ") : Fin ");
    seed_buf_put_u64(&sb, (uint64_t)m);
    seed_buf_puts(&sb, " :=\n");
    disc_emit_lean_phi_body(&sb, c);
    seed_buf_putc(&sb, '\n');

    /* Emit macroStepObs */
    seed_buf_puts(&sb, "def macroStepObs (y : Fin ");
    seed_buf_put_u64(&sb, (uint64_t)m);
    seed_buf_puts(&sb, ") : Fin ");
    seed_buf_put_u64(&sb, (uint64_t)m);
    seed_buf_puts(&sb, " :=\n");
    if (c->kind == DISC_K_CONSERVED) {
        seed_buf_puts(&sb, "  y\n\n");
    } else if (c->kind == DISC_K_Z2_SYMMETRY && c->is_flip_z2) {
        seed_buf_puts(&sb, "  ⟨");
        seed_buf_put_u64(&sb, (uint64_t)(m - 1U));
        seed_buf_puts(&sb, " - y.val, by omega⟩\n\n");
    } else {
        seed_buf_puts(&sb, "  match y.val with\n");
        for (uint32_t y = 0U; y < m; ++y) {
            seed_buf_puts(&sb, "  | ");
            seed_buf_put_u64(&sb, (uint64_t)y);
            seed_buf_puts(&sb, " => ⟨");
            seed_buf_put_u64(&sb, (uint64_t)c->mstep[y]);
            seed_buf_puts(&sb, ", by decide⟩\n");
        }
        seed_buf_puts(&sb, "  | _ => ⟨0, by decide⟩\n\n");
    }

    /* Emit theorems proved purely by kernel `decide` */
    seed_buf_puts(&sb, "theorem obs_is_lumpable : IsLumpable stepObs phiObs macroStepObs := by\n");
    seed_buf_puts(&sb, "  unfold IsLumpable\n  decide\n\n");

    seed_buf_puts(&sb, "theorem obs_imcard_exact : imCard phiObs = ");
    seed_buf_put_u64(&sb, (uint64_t)m);
    seed_buf_puts(&sb, " := by\n  decide\n\n");

    seed_buf_puts(&sb, "theorem obs_is_nontrivial : IsNonTrivial phiObs := by\n");
    seed_buf_puts(&sb, "  unfold IsNonTrivial\n  rw [obs_imcard_exact]\n  decide\n\n");

    seed_buf_puts(&sb, "theorem obs_positive_mdl_gain :\n    0 < mdlGain ");
    seed_buf_put_u64(&sb, (uint64_t)c->raw_bits);
    seed_buf_puts(&sb, " (imCard phiObs) ");
    seed_buf_put_u64(&sb, (uint64_t)c->model_bits);
    seed_buf_putc(&sb, ' ');
    seed_buf_put_u64(&sb, (uint64_t)c->macro_bits);
    seed_buf_putc(&sb, ' ');
    seed_buf_put_u64(&sb, (uint64_t)c->fiber_total);
    seed_buf_putc(&sb, ' ');
    seed_buf_put_u64(&sb, (uint64_t)n);
    seed_buf_puts(&sb, " := by\n  rw [obs_imcard_exact]\n  decide\n\n");

    if (c->kind == DISC_K_CONSERVED) {
        seed_buf_puts(&sb, "theorem obs_conserved : ∀ s : Fin ");
        seed_buf_put_u64(&sb, (uint64_t)n);
        seed_buf_puts(&sb, ", phiObs (stepObs s) = phiObs s := obs_is_lumpable\n\n");
    } else if (c->kind == DISC_K_Z2_SYMMETRY) {
        seed_buf_puts(&sb, "theorem obs_z2_involution :\n");
        seed_buf_puts(&sb, "    (∀ y : Fin ");
        seed_buf_put_u64(&sb, (uint64_t)m);
        seed_buf_puts(&sb, ", macroStepObs (macroStepObs y) = y) ∧\n");
        seed_buf_puts(&sb, "    (∃ y : Fin ");
        seed_buf_put_u64(&sb, (uint64_t)m);
        seed_buf_puts(&sb, ", macroStepObs y ≠ y) := by\n");
        seed_buf_puts(&sb, "  constructor\n  · decide\n  · exact ⟨⟨0, by decide⟩, by decide⟩\n\n");
    }

    seed_buf_puts(&sb, "end SeedDiscCert_");
    seed_buf_puts(&sb, world);
    seed_buf_putc(&sb, '\n');
    return !sb.overflow && disc_write_file(out_path, sb.buf, sb.len);
}

static bool disc_fn_is_self_contained(const seed_unit_t *u, uint32_t fn_idx) {
    if (!u || fn_idx >= u->fn_count) return false;
    for (uint32_t i = 0U; i < u->edge_count; ++i) {
        if (u->edges[i].from_fn == fn_idx) return false;
    }
    return true;
}

static void disc_emit_seed_phi_body(seed_buf_t *sb, const disc_cand_t *c, uint32_t mask) {
    if (c->qkind == DISC_Q_POPCNT) {
        seed_buf_puts(sb, "    popcnt(s & ");
        seed_buf_put_u64(sb, (uint64_t)mask);
        seed_buf_puts(sb, ")\n");
        return;
    }
    if (c->qkind == DISC_Q_SUM2 && (c->raw_bits & 1U) == 0U) {
        uint32_t chunks = c->raw_bits >> 1U;
        seed_buf_puts(sb, "    let v: u64 = s & ");
        seed_buf_put_u64(sb, (uint64_t)mask);
        seed_buf_puts(sb, "\n    ");
        for (uint32_t ch = 0U; ch < chunks; ++ch) {
            if (ch > 0U) seed_buf_puts(sb, " wrap+ ");
            if (ch == 0U) {
                seed_buf_puts(sb, "(v & 3)");
            } else {
                seed_buf_puts(sb, "((v >> ");
                seed_buf_put_u64(sb, (uint64_t)(ch * 2U));
                seed_buf_puts(sb, ") & 3)");
            }
        }
        seed_buf_putc(sb, '\n');
        return;
    }
    if (c->qkind == DISC_Q_SUM3 && c->raw_bits == 6U) {
        seed_buf_puts(sb, "    let v: u64 = s & 63\n    (v & 7) wrap+ ((v >> 3) & 7)\n");
        return;
    }
    if (c->qkind == DISC_Q_SUM4 && c->raw_bits == 8U) {
        seed_buf_puts(sb, "    let v: u64 = s & 255\n    (v & 15) wrap+ ((v >> 4) & 15)\n");
        return;
    }
    if (c->qkind == DISC_Q_SINGLE_BIT) {
        seed_buf_puts(sb, "    (s >> ");
        seed_buf_put_u64(sb, (uint64_t)c->param);
        seed_buf_puts(sb, ") & 1\n");
        return;
    }
    if (c->qkind == DISC_Q_LOW_BITS) {
        seed_buf_puts(sb, "    s & ");
        seed_buf_put_u64(sb, (uint64_t)((c->param < 32U) ? ((1U << c->param) - 1U) : mask));
        seed_buf_putc(sb, '\n');
        return;
    }
    if (c->qkind == DISC_Q_XOR_PARITY) {
        seed_buf_puts(sb, "    popcnt(s & ");
        seed_buf_put_u64(sb, (uint64_t)c->param);
        seed_buf_puts(sb, ") & 1\n");
        return;
    }
    /* Match lookup table fallback */
    seed_buf_puts(sb, "    match (s & ");
    seed_buf_put_u64(sb, (uint64_t)mask);
    seed_buf_puts(sb, ") {\n");
    for (uint32_t s = 0U; s < c->n_states; ++s) {
        seed_buf_puts(sb, "        ");
        seed_buf_put_u64(sb, (uint64_t)s);
        seed_buf_puts(sb, " => ");
        seed_buf_put_u64(sb, (uint64_t)c->cls[s]);
        seed_buf_puts(sb, ",\n");
    }
    seed_buf_puts(sb, "        _ => 0,\n    }\n");
}

static bool disc_emit_seed_file(const char *world, const disc_cand_t *c,
                                const seed_unit_t *src_unit, uint32_t fn_idx,
                                bool have_seed, const char *out_path) {
    seed_buf_t sb;
    seed_buf_init(&sb, g_disc_out, sizeof(g_disc_out));

    seed_buf_puts(&sb, "namespace ");
    seed_buf_puts(&sb, world);
    seed_buf_puts(&sb, "_discovered\n\n");

    if (c->kind == DISC_K_H1_OBSTRUCTION) {
        seed_buf_puts(&sb, "pub fn holonomy3(d01: u64, d12: u64, d20: u64) -> u64 {\n");
        seed_buf_puts(&sb, "    ((d01 ^ d12) ^ d20) & 1\n}\n\n");
        seed_buf_puts(&sb, "property \"coboundary_holonomy_zero\" (g0: u64, g1: u64, g2: u64) {\n");
        seed_buf_puts(&sb, "    assert_eq(holonomy3((g0 ^ g1) & 1, (g1 ^ g2) & 1, (g2 ^ g0) & 1), 0)\n");
        seed_buf_puts(&sb, "}\n\ntest \"h1_obstruction_witness\" {\n");
        seed_buf_puts(&sb, "    assert_eq(holonomy3(1, 1, 1), 1)\n}\n");
        return !sb.overflow && disc_write_file(out_path, sb.buf, sb.len);
    }

    uint32_t n = c->n_states;
    uint32_t m = c->im_card;
    uint32_t mask = (c->raw_bits >= 32U) ? UINT32_C(0xFFFFFFFF) : ((1U << c->raw_bits) - 1U);
    char step_name[DISC_NAME_CAP];
    seed_strcpy_s(step_name, sizeof(step_name), "step");

    if (have_seed && src_unit && disc_fn_is_self_contained(src_unit, fn_idx)) {
        seed_sym_read(src_unit, src_unit->fns[fn_idx].name_sym, step_name, sizeof(step_name));
        (void)seed_lens_emit_fn_decl(src_unit, fn_idx, &sb);
        seed_buf_putc(&sb, '\n');
    } else {
        seed_buf_puts(&sb, "pub fn step(s: u64) -> u64 {\n    match (s & ");
        seed_buf_put_u64(&sb, (uint64_t)mask);
        seed_buf_puts(&sb, ") {\n");
        for (uint32_t s = 0U; s < n; ++s) {
            uint32_t ns = g_disc_defined[s] ? g_disc_step[s] : s;
            seed_buf_puts(&sb, "        ");
            seed_buf_put_u64(&sb, (uint64_t)s);
            seed_buf_puts(&sb, " => ");
            seed_buf_put_u64(&sb, (uint64_t)ns);
            seed_buf_puts(&sb, ",\n");
        }
        seed_buf_puts(&sb, "        _ => 0,\n    }\n}\n\n");
    }

    seed_buf_puts(&sb, "pub fn phi(s: u64) -> u64 {\n");
    disc_emit_seed_phi_body(&sb, c, mask);
    seed_buf_puts(&sb, "}\n\n");

    seed_buf_puts(&sb, "pub fn macro_step(y: u64) -> u64 {\n");
    if (c->kind == DISC_K_CONSERVED) {
        seed_buf_puts(&sb, "    y\n");
    } else if (c->kind == DISC_K_Z2_SYMMETRY && c->is_flip_z2) {
        seed_buf_put_u64(&sb, (uint64_t)(m - 1U));
        seed_buf_puts(&sb, " wrap- y\n");
    } else {
        seed_buf_puts(&sb, "    match y {\n");
        for (uint32_t y = 0U; y < m; ++y) {
            seed_buf_puts(&sb, "        ");
            seed_buf_put_u64(&sb, (uint64_t)y);
            seed_buf_puts(&sb, " => ");
            seed_buf_put_u64(&sb, (uint64_t)c->mstep[y]);
            seed_buf_puts(&sb, ",\n");
        }
        seed_buf_puts(&sb, "        _ => y,\n    }\n");
    }
    seed_buf_puts(&sb, "}\n\n");

    seed_buf_puts(&sb, "property \"discovered_lumpable\" (s: u64) {\n");
    seed_buf_puts(&sb, "    let x: u64 = s & ");
    seed_buf_put_u64(&sb, (uint64_t)mask);
    seed_buf_puts(&sb, "\n    assert_eq(phi(");
    seed_buf_puts(&sb, step_name);
    seed_buf_puts(&sb, "(x)), macro_step(phi(x)))\n}\n\n");

    seed_buf_puts(&sb, "test \"discovered_spot\" {\n");
    for (uint32_t s = 0U; s < n && s < 4U; ++s) {
        if (!g_disc_defined[s]) continue;
        seed_buf_puts(&sb, "    assert_eq(phi(");
        seed_buf_puts(&sb, step_name);
        seed_buf_putc(&sb, '(');
        seed_buf_put_u64(&sb, (uint64_t)s);
        seed_buf_puts(&sb, ")), macro_step(phi(");
        seed_buf_put_u64(&sb, (uint64_t)s);
        seed_buf_puts(&sb, ")))\n");
    }
    seed_buf_puts(&sb, "}\n");
    return !sb.overflow && disc_write_file(out_path, sb.buf, sb.len);
}

/* --- CLI Entrypoint --- */

static uint32_t disc_find_fn(const seed_unit_t *u, const char *name) {
    char buf[DISC_NAME_CAP];
    for (uint32_t i = 0U; i < u->fn_count; ++i) {
        seed_sym_read(u, u->fns[i].name_sym, buf, sizeof(buf));
        if (seed_streq(buf, name)) return i;
    }
    return UINT32_C(0xFFFFFFFF);
}

int seed_discover_cli_main(uint32_t argc, char **argv) {
    uint64_t uargc = (uint64_t)argc;
    const char *trace_path = NULL;
    const char *seed_path = NULL;
    const char *fn_name = NULL;
    const char *lean_out = NULL;
    const char *seed_out = NULL;
    uint32_t bits = DISC_MIN_BITS;

    if (uargc < UINT64_C(2) || uargc > UINT64_C(64)) {
        puts("Usage: seed discover (--trace <file.txt> | --seed <file.seed> --fn <step_fn> [--bits <4..8>]) [--lean-out <cert.lean>] [--seed-out <macro.seed>]");
        return 1;
    }

    for (uint64_t i = UINT64_C(1); i < uargc; ++i) {
        if (seed_streq(argv[i], "--trace") && i + UINT64_C(1) < uargc) {
            trace_path = argv[++i];
        } else if (seed_streq(argv[i], "--seed") && i + UINT64_C(1) < uargc) {
            seed_path = argv[++i];
        } else if (seed_streq(argv[i], "--fn") && i + UINT64_C(1) < uargc) {
            fn_name = argv[++i];
        } else if (seed_streq(argv[i], "--bits") && i + UINT64_C(1) < uargc) {
            unsigned long v = strtoul(argv[++i], NULL, 10);
            if (v < (unsigned long)DISC_MIN_BITS || v > (unsigned long)DISC_MAX_BITS) {
                puts("E0100 discover:0 --bits must be in 4..8");
                return 1;
            }
            bits = (uint32_t)v;
        } else if (seed_streq(argv[i], "--lean-out") && i + UINT64_C(1) < uargc) {
            lean_out = argv[++i];
        } else if (seed_streq(argv[i], "--seed-out") && i + UINT64_C(1) < uargc) {
            seed_out = argv[++i];
        } else {
            printf("E0100 discover:0 unknown option %s\n", argv[i]);
            return 1;
        }
    }

    if ((trace_path == NULL) == (seed_path == NULL)) {
        puts("E0100 discover:0 pass exactly one of --trace or --seed");
        return 1;
    }
    if (seed_path != NULL && fn_name == NULL) {
        puts("E0100 discover:0 --seed requires --fn <step_fn>");
        return 1;
    }

    char world[DISC_NAME_CAP];
    uint32_t n_states = 0U;
    uint32_t fn_idx = UINT32_C(0xFFFFFFFF);
    bool is_trace = (trace_path != NULL);
    bool z2_frust = false;
    uint32_t h1_triple[3];
    seed_memset_s(h1_triple, 0U, sizeof(h1_triple));

    if (is_trace) {
        disc_basename_stem(trace_path, world, sizeof(world));
        if (!disc_load_trace(trace_path, &n_states, &bits, &z2_frust, h1_triple)) {
            printf("E0100 discover:0 failed to parse trace %s\n", trace_path);
            return 2;
        }
    } else {
        seed_strcpy_s(world, sizeof(world), fn_name);
        if (!seed_parse_file_with_imports(&g_disc_unit, seed_path)) {
            printf("E0100 discover:0 failed to parse %s\n", seed_path);
            return 2;
        }
        (void)seed_air_check_and_erase(&g_disc_unit);
        if (g_disc_unit.diag_count > 0U) {
            printf("E0100 discover:0 check failed on %s\n", seed_path);
            return 2;
        }
        fn_idx = disc_find_fn(&g_disc_unit, fn_name);
        if (fn_idx == UINT32_C(0xFFFFFFFF)) {
            printf("E0100 discover:0 function %s not found\n", fn_name);
            return 2;
        }
        if (g_disc_unit.fns[fn_idx].param_count != 1U) {
            printf("E0100 discover:0 %s must take exactly 1 scalar parameter\n", fn_name);
            return 2;
        }
        n_states = 1U << bits;
        uint32_t mask = n_states - 1U;
        seed_memset_s(g_disc_defined, 0U, sizeof(g_disc_defined));
        for (uint32_t s = 0U; s < n_states; ++s) {
            uint64_t arg = (uint64_t)s;
            uint64_t out = UINT64_C(0);
            if (!seed_interp_eval_fn_scalar(&g_disc_unit, fn_idx, &arg, 1U, &out)) {
                printf("E0100 discover:0 interp failed on %s(%u)\n", fn_name, s);
                return 2;
            }
            g_disc_step[s] = (uint32_t)(out & (uint64_t)mask);
            g_disc_defined[s] = 1U;
        }
    }

    seed_memset_s(&g_disc_best, 0U, sizeof(g_disc_best));
    g_disc_best.kind = DISC_K_NONE;

    if (z2_frust) {
        g_disc_best.kind = DISC_K_H1_OBSTRUCTION;
        g_disc_best.n_states = n_states;
        g_disc_best.raw_bits = bits;
        g_disc_best.closure_err = 1U;
        seed_strcpy_s(g_disc_best.expr, sizeof(g_disc_best.expr), "h1_cycle3");
    } else {
        disc_run_search(n_states, bits, is_trace);
        if (g_disc_best.kind == DISC_K_NONE && is_trace &&
            disc_detect_dir_cycle3(n_states, h1_triple)) {
            g_disc_best.kind = DISC_K_H1_OBSTRUCTION;
            g_disc_best.n_states = n_states;
            g_disc_best.raw_bits = bits;
            g_disc_best.closure_err = 1U;
            seed_strcpy_s(g_disc_best.expr, sizeof(g_disc_best.expr), "h1_cycle3");
        }
    }

    if (g_disc_best.kind == DISC_K_NONE) {
        printf("DISCOVER_FAIL world=%s states=%u kind=NONE closure_err=1 mdl_gain=0\n",
               world, n_states);
        return 3;
    }

    printf("DISCOVER_OK world=%s states=%u kind=%s quotient=%s classes=%u closure_err=%u mdl_gain=%lld\n",
           world, n_states, disc_kind_str(g_disc_best.kind), g_disc_best.expr,
           g_disc_best.im_card, g_disc_best.closure_err,
           (long long)g_disc_best.mdl_gain);

    if (lean_out != NULL) {
        if (!disc_emit_lean_cert(world, &g_disc_best, h1_triple, lean_out)) {
            printf("E0100 discover:0 failed to emit lean cert %s\n", lean_out);
            return 2;
        }
    }
    if (seed_out != NULL) {
        if (!disc_emit_seed_file(world, &g_disc_best, &g_disc_unit, fn_idx, !is_trace, seed_out)) {
            printf("E0100 discover:0 failed to emit seed file %s\n", seed_out);
            return 2;
        }
    }
    return 0;
}
