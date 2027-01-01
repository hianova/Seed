/* SPDX-License-Identifier: MIT */
#include <dirent.h>
#include <stdio.h>
#include <sys/stat.h>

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
uint64_t seed_mdl_kt_bits(const seed_unit_t *u) {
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
uint64_t seed_mdl_motif_hash(const seed_unit_t *u, uint32_t i) {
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

/* ============================================================================
 * Per-Function alpha-MDL Clone Scanner & Infra/Payload Ratio Gate (v5.0)
 * ============================================================================
 * Fixes the 4 blind spots discovered in whole-file sequential alpha-ID MDL:
 *   1. Resets alpha identifier table (v0..vN) at the start of EVERY function.
 *   2. Uses max(alpha_jaccard, raw_jaccard) over 4-token bottom-64 MinHash.
 *   3. Indexes both .c/.h (infra_loc) and .seed (payload_loc) together.
 *   4. Flags cross-file FUNC_CLONE when sim_pct >= 75 and tokens >= 32.
 * ============================================================================ */

#define MS_MAX_FUNCS   2048U
#define MS_MAX_FILES   512U
#define MS_SIG_K       64U
#define MS_TOK_CAP     4096U
#define MS_ALPHA_CAP   256U
#define MS_NAME_CAP    64U
#define MS_PATH_CAP    192U
#define MS_MIN_TOKENS  120U
#define MS_CLONE_PCT   75U
static uint32_t g_ms_min_tokens = MS_MIN_TOKENS;

typedef struct {
    char path[MS_PATH_CAP];
    char name[MS_NAME_CAP];
    uint32_t tok_count;
    uint32_t sig_len;
    uint32_t raw_sig_len;
    uint64_t sig[MS_SIG_K];
    uint64_t raw_sig[MS_SIG_K];
} ms_func_t;

static ms_func_t g_ms_funcs[MS_MAX_FUNCS];
static uint32_t g_ms_func_cnt;
static uint32_t g_ms_file_cnt;
static uint32_t g_ms_func_trunc;
static uint32_t g_ms_file_trunc;
static uint32_t g_ms_path_trunc;
static uint64_t g_ms_infra_loc;
static uint64_t g_ms_payload_loc;
static char g_ms_buf[SEED_MAX_SRC];
static uint64_t g_ms_alpha_h[MS_ALPHA_CAP];
static uint32_t g_ms_alpha_cnt;
static uint64_t g_ms_atok[MS_TOK_CAP];
static uint64_t g_ms_rtok[MS_TOK_CAP];

static bool ms_is_alpha(char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
}

static bool ms_is_alnum(char c) {
    return ms_is_alpha(c) || (c >= '0' && c <= '9');
}

static uint64_t ms_fnv_step(uint64_t h, uint64_t v) {
    return (h ^ v) * UINT64_C(0x100000001B3);
}

static uint64_t ms_fnv_str(const char *s, size_t len) {
    uint64_t h = UINT64_C(0xCBF29CE484222325);
    for (size_t i = 0U; i < len; ++i) {
        h = ms_fnv_step(h, (uint64_t)(uint8_t)s[i]);
    }
    return h;
}

static bool ms_memeq(const char *a, const char *b, size_t n) {
    for (size_t i = 0U; i < n; ++i) {
        if (a[i] != b[i]) return false;
    }
    return true;
}

static bool ms_is_kw(const char *s, size_t n) {
    static const char *const kKw[] = {
        "if", "else", "for", "while", "do", "switch", "case", "default",
        "return", "break", "continue", "static", "const", "struct", "enum",
        "typedef", "sizeof", "void", "bool", "true", "false", "NULL",
        "uint8_t", "uint16_t", "uint32_t", "uint64_t",
        "int8_t", "int16_t", "int32_t", "int64_t", "size_t", "int", "char",
        "fn", "let", "mut", "match", "step", "where", "pub", "priv", NULL
    };
    for (uint32_t i = 0U; kKw[i] != NULL; ++i) {
        size_t kl = seed_strlen(kKw[i]);
        if (kl == n && ms_memeq(s, kKw[i], n)) return true;
    }
    return false;
}

static bool ms_has_ext(const char *name, const char *ext) {
    size_t nl = seed_strlen(name);
    size_t el = seed_strlen(ext);
    return nl > el && ms_memeq(name + (nl - el), ext, el);
}

static uint32_t ms_alpha_intern(uint64_t h) {
    for (uint32_t i = 0U; i < g_ms_alpha_cnt; ++i) {
        if (g_ms_alpha_h[i] == h) return i;
    }
    if (g_ms_alpha_cnt < MS_ALPHA_CAP) {
        uint32_t id = g_ms_alpha_cnt++;
        g_ms_alpha_h[id] = h;
        return id;
    }
    return (uint32_t)(h & (uint64_t)(MS_ALPHA_CAP - 1U));
}

static void ms_insert_sig(uint64_t *sig, uint32_t *sig_len, uint64_t h) {
    if (h == UINT64_C(0)) h = UINT64_C(1);
    uint32_t n = *sig_len;
    for (uint32_t i = 0U; i < n; ++i) {
        if (sig[i] == h) return;
        if (h < sig[i]) {
            uint32_t lim = (n < MS_SIG_K) ? n : (MS_SIG_K - 1U);
            for (uint32_t j = lim; j > i; --j) sig[j] = sig[j - 1U];
            sig[i] = h;
            if (n < MS_SIG_K) *sig_len = n + 1U;
            return;
        }
    }
    if (n < MS_SIG_K) {
        sig[n] = h;
        *sig_len = n + 1U;
    }
}

static uint32_t ms_sig_jaccard_pct(const uint64_t *a, uint32_t na,
                                   const uint64_t *b, uint32_t nb) {
    if (na == 0U || nb == 0U) return 0U;
    uint32_t ia = 0U, ib = 0U, inter = 0U, uni = 0U;
    while (ia < na && ib < nb && uni < MS_SIG_K) {
        if (a[ia] == b[ib]) { inter++; uni++; ia++; ib++; }
        else if (a[ia] < b[ib]) { uni++; ia++; }
        else { uni++; ib++; }
    }
    while (ia < na && uni < MS_SIG_K) { uni++; ia++; }
    while (ib < nb && uni < MS_SIG_K) { uni++; ib++; }
    if (uni == 0U) return 0U;
    return (uint32_t)mdl_u64_div_approx((uint64_t)inter * UINT64_C(100), (uint64_t)uni);
}

static void ms_index_func_body(const char *path, const char *name,
                               const char *body, size_t blen) {
    if (blen < 16U) return;
    if (g_ms_func_cnt >= MS_MAX_FUNCS) {
        g_ms_func_trunc++;
        return;
    }
    if (seed_strlen(path) >= MS_PATH_CAP) {
        g_ms_path_trunc++;
        return;
    }
    g_ms_alpha_cnt = 0U; /* RESET alpha ID table per function! */
    uint32_t tc = 0U;
    size_t i = 0U;
    while (i < blen && tc < MS_TOK_CAP) {
        char c = body[i];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') { i++; continue; }
        if (c == '/' && i + 1U < blen && body[i + 1U] == '/') {
            while (i < blen && body[i] != '\n') i++;
            continue;
        }
        if (c == '/' && i + 1U < blen && body[i + 1U] == '*') {
            i += 2U;
            while (i + 1U < blen && !(body[i] == '*' && body[i + 1U] == '/')) i++;
            i = (i + 1U < blen) ? (i + 2U) : blen;
            continue;
        }
        if (c == '"' || c == '\'') {
            char q = c;
            i++;
            while (i < blen) {
                if (body[i] == '\\' && i + 1U < blen) { i += 2U; continue; }
                if (body[i] == q) { i++; break; }
                i++;
            }
            g_ms_atok[tc] = UINT64_C(0x5354524C);
            g_ms_rtok[tc] = UINT64_C(0x5354524C);
            tc++;
            continue;
        }
        if (c >= '0' && c <= '9') {
            size_t st = i;
            while (i < blen && (ms_is_alnum(body[i]) || body[i] == '.')) i++;
            g_ms_atok[tc] = UINT64_C(0x4E554D4C);
            g_ms_rtok[tc] = ms_fnv_str(body + st, i - st);
            tc++;
            continue;
        }
        if (ms_is_alpha(c)) {
            size_t st = i;
            while (i < blen && ms_is_alnum(body[i])) i++;
            size_t tl = i - st;
            uint64_t rh = ms_fnv_str(body + st, tl);
            g_ms_rtok[tc] = rh;
            if (ms_is_kw(body + st, tl)) {
                g_ms_atok[tc] = rh;
            } else {
                uint32_t aid = ms_alpha_intern(rh);
                g_ms_atok[tc] = UINT64_C(0xA1F00000) + (uint64_t)aid;
            }
            tc++;
            continue;
        }
        g_ms_atok[tc] = (uint64_t)(uint8_t)c;
        g_ms_rtok[tc] = (uint64_t)(uint8_t)c;
        tc++;
        i++;
    }
    if (tc < g_ms_min_tokens) return;
    ms_func_t *fn = &g_ms_funcs[g_ms_func_cnt++];
    seed_strcpy_s(fn->path, sizeof(fn->path), path);
    seed_strcpy_s(fn->name, sizeof(fn->name), name);
    fn->tok_count = tc;
    fn->sig_len = 0U;
    fn->raw_sig_len = 0U;
    for (uint32_t t = 0U; t + 4U <= tc; ++t) {
        uint64_t ah = UINT64_C(0xCBF29CE484222325);
        uint64_t rh = UINT64_C(0xCBF29CE484222325);
        for (uint32_t k = 0U; k < 4U; ++k) {
            ah = ms_fnv_step(ah, g_ms_atok[t + k]);
            rh = ms_fnv_step(rh, g_ms_rtok[t + k]);
        }
        ms_insert_sig(fn->sig, &fn->sig_len, ah);
        ms_insert_sig(fn->raw_sig, &fn->raw_sig_len, rh);
    }
}

static void ms_scan_file(const char *path, bool is_seed) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return;
    size_t len = fread(g_ms_buf, 1U, sizeof(g_ms_buf) - 1U, fp);
    fclose(fp);
    if (len == 0U) return;
    g_ms_buf[len] = '\0';
    g_ms_file_cnt++;

    uint64_t loc = UINT64_C(0);
    for (size_t i = 0U; i < len; ++i) {
        if (g_ms_buf[i] == '\n') loc++;
    }
    if (g_ms_buf[len - 1U] != '\n') loc++;
    if (is_seed) g_ms_payload_loc += loc;
    else g_ms_infra_loc += loc;

    /* Extract top-level functions (brace depth 0 -> 1 -> 0) */
    size_t i = 0U;
    uint32_t depth = 0U;
    size_t fn_start = 0U;
    char cur_name[MS_NAME_CAP];
    cur_name[0] = '\0';
    bool in_func = false;
    bool prev_paren_close = false;
    char last_id[MS_NAME_CAP];
    last_id[0] = '\0';
    char cand_name[MS_NAME_CAP];
    cand_name[0] = '\0';

    while (i < len) {
        char c = g_ms_buf[i];
        if (c == '/' && i + 1U < len && g_ms_buf[i + 1U] == '/') {
            while (i < len && g_ms_buf[i] != '\n') i++;
            continue;
        }
        if (c == '/' && i + 1U < len && g_ms_buf[i + 1U] == '*') {
            i += 2U;
            while (i + 1U < len && !(g_ms_buf[i] == '*' && g_ms_buf[i + 1U] == '/')) i++;
            i = (i + 1U < len) ? (i + 2U) : len;
            continue;
        }
        if (c == '"' || c == '\'') {
            char q = c;
            i++;
            while (i < len) {
                if (g_ms_buf[i] == '\\' && i + 1U < len) { i += 2U; continue; }
                if (g_ms_buf[i] == q) { i++; break; }
                i++;
            }
            continue;
        }
        if (depth == 0U && ms_is_alpha(c)) {
            size_t st = i;
            while (i < len && ms_is_alnum(g_ms_buf[i])) i++;
            size_t tl = i - st;
            if (tl > 0U && tl < MS_NAME_CAP) {
                seed_memcpy_s(last_id, g_ms_buf + st, tl);
                last_id[tl] = '\0';
            }
            continue;
        }
        if (depth == 0U && c == '(') {
            seed_strcpy_s(cand_name, sizeof(cand_name), last_id);
        } else if (depth == 0U && c == ')') {
            prev_paren_close = true;
        } else if (depth == 0U && c == ';') {
            prev_paren_close = false;
            cand_name[0] = '\0';
        }
        if (c == '{') {
            if (depth == 0U && prev_paren_close && cand_name[0] != '\0') {
                in_func = true;
                fn_start = i;
                seed_strcpy_s(cur_name, sizeof(cur_name), cand_name);
            }
            depth++;
            prev_paren_close = false;
        } else if (c == '}') {
            if (depth > 0U) depth--;
            if (depth == 0U && in_func) {
                ms_index_func_body(path, cur_name, g_ms_buf + fn_start, (i + 1U) - fn_start);
                in_func = false;
                cur_name[0] = '\0';
            }
        }
        i++;
    }
}

static void ms_walk_dir(const char *dir, uint32_t rec_depth) {
    if (rec_depth > 8U) return;
    if (g_ms_file_cnt >= MS_MAX_FILES) {
        g_ms_file_trunc++;
        return;
    }
    DIR *dp = opendir(dir);
    if (!dp) return;
    struct dirent *de;
    while ((de = readdir(dp)) != NULL) {
        const char *nm = de->d_name;
        if (nm[0] == '.') continue;
        if (seed_streq(nm, "build") || seed_streq(nm, "node_modules") ||
            seed_streq(nm, "target") || seed_streq(nm, "vendor")) {
            continue;
        }
        if (g_ms_file_cnt >= MS_MAX_FILES) {
            g_ms_file_trunc++;
            break;
        }
        char full[512];
        size_t dl = seed_strlen(dir);
        int n = (dl > 0U && dir[dl - 1U] == '/')
                    ? snprintf(full, sizeof(full), "%s%s", dir, nm)
                    : snprintf(full, sizeof(full), "%s/%s", dir, nm);
        if (n <= 0 || (size_t)n >= sizeof(full)) {
            g_ms_path_trunc++;
            continue;
        }
        struct stat st;
        if (lstat(full, &st) != 0 || S_ISLNK(st.st_mode)) continue;
        if (S_ISDIR(st.st_mode)) {
            ms_walk_dir(full, rec_depth + 1U);
        } else if (S_ISREG(st.st_mode)) {
            if (ms_has_ext(nm, ".c") || ms_has_ext(nm, ".h")) {
                ms_scan_file(full, false);
            } else if (ms_has_ext(nm, ".seed")) {
                ms_scan_file(full, true);
            }
        }
    }
    closedir(dp);
}

static int mdl_scan_cli(uint32_t argc, char **argv) {
    const char *dir = NULL;
    bool strict = false;
    uint32_t max_ratio = 0U;
    g_ms_min_tokens = MS_MIN_TOKENS;
    for (uint32_t i = 1U; i < argc; ++i) {
        if (seed_streq(argv[i], "--scan")) {
            if (i + 1U < argc && argv[i + 1U][0] != '-') {
                dir = argv[++i];
            }
        } else if (seed_streq(argv[i], "--strict")) {
            strict = true;
        } else if (seed_streq(argv[i], "--min-tokens") && i + 1U < argc) {
            const char *s = argv[++i];
            uint32_t v = 0U;
            for (size_t k = 0U; s[k] >= '0' && s[k] <= '9' && k < 8U; ++k) {
                v = v * 10U + (uint32_t)(uint8_t)(s[k] - '0');
            }
            if (v >= 8U) g_ms_min_tokens = v;
        } else if (seed_streq(argv[i], "--max-ratio") && i + 1U < argc) {
            const char *s = argv[++i];
            uint32_t v = 0U;
            for (size_t k = 0U; s[k] >= '0' && s[k] <= '9' && k < 8U; ++k) {
                v = v * 10U + (uint32_t)(uint8_t)(s[k] - '0');
            }
            max_ratio = v;
        } else if (!dir && argv[i][0] != '-') {
            dir = argv[i];
        }
    }
    if (!dir) dir = ".";
    g_ms_func_cnt = 0U;
    g_ms_file_cnt = 0U;
    g_ms_func_trunc = 0U;
    g_ms_file_trunc = 0U;
    g_ms_path_trunc = 0U;
    g_ms_infra_loc = UINT64_C(0);
    g_ms_payload_loc = UINT64_C(0);
    ms_walk_dir(dir, 0U);

    uint32_t clones = 0U;
    for (uint32_t i = 0U; i < g_ms_func_cnt; ++i) {
        const ms_func_t *fa = &g_ms_funcs[i];
        for (uint32_t j = i + 1U; j < g_ms_func_cnt; ++j) {
            const ms_func_t *fb = &g_ms_funcs[j];
            if (seed_streq(fa->path, fb->path)) continue;
            uint32_t asim = ms_sig_jaccard_pct(fa->sig, fa->sig_len, fb->sig, fb->sig_len);
            uint32_t rsim = ms_sig_jaccard_pct(fa->raw_sig, fa->raw_sig_len,
                                               fb->raw_sig, fb->raw_sig_len);
            uint32_t sim = (asim >= rsim) ? asim : rsim;
            if (sim >= MS_CLONE_PCT) {
                clones++;
                printf("FUNC_CLONE sim=%u%% a=%s:%s(%u) b=%s:%s(%u) mode=%s\n",
                       sim, fa->path, fa->name, fa->tok_count,
                       fb->path, fb->name, fb->tok_count,
                       (asim >= rsim) ? "alpha" : "raw");
            }
        }
    }
    uint64_t ratio_x10 = (g_ms_payload_loc > UINT64_C(0))
                             ? mdl_u64_div_approx(g_ms_infra_loc * UINT64_C(10), g_ms_payload_loc)
                             : UINT64_C(0);
    printf("MDL_SCAN dir=%s files=%u funcs=%u infra_loc=%llu payload_loc=%llu ratio_x10=%llu clones=%u\n",
           dir, g_ms_file_cnt, g_ms_func_cnt,
           (unsigned long long)g_ms_infra_loc,
           (unsigned long long)g_ms_payload_loc,
           (unsigned long long)ratio_x10, clones);
    bool overflow = (g_ms_func_trunc > 0U || g_ms_file_trunc > 0U || g_ms_path_trunc > 0U);
    if (overflow) {
        fprintf(stderr, "MDL_SCAN_OVERFLOW truncated_files=%u truncated_funcs=%u truncated_paths=%u\n",
                g_ms_file_trunc, g_ms_func_trunc, g_ms_path_trunc);
    }
    bool ratio_bad = (max_ratio > 0U && g_ms_payload_loc > UINT64_C(0) &&
                      ratio_x10 > (uint64_t)max_ratio * UINT64_C(10));
    if (strict && (clones > 0U || ratio_bad || overflow)) return 1;
    return 0;
}

int seed_mdl_cli_main(uint32_t argc, char **argv) {
    uint64_t uargc = (uint64_t)argc;
    if (uargc < UINT64_C(2) || uargc > UINT64_C(64)) {
        puts("Usage: seed mdl <a.seed> [b.seed] | seed mdl --scan <dir> [--strict] [--max-ratio N] [--min-tokens N]");
        return 1;
    }
    for (uint64_t i = UINT64_C(1); i < uargc; ++i) {
        if (seed_streq(argv[i], "--scan")) {
            return mdl_scan_cli(argc, argv);
        }
    }
    size_t sdgc_a = 0U;
    if (!mdl_load_unit(argv[1], &g_mdl_a, &sdgc_a)) {
        printf("E0100 mdl:0 failed to load/check %s\n", argv[1]);
        return 2;
    }
    uint64_t kt_a = seed_mdl_kt_bits(&g_mdl_a);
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
    uint64_t kt_b = seed_mdl_kt_bits(&g_mdl_b);

    /* Count alpha-invariant shared local skeleton motifs (O(|A| + |B|) hash set) */
    uint64_t set_a[1024];
    uint8_t used_a[1024];
    seed_memset_s(used_a, 0U, sizeof(used_a));
    uint64_t uniq_a = UINT64_C(0);
    for (uint32_t i = 1U; i < g_mdl_a.skel_count; ++i) {
        uint64_t mh = seed_mdl_motif_hash(&g_mdl_a, i);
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
        uint64_t mh = seed_mdl_motif_hash(&g_mdl_b, i);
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
