/* SPDX-License-Identifier: MIT */
#define _POSIX_C_SOURCE 200809L
#include <dirent.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#include "seed_common.h"

/* ============================================================================
 * SEED_VCS v0.4 — Zero-Text Content-Addressed Semantic VCS ("SDAG-V")
 * ============================================================================
 *  - Zero-text `.sdat` atoms: compressed binary SDGC (SEED_FLAG_DECLS, src_bytes=0)
 *  - Reconstructed canonically via `seed_sdag_decode_col_full` + `seed_lens_emit_*`
 *  - Single-function incremental `put` and `rm` (10x-50x fewer agent tokens!)
 *  - Superposition wavefunction auto-collapse + lock-free Tombstones
 *  - Dual-parent BFS LCA for arbitrary diamond merge graphs
 *  - Multi-Namespace Root Manifest (`SDMF`) with O(1) L0/L1 ABI skip
 *  - Zero malloc/calloc/realloc/free; atomic tmp+rename writes; NSW-clean
 * ============================================================================ */

#define SEED_VCS_OP_PUT 7U
#define SEED_VCS_OP_RM  8U

typedef struct {
    uint32_t state[8];
    uint64_t bitlen;
    uint8_t data[64];
    uint32_t datalen;
} vcs_sha256_t;

static const uint32_t k_sha256_k[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U, 0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
    0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U, 0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
    0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU, 0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U, 0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
    0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U, 0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
    0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U, 0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U, 0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U, 0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U
};

static inline uint32_t vcs_rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << ((32U - n) & 31U));
}

static void vcs_sha256_transform(vcs_sha256_t *ctx, const uint8_t d[64]) {
    uint32_t m[64];
    for (uint32_t i = 0U, j = 0U; i < 16U; ++i, j += 4U) {
        m[i] = ((uint32_t)d[j] << 24U) | ((uint32_t)d[j + 1U] << 16U) |
               ((uint32_t)d[j + 2U] << 8U) | (uint32_t)d[j + 3U];
    }
    for (uint32_t i = 16U; i < 64U; ++i) {
        uint32_t s0 = vcs_rotr32(m[i - 15U], 7U) ^ vcs_rotr32(m[i - 15U], 18U) ^ (m[i - 15U] >> 3U);
        uint32_t s1 = vcs_rotr32(m[i - 2U], 17U) ^ vcs_rotr32(m[i - 2U], 19U) ^ (m[i - 2U] >> 10U);
        m[i] = m[i - 16U] + s0 + m[i - 7U] + s1;
    }
    uint32_t a = ctx->state[0], b = ctx->state[1], c = ctx->state[2], dv = ctx->state[3];
    uint32_t e = ctx->state[4], f = ctx->state[5], g = ctx->state[6], h = ctx->state[7];
    for (uint32_t i = 0U; i < 64U; ++i) {
        uint32_t S1 = vcs_rotr32(e, 6U) ^ vcs_rotr32(e, 11U) ^ vcs_rotr32(e, 25U);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + k_sha256_k[i] + m[i];
        uint32_t S0 = vcs_rotr32(a, 2U) ^ vcs_rotr32(a, 13U) ^ vcs_rotr32(a, 22U);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h = g; g = f; f = e; e = dv + t1;
        dv = c; c = b; b = a; a = t1 + t2;
    }
    ctx->state[0] += a; ctx->state[1] += b; ctx->state[2] += c; ctx->state[3] += dv;
    ctx->state[4] += e; ctx->state[5] += f; ctx->state[6] += g; ctx->state[7] += h;
}

static void vcs_sha256_init(vcs_sha256_t *ctx) {
    ctx->datalen = 0U;
    ctx->bitlen = UINT64_C(0);
    ctx->state[0] = 0x6a09e667U; ctx->state[1] = 0xbb67ae85U;
    ctx->state[2] = 0x3c6ef372U; ctx->state[3] = 0xa54ff53aU;
    ctx->state[4] = 0x510e527fU; ctx->state[5] = 0x9b05688cU;
    ctx->state[6] = 0x1f83d9abU; ctx->state[7] = 0x5be0cd19U;
}

static void vcs_sha256_update(vcs_sha256_t *ctx, const void *data, size_t len) {
    const uint8_t *p = (const uint8_t *)data;
    for (size_t i = 0U; i < len; ++i) {
        ctx->data[ctx->datalen++] = p[i];
        if (ctx->datalen == 64U) {
            vcs_sha256_transform(ctx, ctx->data);
            ctx->bitlen += UINT64_C(512);
            ctx->datalen = 0U;
        }
    }
}

static void vcs_sha256_u8(vcs_sha256_t *ctx, uint8_t v) { vcs_sha256_update(ctx, &v, 1U); }
static void vcs_sha256_u16(vcs_sha256_t *ctx, uint16_t v) {
    uint8_t b[2];
    seed_put_u16_le(b, v);
    vcs_sha256_update(ctx, b, 2U);
}
static void vcs_sha256_u32(vcs_sha256_t *ctx, uint32_t v) {
    uint8_t b[4];
    seed_put_u32_le(b, v);
    vcs_sha256_update(ctx, b, 4U);
}
static void vcs_sha256_u64(vcs_sha256_t *ctx, uint64_t v) {
    uint8_t b[8];
    seed_put_u64_le(b, v);
    vcs_sha256_update(ctx, b, 8U);
}
static void vcs_sha256_str(vcs_sha256_t *ctx, const char *s) {
    size_t n = seed_strlen(s);
    vcs_sha256_u32(ctx, (uint32_t)n);
    if (n > 0U) vcs_sha256_update(ctx, s, n);
}

static seed_hash128_t vcs_sha256_final128(vcs_sha256_t *ctx) {
    uint32_t i = ctx->datalen;
    if (i < 56U) {
        ctx->data[i++] = 0x80U;
        while (i < 56U) ctx->data[i++] = 0U;
    } else {
        ctx->data[i++] = 0x80U;
        while (i < 64U) ctx->data[i++] = 0U;
        vcs_sha256_transform(ctx, ctx->data);
        seed_memset_s(ctx->data, 0U, 56U);
    }
    ctx->bitlen += (uint64_t)ctx->datalen * UINT64_C(8);
    for (uint32_t b = 0U; b < 8U; ++b) {
        ctx->data[56U + b] = (uint8_t)((ctx->bitlen >> ((7U - b) * 8U)) & UINT64_C(0xFF));
    }
    vcs_sha256_transform(ctx, ctx->data);
    seed_hash128_t out;
    out.hi = ((uint64_t)ctx->state[0] << 32U) | (uint64_t)ctx->state[1];
    out.lo = ((uint64_t)ctx->state[2] << 32U) | (uint64_t)ctx->state[3];
    return out;
}

static bool vcs_h128_eq(seed_hash128_t a, seed_hash128_t b) { return a.hi == b.hi && a.lo == b.lo; }
static bool vcs_h128_is_zero(seed_hash128_t a) { return a.hi == 0U && a.lo == 0U; }
static int vcs_h128_cmp(seed_hash128_t a, seed_hash128_t b) {
    if (a.hi < b.hi) return -1;
    if (a.hi > b.hi) return 1;
    if (a.lo < b.lo) return -1;
    if (a.lo > b.lo) return 1;
    return 0;
}

static void vcs_h128_hex32(seed_hash128_t h, char out[33]) {
    static const char kHex[17] = "0123456789abcdef";
    for (uint32_t i = 0U; i < 16U; ++i) {
        out[i] = kHex[(uint32_t)((h.hi >> ((15U - i) * 4U)) & UINT64_C(0xF))];
        out[16U + i] = kHex[(uint32_t)((h.lo >> ((15U - i) * 4U)) & UINT64_C(0xF))];
    }
    out[32] = '\0';
}

static void vcs_h128_hex16(seed_hash128_t h, char out[17]) {
    char full[33];
    vcs_h128_hex32(h, full);
    for (uint32_t i = 0U; i < 16U; ++i) out[i] = full[i];
    out[16] = '\0';
}

static int vcs_hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return 10 + (c - 'a');
    if (c >= 'A' && c <= 'F') return 10 + (c - 'A');
    return -1;
}

static bool vcs_parse_h128(const char *s, seed_hash128_t *out) {
    if (!s || seed_strlen(s) < 32U) return false;
    uint64_t hi = 0U, lo = 0U;
    for (uint32_t i = 0U; i < 16U; ++i) {
        int v = vcs_hex_val(s[i]);
        if (v < 0) return false;
        hi = (hi << 4U) | (uint64_t)v;
    }
    for (uint32_t i = 0U; i < 16U; ++i) {
        int v = vcs_hex_val(s[16U + i]);
        if (v < 0) return false;
        lo = (lo << 4U) | (uint64_t)v;
    }
    out->hi = hi; out->lo = lo;
    return true;
}

/* --- Static Zero-Heap Working Buffers --- */
typedef struct {
    char ns_name[24];
    uint32_t count;
    seed_vcs_ns_entry_t entries[SEED_VCS_MAX_ENTRIES];
} vcs_ns_table_t;

typedef struct {
    uint32_t ns_count;
    uint32_t link_count;
    seed_vcs_mf_ns_t nss[SEED_VCS_MAX_NS];
    seed_vcs_mf_link_t links[SEED_VCS_MAX_LINKS];
} vcs_manifest_t;

static seed_unit_t g_vcs_unit;
static seed_unit_t g_vcs_atom_unit;
static char g_vcs_src[SEED_MAX_SRC];
static char g_vcs_syn[SEED_MAX_SRC];
static char g_vcs_atom_src[65536];
static char g_vcs_diag[16384];
static uint8_t g_vcs_bin[SEED_MAX_SRC];
static uint8_t g_vcs_sdgc[65536];
static vcs_ns_table_t g_ns_base;
static vcs_ns_table_t g_ns_a;
static vcs_ns_table_t g_ns_b;
static vcs_ns_table_t g_ns_out;
static vcs_ns_table_t g_ns_tmp;
static vcs_manifest_t g_mf;
static uint64_t g_type_abis[SEED_MAX_TYPES];
static uint64_t g_fn_abis[SEED_MAX_FNS];
static uint32_t g_tmp_seq = 0U;

static int vcs_strcmp(const char *a, const char *b) {
    size_t i = 0U;
    while (a[i] != '\0' && b[i] != '\0') {
        if ((uint8_t)a[i] < (uint8_t)b[i]) return -1;
        if ((uint8_t)a[i] > (uint8_t)b[i]) return 1;
        i++;
    }
    if (a[i] == '\0' && b[i] != '\0') return -1;
    if (a[i] != '\0' && b[i] == '\0') return 1;
    return 0;
}

static bool vcs_prefix_eq(const char *s, const char *pfx) {
    size_t n = seed_strlen(pfx);
    for (size_t i = 0U; i < n; ++i) {
        if (s[i] != pfx[i]) return false;
    }
    return true;
}

static double vcs_now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1000000.0;
}

static void vcs_mkdir_p(const char *path) {
    char tmp[512];
    seed_strcpy_s(tmp, sizeof(tmp), path);
    size_t n = seed_strlen(tmp);
    for (size_t i = 1U; i < n; ++i) {
        if (tmp[i] == '/') {
            tmp[i] = '\0';
            (void)mkdir(tmp, 0755);
            tmp[i] = '/';
        }
    }
    (void)mkdir(tmp, 0755);
}

static bool vcs_file_exists(const char *path) {
    struct stat st;
    return stat(path, &st) == 0;
}

static size_t vcs_read_file(const char *path, uint8_t *buf, size_t cap) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return 0U;
    size_t n = fread(buf, 1U, cap - 1U, fp);
    fclose(fp);
    buf[n] = 0U;
    return n;
}

static bool vcs_write_atomic(const char *path, const void *buf, size_t len) {
    char tmp[600];
    snprintf(tmp, sizeof(tmp), "%s.tmp.%ld.%u", path, (long)getpid(), ++g_tmp_seq);
    FILE *fp = fopen(tmp, "wb");
    if (!fp) return false;
    size_t w = (len > 0U) ? fwrite(buf, 1U, len, fp) : 0U;
    int cr = fclose(fp);
    if (w != len || cr != 0) {
        (void)unlink(tmp);
        return false;
    }
    if (rename(tmp, path) != 0) {
        (void)unlink(tmp);
        return false;
    }
    return true;
}

static const char *vcs_find_opt(uint64_t argc, char **argv, const char *flag) {
    if (argc < UINT64_C(2)) return NULL;
    for (uint64_t i = UINT64_C(0); i < argc - UINT64_C(1); ++i) {
        if (seed_streq(argv[i], flag)) return argv[i + UINT64_C(1)];
    }
    return NULL;
}

static bool vcs_has_flag(uint64_t argc, char **argv, const char *flag) {
    for (uint64_t i = UINT64_C(0); i < argc; ++i) {
        if (seed_streq(argv[i], flag)) return true;
    }
    return false;
}

static void vcs_join(char *out, size_t cap, const char *a, const char *b) {
    snprintf(out, cap, "%s/%s", a, b);
}

/* --- Alpha-Invariant, Line-Free, Contract-Bound Atom Hashing --- */
static uint64_t vcs_type_abi_hash(const seed_unit_t *u, const seed_type_decl_t *td) {
    vcs_sha256_t h;
    vcs_sha256_init(&h);
    vcs_sha256_u8(&h, td->is_cell64);
    vcs_sha256_u8(&h, td->is_alias);
    vcs_sha256_u32(&h, td->byte_size);
    vcs_sha256_u32(&h, td->max_align);
    vcs_sha256_u32(&h, td->field_count);
    for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
        const seed_field_t *f = &td->fields[fi];
        char fn[SEED_MAX_IDENT];
        seed_sym_read(u, f->name_sym, fn, sizeof(fn));
        vcs_sha256_str(&h, fn);
        vcs_sha256_u8(&h, f->type_kind);
        vcs_sha256_u8(&h, f->bit_width);
        vcs_sha256_u8(&h, f->elem_kind);
        vcs_sha256_u8(&h, f->elem_width);
        vcs_sha256_u16(&h, (uint16_t)f->scale_exp);
        vcs_sha256_u32(&h, f->array_len);
        vcs_sha256_u32(&h, f->byte_offset);
        vcs_sha256_u32(&h, f->byte_size);
    }
    return vcs_sha256_final128(&h).hi;
}

static void vcs_hash_slot(const seed_unit_t *u, uint32_t slot_idx, vcs_sha256_t *h) {
    if (!u || slot_idx >= u->slot_count) {
        vcs_sha256_u8(h, 0U);
        return;
    }
    const seed_slot_rec_t *s = &u->slots[slot_idx];
    vcs_sha256_u8(h, s->type_kind);
    vcs_sha256_u8(h, s->bit_width);
    vcs_sha256_u8(h, s->basis_ring);
    vcs_sha256_u16(h, (uint16_t)s->scale_exp);
    vcs_sha256_u16(h, s->effect_mask);
    vcs_sha256_u16(h, s->magic_cap);
    if (s->type_kind == SEED_TY_VECTOR || s->type_kind == SEED_TY_FIN ||
        s->type_kind == SEED_TY_SHIFT || s->type_kind == SEED_TY_SUPERPOS) {
        vcs_sha256_u32(h, s->aux);
    }
}

static uint64_t vcs_fn_slot_hash(const seed_unit_t *u, const seed_fn_decl_t *fn) {
    vcs_sha256_t h;
    vcs_sha256_init(&h);
    vcs_sha256_u16(&h, fn->effect_mask);
    vcs_sha256_u16(&h, fn->magic_cap);
    if ((fn->effect_mask & SEED_EFF_ERASE) != 0U) {
        vcs_sha256_u32(&h, fn->erase_cap);
    }
    if ((fn->effect_mask & SEED_EFF_SCALE) != 0U) {
        vcs_sha256_u8(&h, fn->scale_depth_max);
    }
    vcs_sha256_u32(&h, fn->param_count);
    for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
        const seed_param_t *p = &fn->params[pi];
        vcs_sha256_u8(&h, p->is_mut);
        vcs_sha256_u8(&h, p->is_secret);
        vcs_sha256_u8(&h, p->is_uniform);
        vcs_sha256_u8(&h, p->is_lane);
        vcs_hash_slot(u, p->slot_idx, &h);
        if (p->type_idx < u->type_count) {
            vcs_sha256_u64(&h, g_type_abis[p->type_idx]);
        }
    }
    vcs_hash_slot(u, fn->ret_slot, &h);
    return vcs_sha256_final128(&h).hi;
}

static int32_t vcs_find_fn_idx(const seed_unit_t *u, uint32_t sym) {
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, sym, target, sizeof(target));
    for (uint32_t i = 0U; i < u->fn_count; ++i) {
        char fn[SEED_MAX_IDENT];
        seed_sym_read(u, u->fns[i].name_sym, fn, sizeof(fn));
        if (seed_streq(fn, target)) return (int32_t)i;
    }
    return -1;
}

static void vcs_hash_subgraph(const seed_unit_t *u, uint32_t node, vcs_sha256_t *h, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 256U) {
        vcs_sha256_u8(h, 0xFFU);
        return;
    }
    const seed_skel_node_t *n = &u->skel[node];
    vcs_sha256_u8(h, n->op);

    switch ((seed_op_t)n->op) {
    case SEED_OP_NOP:
        vcs_hash_subgraph(u, n->a, h, depth + 1U);
        return;
    case SEED_OP_CONST:
        vcs_sha256_u8(h, n->flags);
        vcs_sha256_u32(h, n->a);
        vcs_sha256_u32(h, n->b);
        return;
    case SEED_OP_BOOL:
        vcs_sha256_u32(h, n->a ? 1U : 0U);
        return;
    case SEED_OP_BVAR:
        vcs_sha256_u8(h, n->flags);
        vcs_sha256_u32(h, n->b);
        return;
    case SEED_OP_FN_REF: {
        char rn[SEED_MAX_IDENT];
        seed_sym_read(u, n->a, rn, sizeof(rn));
        vcs_sha256_str(h, rn);
        vcs_sha256_u32(h, n->b);
        return;
    }
    case SEED_OP_CALL: {
        int32_t ci = vcs_find_fn_idx(u, n->a);
        if (ci >= 0) {
            vcs_sha256_u64(h, g_fn_abis[ci]);
        } else {
            char cn[SEED_MAX_IDENT];
            seed_sym_read(u, n->a, cn, sizeof(cn));
            vcs_sha256_str(h, cn);
        }
        vcs_sha256_u32(h, n->c);
        vcs_hash_subgraph(u, n->b, h, depth + 1U);
        return;
    }
    case SEED_OP_ARG:
        vcs_hash_subgraph(u, n->a, h, depth + 1U);
        if (n->b != 0U) vcs_hash_subgraph(u, n->b, h, depth + 1U);
        return;
    case SEED_OP_LET:
        vcs_sha256_u8(h, n->flags);
        vcs_hash_subgraph(u, n->b, h, depth + 1U);
        return;
    case SEED_OP_STEP:
        if (n->flags != 0U) {
            vcs_sha256_u8(h, n->flags);
        }
        vcs_sha256_u32(h, n->a);
        if ((n->flags & 1U) != 0U && n->slot_idx > 0U) {
            vcs_hash_subgraph(u, n->slot_idx, h, depth + 1U);
        }
        vcs_hash_subgraph(u, n->b, h, depth + 1U);
        return;
    case SEED_OP_SLICE_LEN:
        vcs_hash_subgraph(u, n->a, h, depth + 1U);
        return;
    case SEED_OP_SLICE_FROM:
        vcs_hash_subgraph(u, n->a, h, depth + 1U);
        vcs_hash_subgraph(u, n->b, h, depth + 1U);
        return;
    case SEED_OP_SLICE_SUB:
        vcs_hash_subgraph(u, n->a, h, depth + 1U);
        vcs_hash_subgraph(u, n->b, h, depth + 1U);
        vcs_hash_subgraph(u, n->c, h, depth + 1U);
        return;
    case SEED_OP_IF:
        vcs_sha256_u8(h, n->flags);
        vcs_hash_subgraph(u, n->a, h, depth + 1U);
        vcs_hash_subgraph(u, n->b, h, depth + 1U);
        vcs_hash_subgraph(u, n->c & 0xFFFFU, h, depth + 1U);
        return;
    case SEED_OP_MATCH:
        vcs_hash_subgraph(u, n->a, h, depth + 1U);
        vcs_hash_subgraph(u, n->b, h, depth + 1U);
        return;
    case SEED_OP_MATCH_ARM:
        vcs_sha256_u8(h, n->flags);
        if ((n->flags & 8U) != 0U) vcs_hash_subgraph(u, n->a, h, depth + 1U);
        else vcs_sha256_u32(h, n->a);
        vcs_hash_subgraph(u, n->b, h, depth + 1U);
        if (n->c != 0U) vcs_hash_subgraph(u, n->c, h, depth + 1U);
        return;
    case SEED_OP_STRUCT_LIT: {
        char tn[SEED_MAX_IDENT];
        seed_sym_read(u, n->a, tn, sizeof(tn));
        vcs_sha256_str(h, tn);
        vcs_sha256_u32(h, n->c);
        uint32_t cur = n->b;
        uint32_t guard = 0U;
        while (cur > 0U && cur < u->skel_count && guard < 64U) {
            const seed_skel_node_t *arg = &u->skel[cur];
            if (arg->op != SEED_OP_ARG) break;
            char fn_s[SEED_MAX_IDENT];
            seed_sym_read(u, arg->c, fn_s, sizeof(fn_s));
            vcs_sha256_str(h, fn_s);
            vcs_hash_subgraph(u, arg->a, h, depth + 1U);
            cur = arg->b;
            guard++;
        }
        return;
    }
    case SEED_OP_ASSERT_EQ:
        vcs_hash_subgraph(u, n->a, h, depth + 1U);
        vcs_hash_subgraph(u, n->b, h, depth + 1U);
        return;
    case SEED_OP_PROVIDE_SCOPE: {
        char cn[SEED_MAX_IDENT];
        seed_sym_read(u, n->a, cn, sizeof(cn));
        vcs_sha256_str(h, cn);
        vcs_hash_subgraph(u, n->b, h, depth + 1U);
        vcs_hash_subgraph(u, n->c, h, depth + 1U);
        return;
    }
    case SEED_OP_RESCALE:
        vcs_sha256_u32(h, n->b);
        vcs_hash_subgraph(u, n->a, h, depth + 1U);
        return;
    case SEED_OP_MUL_SHR:
    case SEED_OP_INDEX_SET:
    case SEED_OP_SELECT:
        vcs_hash_subgraph(u, n->a, h, depth + 1U);
        vcs_hash_subgraph(u, n->b, h, depth + 1U);
        vcs_hash_subgraph(u, n->c, h, depth + 1U);
        return;
    case SEED_OP_FIELD_GET: {
        char fn[SEED_MAX_IDENT];
        seed_sym_read(u, n->b, fn, sizeof(fn));
        vcs_sha256_str(h, fn);
        vcs_hash_subgraph(u, n->a, h, depth + 1U);
        return;
    }
    case SEED_OP_FIELD_SET: {
        char fn[SEED_MAX_IDENT];
        seed_sym_read(u, n->b, fn, sizeof(fn));
        vcs_sha256_str(h, fn);
        vcs_hash_subgraph(u, n->a, h, depth + 1U);
        vcs_hash_subgraph(u, n->c, h, depth + 1U);
        return;
    }
    case SEED_OP_ARRAY_LIT:
        vcs_sha256_u32(h, n->b);
        vcs_sha256_u32(h, n->c);
        vcs_hash_subgraph(u, n->a, h, depth + 1U);
        return;
    case SEED_OP_NEG:
    case SEED_OP_BNOT:
    case SEED_OP_LNOT:
    case SEED_OP_CLZ:
    case SEED_OP_CTZ:
    case SEED_OP_POPCNT:
    case SEED_OP_LIFT3_FWD:
    case SEED_OP_LIFT3_INV:
    case SEED_OP_FWHT_STEP:
        vcs_hash_subgraph(u, n->a, h, depth + 1U);
        return;
    case SEED_OP_SUPERPOS_UNIFORM:
        vcs_sha256_u32(h, n->a);
        vcs_hash_subgraph(u, n->b, h, depth + 1U);
        return;
    case SEED_OP_BARRIER:
        vcs_sha256_u8(h, n->flags);
        vcs_hash_subgraph(u, n->a, h, depth + 1U);
        return;
    case SEED_OP_ENTROPY:
        vcs_sha256_u8(h, n->flags);
        return;
    default:
        vcs_hash_subgraph(u, n->a, h, depth + 1U);
        vcs_hash_subgraph(u, n->b, h, depth + 1U);
        return;
    }
}

static void vcs_compute_all_abis(const seed_unit_t *u) {
    for (uint32_t ti = 0U; ti < u->type_count; ++ti) g_type_abis[ti] = vcs_type_abi_hash(u, &u->types[ti]);
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) g_fn_abis[fi] = vcs_fn_slot_hash(u, &u->fns[fi]);
}

static seed_hash128_t vcs_make_atom_id(uint8_t kind, uint64_t skel_h, uint64_t slot_h, uint64_t abi_h) {
    vcs_sha256_t h;
    vcs_sha256_init(&h);
    vcs_sha256_u8(&h, kind);
    vcs_sha256_u64(&h, skel_h);
    vcs_sha256_u64(&h, slot_h);
    vcs_sha256_u64(&h, abi_h);
    return vcs_sha256_final128(&h);
}

static void vcs_ns_sort(vcs_ns_table_t *ns) {
    for (uint32_t i = 0U; i < ns->count; ++i) {
        for (uint32_t j = i + 1U; j < ns->count; ++j) {
            if (vcs_strcmp(ns->entries[j].name, ns->entries[i].name) < 0) {
                seed_vcs_ns_entry_t tmp = ns->entries[i];
                ns->entries[i] = ns->entries[j];
                ns->entries[j] = tmp;
            }
        }
    }
}

static int32_t vcs_ns_find(const vcs_ns_table_t *ns, const char *name) {
    for (uint32_t i = 0U; i < ns->count; ++i) {
        if (seed_streq(ns->entries[i].name, name)) return (int32_t)i;
    }
    return -1;
}

static uint64_t vcs_ns_contract_abi(const vcs_ns_table_t *ns) {
    vcs_sha256_t h;
    vcs_sha256_init(&h);
    vcs_sha256_str(&h, ns->ns_name);
    vcs_sha256_u32(&h, ns->count);
    for (uint32_t i = 0U; i < ns->count; ++i) {
        vcs_sha256_str(&h, ns->entries[i].name);
        vcs_sha256_u8(&h, ns->entries[i].kind);
        vcs_sha256_u64(&h, ns->entries[i].abi_hash);
    }
    return vcs_sha256_final128(&h).hi;
}

static seed_hash128_t vcs_write_ns(const char *repo, vcs_ns_table_t *ns) {
    vcs_ns_sort(ns);
    vcs_sha256_t h;
    vcs_sha256_init(&h);
    vcs_sha256_str(&h, ns->ns_name);
    vcs_sha256_u32(&h, ns->count);
    vcs_sha256_update(&h, ns->entries, (size_t)ns->count * sizeof(seed_vcs_ns_entry_t));
    seed_hash128_t nh = vcs_sha256_final128(&h);

    char hex[33], path[600];
    vcs_h128_hex32(nh, hex);
    snprintf(path, sizeof(path), "%s/store/ns/%s.sdns", repo, hex);
    if (!vcs_file_exists(path)) {
        seed_put_u32_le(g_vcs_bin + 0U, SEED_SDNS_MAGIC);
        seed_put_u16_le(g_vcs_bin + 4U, 1U);
        seed_put_u16_le(g_vcs_bin + 6U, 0U);
        seed_put_u32_le(g_vcs_bin + 8U, ns->count);
        seed_put_u32_le(g_vcs_bin + 12U, 0U);
        seed_memset_s(g_vcs_bin + 16U, 0U, 24U);
        seed_strcpy_s((char *)(g_vcs_bin + 16U), 24U, ns->ns_name);
        size_t pos = 40U;
        size_t ebytes = (size_t)ns->count * sizeof(seed_vcs_ns_entry_t);
        if (pos + ebytes <= sizeof(g_vcs_bin)) {
            seed_memcpy_s(g_vcs_bin + pos, ns->entries, ebytes);
            pos += ebytes;
            (void)vcs_write_atomic(path, g_vcs_bin, pos);
        }
    }
    return nh;
}

static bool vcs_load_ns(const char *repo, seed_hash128_t nh, vcs_ns_table_t *out) {
    char hex[33], path[600];
    vcs_h128_hex32(nh, hex);
    snprintf(path, sizeof(path), "%s/store/ns/%s.sdns", repo, hex);
    FILE *fp = fopen(path, "rb");
    if (!fp) return false;
    size_t n = fread(g_vcs_bin, 1U, sizeof(g_vcs_bin), fp);
    fclose(fp);
    if (n < 40U || seed_get_u32_le(g_vcs_bin) != SEED_SDNS_MAGIC) return false;
    uint32_t cnt = seed_get_u32_le(g_vcs_bin + 8U);
    if (cnt > SEED_VCS_MAX_ENTRIES || 40U + (size_t)cnt * sizeof(seed_vcs_ns_entry_t) > n) {
        return false;
    }
    seed_memset_s(out, 0U, sizeof(*out));
    seed_strcpy_s(out->ns_name, sizeof(out->ns_name), (const char *)(g_vcs_bin + 16U));
    out->count = cnt;
    if (cnt > 0U) {
        seed_memcpy_s(out->entries, g_vcs_bin + 40U, (size_t)cnt * sizeof(seed_vcs_ns_entry_t));
    }
    return true;
}

/* Zero-text `.sdat` writer: encodes standalone single-decl mini SDGC (src_bytes == 0!) */
static size_t vcs_encode_decl_sdgc(const char *src_slice, size_t src_len, uint8_t *out_sdgc,
                                   size_t cap) {
    seed_buf_t sb;
    seed_buf_init(&sb, g_vcs_atom_src, sizeof(g_vcs_atom_src));
    seed_buf_puts(&sb, "namespace atom\n\n");
    for (size_t i = 0U; i < src_len; ++i) seed_buf_putc(&sb, src_slice[i]);
    seed_buf_putc(&sb, '\n');
    if (sb.overflow) return 0U;
    (void)seed_parse_source(&g_vcs_atom_unit, g_vcs_atom_src, sb.len);
    if (g_vcs_atom_unit.diag_count > 0U) return 0U;
    return seed_sdag_encode_col_full(&g_vcs_atom_unit, out_sdgc, cap, true, true);
}

static bool vcs_write_atom_sdgc(const char *repo, const seed_vcs_atom_hdr_t *hdr, const char *name,
                                const uint8_t *sdgc, size_t sdgc_len, bool *was_new) {
    char hex[33], path[600];
    vcs_h128_hex32(hdr->atom_id, hex);
    snprintf(path, sizeof(path), "%s/store/atoms/%s.sdat", repo, hex);
    if (vcs_file_exists(path)) {
        if (was_new) *was_new = false;
        return true;
    }
    size_t nlen = seed_strlen(name);
    size_t total = sizeof(*hdr) + nlen + sdgc_len;
    if (total > sizeof(g_vcs_bin)) return false;
    seed_vcs_atom_hdr_t h = *hdr;
    h.name_len = (uint32_t)nlen;
    h.sdgc_bytes = (uint32_t)sdgc_len;
    h.src_bytes = 0U; /* ZERO raw source text stored on disk! */
    seed_memcpy_s(g_vcs_bin + sizeof(h), name, nlen);
    if (sdgc_len > 0U) seed_memcpy_s(g_vcs_bin + sizeof(h) + nlen, sdgc, sdgc_len);
    h.crc32 = seed_crc32_ieee(g_vcs_bin + sizeof(h), nlen + sdgc_len);
    seed_memcpy_s(g_vcs_bin, &h, sizeof(h));
    if (was_new) *was_new = true;
    return vcs_write_atomic(path, g_vcs_bin, total);
}

/* Reconstruct canonical `.seed` declaration text strictly from binary SDGC inside `.sdat` */
static bool vcs_emit_atom_seed(const char *repo, seed_hash128_t id, seed_buf_t *out) {
    char hex[33], path[600];
    vcs_h128_hex32(id, hex);
    snprintf(path, sizeof(path), "%s/store/atoms/%s.sdat", repo, hex);
    FILE *fp = fopen(path, "rb");
    if (!fp) return false;
    size_t n = fread(g_vcs_bin, 1U, sizeof(g_vcs_bin), fp);
    fclose(fp);
    if (n < sizeof(seed_vcs_atom_hdr_t)) return false;
    seed_vcs_atom_hdr_t hdr;
    seed_memcpy_s(&hdr, g_vcs_bin, sizeof(hdr));
    if (hdr.magic != SEED_SDAT_MAGIC) return false;
    size_t off = sizeof(hdr) + (size_t)hdr.name_len;
    if (off + (size_t)hdr.sdgc_bytes > n) return false;
    if (seed_crc32_ieee(g_vcs_bin + sizeof(hdr), (size_t)hdr.name_len + (size_t)hdr.sdgc_bytes) !=
        hdr.crc32) {
        return false;
    }
    if (!seed_sdag_decode_col_full(g_vcs_bin + off, (size_t)hdr.sdgc_bytes, &g_vcs_atom_unit)) {
        return false;
    }
    if (hdr.kind == SEED_VCS_KIND_FN) {
        if (g_vcs_atom_unit.fn_count == 0U) return false;
        return seed_lens_emit_fn_decl(&g_vcs_atom_unit, 0U, out);
    }
    if (g_vcs_atom_unit.type_count == 0U) return false;
    return seed_lens_emit_type_decl(&g_vcs_atom_unit, 0U, out);
}

static seed_hash128_t vcs_write_op(const char *repo, seed_vcs_op_t *op) {
    op->magic = SEED_SDOP_MAGIC;
    op->version = 1U;
    op->op_id.hi = 0U; op->op_id.lo = 0U; op->crc32 = 0U;
    vcs_sha256_t h;
    vcs_sha256_init(&h);
    vcs_sha256_update(&h, op, sizeof(*op));
    op->op_id = vcs_sha256_final128(&h);
    op->crc32 = seed_crc32_ieee((const uint8_t *)op, sizeof(*op) - 4U);
    char hex[33], path[600];
    vcs_h128_hex32(op->op_id, hex);
    snprintf(path, sizeof(path), "%s/store/ops/%s.sdop", repo, hex);
    (void)vcs_write_atomic(path, op, sizeof(*op));
    return op->op_id;
}

static bool vcs_load_op(const char *repo, seed_hash128_t id, seed_vcs_op_t *out) {
    char hex[33], path[600];
    vcs_h128_hex32(id, hex);
    snprintf(path, sizeof(path), "%s/store/ops/%s.sdop", repo, hex);
    FILE *fp = fopen(path, "rb");
    if (!fp) return false;
    size_t n = fread(out, 1U, sizeof(*out), fp);
    fclose(fp);
    return n == sizeof(*out) && out->magic == SEED_SDOP_MAGIC;
}

static bool vcs_write_ref(const char *repo, const char *ref_rel, seed_hash128_t id) {
    char path[600], hex[34];
    snprintf(path, sizeof(path), "%s/refs/%s", repo, ref_rel);
    vcs_h128_hex32(id, hex);
    hex[32] = '\n'; hex[33] = '\0';
    return vcs_write_atomic(path, hex, 33U);
}

static bool vcs_read_ref(const char *repo, const char *ref_rel, seed_hash128_t *out) {
    char path[600], buf[64];
    snprintf(path, sizeof(path), "%s/refs/%s", repo, ref_rel);
    size_t n = vcs_read_file(path, (uint8_t *)buf, sizeof(buf));
    if (n < 32U) return false;
    return vcs_parse_h128(buf, out);
}

static bool vcs_resolve_ref(const char *repo, const char *spec, seed_hash128_t *out) {
    if (!spec) return false;
    if (seed_streq(spec, "HEAD")) return vcs_read_ref(repo, "HEAD", out);
    if (vcs_parse_h128(spec, out)) return true;
    char ch_rel[128];
    snprintf(ch_rel, sizeof(ch_rel), "changes/%s", spec);
    if (vcs_read_ref(repo, ch_rel, out)) return true;
    char dir_path[512];
    vcs_join(dir_path, sizeof(dir_path), repo, "store/ops");
    DIR *dp = opendir(dir_path);
    if (!dp) return false;
    bool found = false;
    struct dirent *de;
    while ((de = readdir(dp)) != NULL) {
        if (vcs_prefix_eq(de->d_name, spec) && seed_strlen(de->d_name) >= 32U) {
            if (vcs_parse_h128(de->d_name, out)) { found = true; break; }
        }
    }
    closedir(dp);
    return found;
}

/* --- Content-Addressed Lock-Free Tombstones (`store/tombstones/<sym>_<skel>.sdtb`) --- */
static void vcs_tomb_path(const char *repo, uint64_t sym_h, uint64_t skel_h, char out[600]) {
    snprintf(out, 600U, "%s/store/tombstones/%016llx_%016llx.sdtb", repo,
             (unsigned long long)sym_h, (unsigned long long)skel_h);
}

static bool vcs_write_tombstone(const char *repo, const char *sym, uint64_t skel_hash,
                                uint32_t fail_code, uint32_t op_seq) {
    uint64_t sym_h = seed_fnv1a64(sym, seed_strlen(sym));
    seed_vcs_tombstone_t tb;
    seed_memset_s(&tb, 0U, sizeof(tb));
    tb.sym_hash = sym_h;
    tb.bad_skel_hash = skel_hash;
    tb.fail_code = fail_code;
    tb.op_seq = op_seq;
    char path[600];
    vcs_tomb_path(repo, sym_h, skel_hash, path);
    return vcs_write_atomic(path, &tb, sizeof(tb));
}

static bool vcs_check_tombstone(const char *repo, const char *sym, uint64_t skel_hash,
                                uint32_t *out_code) {
    uint64_t sym_h = seed_fnv1a64(sym, seed_strlen(sym));
    char path[600];
    vcs_tomb_path(repo, sym_h, skel_hash, path);
    FILE *fp = fopen(path, "rb");
    if (!fp) return false;
    seed_vcs_tombstone_t tb;
    size_t n = fread(&tb, 1U, sizeof(tb), fp);
    fclose(fp);
    if (n == sizeof(tb) && tb.bad_skel_hash == skel_hash) {
        if (out_code) *out_code = tb.fail_code;
        return true;
    }
    return false;
}

static bool vcs_synthesize_ns_source(const char *repo, const vcs_ns_table_t *ns,
                                     char *out_buf, size_t cap, size_t *out_len) {
    seed_buf_t sb;
    seed_buf_init(&sb, out_buf, cap);
    seed_buf_puts(&sb, "namespace ");
    seed_buf_puts(&sb, ns->ns_name[0] ? ns->ns_name : "main");
    seed_buf_puts(&sb, "\n\n");
    for (uint32_t pass = 0U; pass < 2U; ++pass) {
        for (uint32_t i = 0U; i < ns->count; ++i) {
            const seed_vcs_ns_entry_t *e = &ns->entries[i];
            bool is_type = (e->kind != SEED_VCS_KIND_FN);
            if ((pass == 0U) != is_type) continue;
            if (!vcs_emit_atom_seed(repo, e->atom_id, &sb)) return false;
            seed_buf_putc(&sb, '\n');
        }
    }
    if (out_len) *out_len = sb.len;
    return !sb.overflow;
}

/* --- Dual-Parent BFS LCA (handles arbitrary diamond merge graphs!) --- */
static bool vcs_list_contains(const seed_hash128_t *arr, uint32_t cnt, seed_hash128_t id) {
    for (uint32_t i = 0U; i < cnt; ++i) {
        if (vcs_h128_eq(arr[i], id)) return true;
    }
    return false;
}

static bool vcs_find_lca(const char *repo, seed_hash128_t a, seed_hash128_t b,
                         seed_hash128_t *out_lca) {
    static seed_hash128_t anc_a[256];
    static seed_hash128_t q[256];
    uint32_t na = 0U, head = 0U;
    seed_vcs_op_t op;
    if (!vcs_h128_is_zero(a)) anc_a[na++] = a;
    while (head < na) {
        seed_hash128_t cur = anc_a[head++];
        if (!vcs_load_op(repo, cur, &op)) continue;
        if (!vcs_h128_is_zero(op.parent0) && !vcs_list_contains(anc_a, na, op.parent0) && na < 256U) {
            anc_a[na++] = op.parent0;
        }
        if (!vcs_h128_is_zero(op.parent1) && !vcs_list_contains(anc_a, na, op.parent1) && na < 256U) {
            anc_a[na++] = op.parent1;
        }
    }
    uint32_t nq = 0U;
    head = 0U;
    if (!vcs_h128_is_zero(b)) q[nq++] = b;
    while (head < nq) {
        seed_hash128_t cur = q[head++];
        if (vcs_list_contains(anc_a, na, cur)) {
            *out_lca = cur;
            return true;
        }
        if (!vcs_load_op(repo, cur, &op)) continue;
        if (!vcs_h128_is_zero(op.parent0) && !vcs_list_contains(q, nq, op.parent0) && nq < 256U) {
            q[nq++] = op.parent0;
        }
        if (!vcs_h128_is_zero(op.parent1) && !vcs_list_contains(q, nq, op.parent1) && nq < 256U) {
            q[nq++] = op.parent1;
        }
    }
    out_lca->hi = 0U; out_lca->lo = 0U;
    return false;
}

static uint32_t vcs_parse_receipt(const char *s) {
    if (!s) return SEED_RCPT_CHECK;
    uint32_t m = SEED_RCPT_CHECK;
    if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) {
        return (uint32_t)strtoul(s, NULL, 16) | SEED_RCPT_CHECK;
    }
    for (size_t i = 0U; s[i] != '\0'; ++i) {
        if (s[i] == 'b') m |= SEED_RCPT_BUG;
        else if (s[i] == 'a') m |= SEED_RCPT_ASM;
        else if (s[i] == 'c') m |= SEED_RCPT_CT;
        else if (s[i] == 'w') m |= SEED_RCPT_WASM;
        else if (s[i] == 'l') m |= SEED_RCPT_LEAN;
        else if (s[i] == 't') m |= SEED_RCPT_TEST;
    }
    return m;
}

static bool vcs_build_unit_ns(const seed_unit_t *u, const char *src, size_t src_len,
                              const char *repo, bool write_atoms, vcs_ns_table_t *out_ns,
                              uint32_t *out_new_atoms, bool check_tombstones) {
    vcs_compute_all_abis(u);
    seed_memset_s(out_ns, 0U, sizeof(*out_ns));
    seed_strcpy_s(out_ns->ns_name, sizeof(out_ns->ns_name), u->ns_name);
    uint32_t new_cnt = 0U;

    for (uint32_t ti = 0U; ti < u->type_count && out_ns->count < SEED_VCS_MAX_ENTRIES; ++ti) {
        const seed_type_decl_t *td = &u->types[ti];
        char tn[SEED_MAX_IDENT];
        seed_sym_read(u, td->name_sym, tn, sizeof(tn));
        uint8_t kind = td->is_cell64 ? (uint8_t)SEED_VCS_KIND_CELL64 : (uint8_t)SEED_VCS_KIND_TYPE;
        uint64_t abi = g_type_abis[ti];
        seed_hash128_t aid = vcs_make_atom_id(kind, abi, abi, abi);
        uint32_t s0 = td->src_start <= src_len ? td->src_start : 0U;
        uint32_t s1 = (td->src_end <= src_len && td->src_end >= s0) ? td->src_end : (uint32_t)src_len;
        size_t sdgc_len = vcs_encode_decl_sdgc(src + s0, (size_t)(s1 - s0), g_vcs_sdgc, sizeof(g_vcs_sdgc));
        if (sdgc_len == 0U) return false;
        if (write_atoms) {
            seed_vcs_atom_hdr_t hdr;
            seed_memset_s(&hdr, 0U, sizeof(hdr));
            hdr.magic = SEED_SDAT_MAGIC; hdr.version = 1U; hdr.kind = kind;
            hdr.atom_id = aid; hdr.skel_hash = abi; hdr.slot_hash = abi; hdr.abi_hash = abi;
            bool wn = false;
            if (!vcs_write_atom_sdgc(repo, &hdr, tn, g_vcs_sdgc, sdgc_len, &wn)) return false;
            if (wn) new_cnt++;
        }
        seed_vcs_ns_entry_t *e = &out_ns->entries[out_ns->count++];
        seed_memset_s(e, 0U, sizeof(*e));
        seed_strcpy_s(e->name, sizeof(e->name), tn);
        e->kind = kind; e->atom_id = aid; e->skel_hash = abi; e->abi_hash = abi;
        e->sdgc_bytes = (uint32_t)sdgc_len;
    }

    for (uint32_t fi = 0U; fi < u->fn_count && out_ns->count < SEED_VCS_MAX_ENTRIES; ++fi) {
        const seed_fn_decl_t *fn = &u->fns[fi];
        char fname[SEED_MAX_IDENT];
        seed_sym_read(u, fn->name_sym, fname, sizeof(fname));
        vcs_sha256_t sh;
        vcs_sha256_init(&sh);
        vcs_hash_subgraph(u, fn->body_root, &sh, 0U);
        uint64_t skel_h = vcs_sha256_final128(&sh).hi;
        uint64_t slot_h = g_fn_abis[fi];

        if (check_tombstones) {
            uint32_t bad_code = 0U;
            if (vcs_check_tombstone(repo, fname, skel_h, &bad_code)) {
                printf("E0702 %s:0 refuted structure (Tombstone E0%u) | fix: use different impl\n",
                       fname, bad_code);
                return false;
            }
        }
        seed_hash128_t aid = vcs_make_atom_id((uint8_t)SEED_VCS_KIND_FN, skel_h, slot_h, slot_h);
        uint32_t s0 = fn->src_start <= src_len ? fn->src_start : 0U;
        uint32_t s1 = (fn->src_end <= src_len && fn->src_end >= s0) ? fn->src_end : (uint32_t)src_len;
        size_t sdgc_len = vcs_encode_decl_sdgc(src + s0, (size_t)(s1 - s0), g_vcs_sdgc, sizeof(g_vcs_sdgc));
        if (sdgc_len == 0U) return false;
        if (write_atoms) {
            seed_vcs_atom_hdr_t hdr;
            seed_memset_s(&hdr, 0U, sizeof(hdr));
            hdr.magic = SEED_SDAT_MAGIC; hdr.version = 1U; hdr.kind = (uint8_t)SEED_VCS_KIND_FN;
            hdr.atom_id = aid; hdr.skel_hash = skel_h; hdr.slot_hash = slot_h; hdr.abi_hash = slot_h;
            hdr.magic_used = fn->magic_used; hdr.magic_cap = fn->magic_cap;
            hdr.effect_mask = fn->effect_mask;
            bool wn = false;
            if (!vcs_write_atom_sdgc(repo, &hdr, fname, g_vcs_sdgc, sdgc_len, &wn)) return false;
            if (wn) new_cnt++;
        }
        seed_vcs_ns_entry_t *e = &out_ns->entries[out_ns->count++];
        seed_memset_s(e, 0U, sizeof(*e));
        seed_strcpy_s(e->name, sizeof(e->name), fname);
        e->kind = (uint8_t)SEED_VCS_KIND_FN;
        e->magic_used = fn->magic_used;
        e->sdgc_bytes = (uint32_t)sdgc_len; /* Exact compressed SDGC byte size! */
        e->atom_id = aid; e->skel_hash = skel_h; e->abi_hash = slot_h;
    }

    vcs_ns_sort(out_ns);
    if (out_new_atoms) *out_new_atoms = new_cnt;
    return true;
}

static bool vcs_enforce_kan_pins(const vcs_ns_table_t *parent_ns, vcs_ns_table_t *next_ns) {
    for (uint32_t i = 0U; i < parent_ns->count; ++i) {
        const seed_vcs_ns_entry_t *pe = &parent_ns->entries[i];
        if (!pe->kan_pin) continue;
        int32_t ni = vcs_ns_find(next_ns, pe->name);
        if (ni < 0 || next_ns->entries[ni].abi_hash != pe->abi_hash) {
            printf("E0701 %s:0 Kan-Pin ABI violation | fix: keep pinned contract or unpin\n",
                   pe->name);
            return false;
        }
        next_ns->entries[ni].kan_pin = 1U;
    }
    return true;
}

static int vcs_cmd_init(const char *repo) {
    char p[512];
    vcs_join(p, sizeof(p), repo, "store/atoms"); vcs_mkdir_p(p);
    vcs_join(p, sizeof(p), repo, "store/ns"); vcs_mkdir_p(p);
    vcs_join(p, sizeof(p), repo, "store/ops"); vcs_mkdir_p(p);
    vcs_join(p, sizeof(p), repo, "store/tombstones"); vcs_mkdir_p(p);
    vcs_join(p, sizeof(p), repo, "store/manifest"); vcs_mkdir_p(p);
    vcs_join(p, sizeof(p), repo, "refs/changes"); vcs_mkdir_p(p);

    seed_hash128_t head_id;
    if (vcs_read_ref(repo, "HEAD", &head_id)) {
        char h16[17]; vcs_h128_hex16(head_id, h16);
        printf("INIT_EXISTS repo=%s head=%s\n", repo, h16);
        return 0;
    }
    seed_memset_s(&g_ns_out, 0U, sizeof(g_ns_out));
    seed_strcpy_s(g_ns_out.ns_name, sizeof(g_ns_out.ns_name), "main");
    seed_hash128_t nh = vcs_write_ns(repo, &g_ns_out);
    seed_vcs_op_t op;
    seed_memset_s(&op, 0U, sizeof(op));
    op.op_kind = SEED_VCS_OP_INIT; op.ns_hash = nh; op.receipt_mask = SEED_RCPT_CHECK;
    seed_strcpy_s(op.agent_id, sizeof(op.agent_id), "init");
    seed_strcpy_s(op.change_id, sizeof(op.change_id), "root");
    seed_strcpy_s(op.ns_name, sizeof(op.ns_name), "main");
    seed_hash128_t oid = vcs_write_op(repo, &op);
    if (!vcs_write_ref(repo, "HEAD", oid)) return 1;
    char h16[17]; vcs_h128_hex16(oid, h16);
    printf("INIT repo=%s head=%s\n", repo, h16);
    return 0;
}

static void vcs_resolve_parent(const char *repo, const char *base_ref, const char *change,
                               seed_hash128_t *out_parent, seed_vcs_op_t *out_par_op,
                               vcs_ns_table_t *out_par_ns) {
    out_parent->hi = 0U; out_parent->lo = 0U;
    seed_memset_s(out_par_op, 0U, sizeof(*out_par_op));
    seed_memset_s(out_par_ns, 0U, sizeof(*out_par_ns));
    if (base_ref) {
        (void)vcs_resolve_ref(repo, base_ref, out_parent);
    } else if (change) {
        char ch_rel[128];
        snprintf(ch_rel, sizeof(ch_rel), "changes/%s", change);
        if (!vcs_read_ref(repo, ch_rel, out_parent)) (void)vcs_read_ref(repo, "HEAD", out_parent);
    }
    if (!vcs_h128_is_zero(*out_parent) && vcs_load_op(repo, *out_parent, out_par_op)) {
        (void)vcs_load_ns(repo, out_par_op->ns_hash, out_par_ns);
    }
}

static int vcs_cmd_snap(const char *repo, const char *in_path, uint64_t argc, char **argv) {
    double t0 = vcs_now_ms();
    size_t n = vcs_read_file(in_path, (uint8_t *)g_vcs_src, sizeof(g_vcs_src));
    if (n == 0U) { printf("E0100 io:0 cannot read %s\n", in_path); return 1; }
    (void)seed_parse_source(&g_vcs_unit, g_vcs_src, n);
    (void)seed_air_check_and_erase(&g_vcs_unit);
    if (g_vcs_unit.diag_count > 0U) {
        seed_buf_t db; seed_buf_init(&db, g_vcs_diag, sizeof(g_vcs_diag));
        seed_diag_format_agent(&g_vcs_unit, &db); fputs(g_vcs_diag, stdout);
        return 2;
    }
    const char *agent = vcs_find_opt(argc, argv, "--agent"); if (!agent) agent = "human";
    const char *change = vcs_find_opt(argc, argv, "--change"); if (!change) change = "main";
    const char *base_ref = vcs_find_opt(argc, argv, "--base");
    const char *rcpt_s = vcs_find_opt(argc, argv, "--receipt");
    bool no_head = vcs_has_flag(argc, argv, "--no-head");

    seed_hash128_t parent_id; seed_vcs_op_t par_op;
    vcs_resolve_parent(repo, base_ref, change, &parent_id, &par_op, &g_ns_base);

    uint32_t new_atoms = 0U;
    if (!vcs_build_unit_ns(&g_vcs_unit, g_vcs_src, n, repo, true, &g_ns_out, &new_atoms, true)) {
        return 2;
    }
    if (!vcs_enforce_kan_pins(&g_ns_base, &g_ns_out)) return 2;

    uint32_t unchanged = 0U;
    for (uint32_t i = 0U; i < g_ns_out.count; ++i) {
        int32_t bi = vcs_ns_find(&g_ns_base, g_ns_out.entries[i].name);
        if (bi >= 0 && vcs_h128_eq(g_ns_base.entries[bi].atom_id, g_ns_out.entries[i].atom_id)) {
            unchanged++;
        }
    }
    seed_hash128_t nh = vcs_write_ns(repo, &g_ns_out);
    seed_vcs_op_t op; seed_memset_s(&op, 0U, sizeof(op));
    op.op_kind = SEED_VCS_OP_SNAP; op.parent0 = parent_id; op.ns_hash = nh;
    op.receipt_mask = vcs_parse_receipt(rcpt_s); op.seq = par_op.seq + 1U;
    seed_strcpy_s(op.agent_id, sizeof(op.agent_id), agent);
    seed_strcpy_s(op.change_id, sizeof(op.change_id), change);
    seed_strcpy_s(op.ns_name, sizeof(op.ns_name), g_ns_out.ns_name);
    seed_hash128_t oid = vcs_write_op(repo, &op);
    char ch_rel[128]; snprintf(ch_rel, sizeof(ch_rel), "changes/%s", change);
    (void)vcs_write_ref(repo, ch_rel, oid);
    if (!no_head) (void)vcs_write_ref(repo, "HEAD", oid);

    char o16[17], n16[17]; vcs_h128_hex16(oid, o16); vcs_h128_hex16(nh, n16);
    printf("SNAP op=%s ns=%s atoms=%u new=%u unchanged=%u agent=%s change=%s ms=%.2f\n",
           o16, n16, g_ns_out.count, new_atoms, unchanged, agent, change, vcs_now_ms() - t0);
    return 0;
}

/* Single-function incremental patch: agent writes ONLY the changed/new decls! */
static int vcs_cmd_put(const char *repo, const char *patch_path, uint64_t argc, char **argv) {
    double t0 = vcs_now_ms();
    size_t n = vcs_read_file(patch_path, (uint8_t *)g_vcs_src, sizeof(g_vcs_src));
    if (n == 0U) { printf("E0100 io:0 cannot read %s\n", patch_path); return 1; }
    (void)seed_parse_source(&g_vcs_unit, g_vcs_src, n);
    if (g_vcs_unit.diag_count > 0U) {
        seed_buf_t db; seed_buf_init(&db, g_vcs_diag, sizeof(g_vcs_diag));
        seed_diag_format_agent(&g_vcs_unit, &db); fputs(g_vcs_diag, stdout);
        return 2;
    }
    const char *agent = vcs_find_opt(argc, argv, "--agent"); if (!agent) agent = "agent";
    const char *change = vcs_find_opt(argc, argv, "--change"); if (!change) change = "patch";
    const char *base_ref = vcs_find_opt(argc, argv, "--base");
    const char *rcpt_s = vcs_find_opt(argc, argv, "--receipt");
    bool no_head = vcs_has_flag(argc, argv, "--no-head");

    seed_hash128_t parent_id; seed_vcs_op_t par_op;
    vcs_resolve_parent(repo, base_ref, change, &parent_id, &par_op, &g_ns_base);

    uint32_t new_atoms = 0U;
    if (!vcs_build_unit_ns(&g_vcs_unit, g_vcs_src, n, repo, true, &g_ns_a, &new_atoms, true)) {
        return 2;
    }
    /* Overlay patch entries onto parent Namespace */
    g_ns_out = g_ns_base;
    if (g_ns_out.ns_name[0] == '\0' && g_ns_a.ns_name[0] != '\0') {
        seed_strcpy_s(g_ns_out.ns_name, sizeof(g_ns_out.ns_name), g_ns_a.ns_name);
    }
    for (uint32_t i = 0U; i < g_ns_a.count; ++i) {
        int32_t idx = vcs_ns_find(&g_ns_out, g_ns_a.entries[i].name);
        if (idx >= 0) {
            uint8_t pin = g_ns_out.entries[idx].kan_pin;
            if (pin && g_ns_out.entries[idx].abi_hash != g_ns_a.entries[i].abi_hash) {
                printf("E0701 %s:0 Kan-Pin ABI violation | fix: keep pinned contract or unpin\n",
                       g_ns_a.entries[i].name);
                return 2;
            }
            g_ns_out.entries[idx] = g_ns_a.entries[i];
            g_ns_out.entries[idx].kan_pin = pin;
        } else if (g_ns_out.count < SEED_VCS_MAX_ENTRIES) {
            g_ns_out.entries[g_ns_out.count++] = g_ns_a.entries[i];
        }
    }
    vcs_ns_sort(&g_ns_out);

    /* Validate full combined Namespace reconstructed from binary SDGC! */
    size_t syn_len = 0U;
    if (!vcs_synthesize_ns_source(repo, &g_ns_out, g_vcs_syn, sizeof(g_vcs_syn), &syn_len)) {
        return 1;
    }
    (void)seed_parse_source(&g_vcs_unit, g_vcs_syn, syn_len);
    (void)seed_air_check_and_erase(&g_vcs_unit);
    if (g_vcs_unit.diag_count > 0U) {
        seed_buf_t db; seed_buf_init(&db, g_vcs_diag, sizeof(g_vcs_diag));
        seed_diag_format_agent(&g_vcs_unit, &db); fputs(g_vcs_diag, stdout);
        return 2;
    }
    /* Refresh magic_used from validated whole-unit check */
    for (uint32_t fi = 0U; fi < g_vcs_unit.fn_count; ++fi) {
        char fn[SEED_MAX_IDENT];
        seed_sym_read(&g_vcs_unit, g_vcs_unit.fns[fi].name_sym, fn, sizeof(fn));
        int32_t idx = vcs_ns_find(&g_ns_out, fn);
        if (idx >= 0) g_ns_out.entries[idx].magic_used = g_vcs_unit.fns[fi].magic_used;
    }

    seed_hash128_t nh = vcs_write_ns(repo, &g_ns_out);
    seed_vcs_op_t op; seed_memset_s(&op, 0U, sizeof(op));
    op.op_kind = SEED_VCS_OP_PUT; op.parent0 = parent_id; op.ns_hash = nh;
    op.receipt_mask = vcs_parse_receipt(rcpt_s); op.seq = par_op.seq + 1U;
    seed_strcpy_s(op.agent_id, sizeof(op.agent_id), agent);
    seed_strcpy_s(op.change_id, sizeof(op.change_id), change);
    seed_strcpy_s(op.ns_name, sizeof(op.ns_name), g_ns_out.ns_name);
    seed_hash128_t oid = vcs_write_op(repo, &op);
    char ch_rel[128]; snprintf(ch_rel, sizeof(ch_rel), "changes/%s", change);
    (void)vcs_write_ref(repo, ch_rel, oid);
    if (!no_head) (void)vcs_write_ref(repo, "HEAD", oid);

    char o16[17], n16[17]; vcs_h128_hex16(oid, o16); vcs_h128_hex16(nh, n16);
    printf("PUT op=%s ns=%s patched=%u total=%u new=%u agent=%s change=%s ms=%.2f\n",
           o16, n16, g_ns_a.count, g_ns_out.count, new_atoms, agent, change, vcs_now_ms() - t0);
    return 0;
}

static int vcs_cmd_rm(const char *repo, const char *sym, uint64_t argc, char **argv) {
    const char *agent = vcs_find_opt(argc, argv, "--agent"); if (!agent) agent = "human";
    const char *change = vcs_find_opt(argc, argv, "--change"); if (!change) change = "rm";
    const char *base_ref = vcs_find_opt(argc, argv, "--base");
    bool no_head = vcs_has_flag(argc, argv, "--no-head");
    seed_hash128_t parent_id; seed_vcs_op_t par_op;
    vcs_resolve_parent(repo, base_ref, change, &parent_id, &par_op, &g_ns_base);

    int32_t idx = vcs_ns_find(&g_ns_base, sym);
    if (idx < 0) { printf("E0100 vcs:0 symbol %s not found\n", sym); return 1; }
    if (g_ns_base.entries[idx].kan_pin) {
        printf("E0701 %s:0 Kan-Pin delete blocked | fix: unpin first\n", sym);
        return 2;
    }
    seed_memset_s(&g_ns_out, 0U, sizeof(g_ns_out));
    seed_strcpy_s(g_ns_out.ns_name, sizeof(g_ns_out.ns_name), g_ns_base.ns_name);
    for (uint32_t i = 0U; i < g_ns_base.count; ++i) {
        if ((int32_t)i == idx) continue;
        g_ns_out.entries[g_ns_out.count++] = g_ns_base.entries[i];
    }
    seed_hash128_t nh = vcs_write_ns(repo, &g_ns_out);
    seed_vcs_op_t op; seed_memset_s(&op, 0U, sizeof(op));
    op.op_kind = SEED_VCS_OP_RM; op.parent0 = parent_id; op.ns_hash = nh;
    op.receipt_mask = SEED_RCPT_CHECK; op.seq = par_op.seq + 1U;
    seed_strcpy_s(op.agent_id, sizeof(op.agent_id), agent);
    seed_strcpy_s(op.change_id, sizeof(op.change_id), change);
    seed_strcpy_s(op.ns_name, sizeof(op.ns_name), g_ns_out.ns_name);
    seed_hash128_t oid = vcs_write_op(repo, &op);
    if (!no_head) (void)vcs_write_ref(repo, "HEAD", oid);
    printf("RM %s remaining=%u\n", sym, g_ns_out.count);
    return 0;
}

static int vcs_cmd_diff(const char *repo, const char *ref_a, const char *ref_b, bool verbose) {
    seed_hash128_t id_a, id_b; seed_vcs_op_t op;
    if (!vcs_resolve_ref(repo, ref_a, &id_a) || !vcs_load_op(repo, id_a, &op) ||
        !vcs_load_ns(repo, op.ns_hash, &g_ns_a)) {
        printf("E0100 vcs:0 cannot resolve %s\n", ref_a); return 1;
    }
    if (!vcs_resolve_ref(repo, ref_b, &id_b) || !vcs_load_op(repo, id_b, &op) ||
        !vcs_load_ns(repo, op.ns_hash, &g_ns_b)) {
        printf("E0100 vcs:0 cannot resolve %s\n", ref_b); return 1;
    }
    uint32_t changes = 0U;
    for (uint32_t i = 0U; i < g_ns_a.count; ++i) {
        const seed_vcs_ns_entry_t *ea = &g_ns_a.entries[i];
        int32_t bi = vcs_ns_find(&g_ns_b, ea->name);
        if (bi < 0) {
            printf("DEL %s %s\n", ea->kind == SEED_VCS_KIND_FN ? "fn" : "type", ea->name);
            changes++;
        } else {
            const seed_vcs_ns_entry_t *eb = &g_ns_b.entries[bi];
            if (vcs_h128_eq(ea->atom_id, eb->atom_id)) {
                if (verbose) printf("L0 COSMETIC %s\n", ea->name);
            } else if (ea->abi_hash == eb->abi_hash) {
                printf("L1 IMPL %s dSDGC=%+lld dMagic=%+lld\n", ea->name,
                       (long long)((int64_t)eb->sdgc_bytes - (int64_t)ea->sdgc_bytes),
                       (long long)((int64_t)eb->magic_used - (int64_t)ea->magic_used));
                changes++;
            } else if (ea->kind == SEED_VCS_KIND_FN) {
                printf("L2 CONTRACT %s abi=0x%016llX->0x%016llX\n", ea->name,
                       (unsigned long long)ea->abi_hash, (unsigned long long)eb->abi_hash);
                changes++;
            } else {
                printf("L3 ABI_BREAK %s abi=0x%016llX->0x%016llX\n", ea->name,
                       (unsigned long long)ea->abi_hash, (unsigned long long)eb->abi_hash);
                changes++;
            }
        }
    }
    for (uint32_t j = 0U; j < g_ns_b.count; ++j) {
        if (vcs_ns_find(&g_ns_a, g_ns_b.entries[j].name) < 0) {
            printf("ADD %s %s\n", g_ns_b.entries[j].kind == SEED_VCS_KIND_FN ? "fn" : "type",
                   g_ns_b.entries[j].name);
            changes++;
        }
    }
    if (changes == 0U) puts("DIFF_CLEAN (0 semantic changes)");
    return 0;
}

static bool vcs_mdl_a_wins(const seed_vcs_ns_entry_t *a, const seed_vcs_ns_entry_t *b) {
    if (a->magic_used != b->magic_used) return a->magic_used < b->magic_used;
    if (a->sdgc_bytes != b->sdgc_bytes) return a->sdgc_bytes < b->sdgc_bytes;
    return vcs_h128_cmp(a->atom_id, b->atom_id) < 0;
}

static bool vcs_trial_check(const char *repo, const vcs_ns_table_t *ns, uint32_t *first_code) {
    size_t len = 0U;
    if (!vcs_synthesize_ns_source(repo, ns, g_vcs_syn, sizeof(g_vcs_syn), &len)) return false;
    (void)seed_parse_source(&g_vcs_unit, g_vcs_syn, len);
    (void)seed_air_check_and_erase(&g_vcs_unit);
    if (g_vcs_unit.diag_count > 0U) {
        if (first_code) *first_code = g_vcs_unit.diags[0].code;
        return false;
    }
    return true;
}

static int vcs_cmd_merge(const char *repo, const char *ref_a, const char *ref_b,
                         uint64_t argc, char **argv) {
    double t0 = vcs_now_ms();
    const char *base_ref = vcs_find_opt(argc, argv, "--base");
    const char *resolve_opt = vcs_find_opt(argc, argv, "--resolve");
    bool resolve_mdl = vcs_has_flag(argc, argv, "--resolve=mdl") ||
                       (resolve_opt && seed_streq(resolve_opt, "mdl"));
    bool strict = vcs_has_flag(argc, argv, "--strict");
    const char *agent = vcs_find_opt(argc, argv, "--agent"); if (!agent) agent = "merge";

    seed_hash128_t id_a, id_b, id_base = {0U, 0U};
    seed_vcs_op_t op_a, op_b, op_base; seed_memset_s(&op_base, 0U, sizeof(op_base));
    if (!vcs_resolve_ref(repo, ref_a, &id_a) || !vcs_load_op(repo, id_a, &op_a) ||
        !vcs_load_ns(repo, op_a.ns_hash, &g_ns_a)) {
        printf("E0100 vcs:0 cannot resolve %s\n", ref_a); return 1;
    }
    if (!vcs_resolve_ref(repo, ref_b, &id_b) || !vcs_load_op(repo, id_b, &op_b) ||
        !vcs_load_ns(repo, op_b.ns_hash, &g_ns_b)) {
        printf("E0100 vcs:0 cannot resolve %s\n", ref_b); return 1;
    }
    seed_memset_s(&g_ns_base, 0U, sizeof(g_ns_base));
    if (base_ref) (void)vcs_resolve_ref(repo, base_ref, &id_base);
    else (void)vcs_find_lca(repo, id_a, id_b, &id_base);
    if (!vcs_h128_is_zero(id_base) && vcs_load_op(repo, id_base, &op_base)) {
        (void)vcs_load_ns(repo, op_base.ns_hash, &g_ns_base);
    }

    seed_memset_s(&g_ns_out, 0U, sizeof(g_ns_out));
    seed_strcpy_s(g_ns_out.ns_name, sizeof(g_ns_out.ns_name),
                  g_ns_a.ns_name[0] ? g_ns_a.ns_name : g_ns_b.ns_name);
    uint32_t conflicts = 0U;
    uint32_t seq_next = (op_a.seq > op_b.seq ? op_a.seq : op_b.seq) + 1U;

    for (uint32_t i = 0U; i < g_ns_a.count && g_ns_out.count < SEED_VCS_MAX_ENTRIES; ++i) {
        const seed_vcs_ns_entry_t *ea = &g_ns_a.entries[i];
        int32_t bi = vcs_ns_find(&g_ns_b, ea->name);
        int32_t oi = vcs_ns_find(&g_ns_base, ea->name);
        if (bi < 0) {
            if (oi >= 0 && vcs_h128_eq(ea->atom_id, g_ns_base.entries[oi].atom_id)) {
                if (g_ns_base.entries[oi].kan_pin) {
                    printf("E0701 %s:0 Kan-Pin delete blocked | fix: unpin first\n", ea->name);
                    return 2;
                }
                continue;
            }
            g_ns_out.entries[g_ns_out.count++] = *ea;
            continue;
        }
        const seed_vcs_ns_entry_t *eb = &g_ns_b.entries[bi];
        uint8_t pinned = (ea->kan_pin || eb->kan_pin || (oi >= 0 && g_ns_base.entries[oi].kan_pin)) ? 1U : 0U;
        if (vcs_h128_eq(ea->atom_id, eb->atom_id)) {
            seed_vcs_ns_entry_t m = *ea; m.kan_pin = pinned; g_ns_out.entries[g_ns_out.count++] = m;
            continue;
        }
        if (oi >= 0) {
            seed_hash128_t oid = g_ns_base.entries[oi].atom_id;
            if (vcs_h128_eq(ea->atom_id, oid)) {
                seed_vcs_ns_entry_t m = *eb; m.kan_pin = pinned; g_ns_out.entries[g_ns_out.count++] = m;
                continue;
            }
            if (vcs_h128_eq(eb->atom_id, oid)) {
                seed_vcs_ns_entry_t m = *ea; m.kan_pin = pinned; g_ns_out.entries[g_ns_out.count++] = m;
                continue;
            }
        }
        bool same_contract = (ea->abi_hash == eb->abi_hash);
        if (pinned && !same_contract) {
            printf("E0701 %s:0 Kan-Pin contract conflict | fix: preserve pinned ABI\n", ea->name);
            return 2;
        }
        if (same_contract && resolve_mdl) {
            seed_vcs_ns_entry_t w = vcs_mdl_a_wins(ea, eb) ? *ea : *eb;
            w.kan_pin = pinned; w.conflict_cnt = 0U;
            char wh[17]; vcs_h128_hex16(w.atom_id, wh);
            printf("MDL_PICK %s winner=%s magic=%u sdgc=%u\n", w.name, wh,
                   (unsigned)w.magic_used, (unsigned)w.sdgc_bytes);
            g_ns_out.entries[g_ns_out.count++] = w;
        } else {
            seed_vcs_ns_entry_t sup = *ea;
            sup.kan_pin = pinned; sup.conflict_cnt = 2U; sup.alt_atom_id = eb->atom_id;
            g_ns_out.entries[g_ns_out.count++] = sup;
            conflicts++;
        }
    }
    for (uint32_t j = 0U; j < g_ns_b.count && g_ns_out.count < SEED_VCS_MAX_ENTRIES; ++j) {
        const seed_vcs_ns_entry_t *eb = &g_ns_b.entries[j];
        if (vcs_ns_find(&g_ns_a, eb->name) >= 0) continue;
        int32_t oi = vcs_ns_find(&g_ns_base, eb->name);
        if (oi >= 0 && vcs_h128_eq(eb->atom_id, g_ns_base.entries[oi].atom_id)) {
            if (g_ns_base.entries[oi].kan_pin) {
                printf("E0701 %s:0 Kan-Pin delete blocked | fix: unpin first\n", eb->name);
                return 2;
            }
            continue;
        }
        g_ns_out.entries[g_ns_out.count++] = *eb;
    }
    vcs_ns_sort(&g_ns_out);

    /* Wavefunction Auto-Collapse: test BOTH A & B on every SUPERPOS conflict! */
    if (conflicts > 0U) {
        for (uint32_t i = 0U; i < g_ns_out.count; ++i) {
            seed_vcs_ns_entry_t *e = &g_ns_out.entries[i];
            if (e->conflict_cnt < 2U) continue;
            uint32_t code_a = 0U, code_b = 0U;
            g_ns_tmp = g_ns_out;
            bool ok_a = vcs_trial_check(repo, &g_ns_tmp, &code_a);
            g_ns_tmp = g_ns_out;
            int32_t bi = vcs_ns_find(&g_ns_b, e->name);
            seed_hash128_t id_cand_a = e->atom_id;
            seed_hash128_t id_cand_b = e->alt_atom_id;
            uint64_t skel_a = e->skel_hash;
            uint64_t skel_b = (bi >= 0) ? g_ns_b.entries[bi].skel_hash : 0U;
            g_ns_tmp.entries[i].atom_id = id_cand_b;
            bool ok_b = vcs_trial_check(repo, &g_ns_tmp, &code_b);

            if (ok_a && !ok_b) {
                e->conflict_cnt = 0U; e->alt_atom_id.hi = 0U; e->alt_atom_id.lo = 0U;
                conflicts--;
                if (skel_b != 0U) (void)vcs_write_tombstone(repo, e->name, skel_b, code_b, seq_next);
                char ah[17], bh[17]; vcs_h128_hex16(id_cand_a, ah); vcs_h128_hex16(id_cand_b, bh);
                printf("COLLAPSE %s winner=%s eliminated=%s reason=E0%u\n", e->name, ah, bh, code_b);
            } else if (!ok_a && ok_b) {
                e->atom_id = id_cand_b;
                if (bi >= 0) {
                    e->skel_hash = g_ns_b.entries[bi].skel_hash;
                    e->abi_hash = g_ns_b.entries[bi].abi_hash;
                    e->magic_used = g_ns_b.entries[bi].magic_used;
                    e->sdgc_bytes = g_ns_b.entries[bi].sdgc_bytes;
                }
                e->conflict_cnt = 0U; e->alt_atom_id.hi = 0U; e->alt_atom_id.lo = 0U;
                conflicts--;
                (void)vcs_write_tombstone(repo, e->name, skel_a, code_a, seq_next);
                char ah[17], bh[17]; vcs_h128_hex16(id_cand_a, ah); vcs_h128_hex16(id_cand_b, bh);
                printf("COLLAPSE %s winner=%s eliminated=%s reason=E0%u\n", e->name, bh, ah, code_a);
            } else {
                int32_t ai = vcs_ns_find(&g_ns_a, e->name);
                bool same_c = (ai >= 0 && bi >= 0 && g_ns_a.entries[ai].abi_hash == g_ns_b.entries[bi].abi_hash);
                char ah[17], bh[17]; vcs_h128_hex16(id_cand_a, ah); vcs_h128_hex16(id_cand_b, bh);
                printf("SUPERPOS %s {%s, %s} %s\n", e->name, ah, bh,
                       same_c ? "L1_IMPL" : "L2_CONTRACT");
            }
        }
    }

    /* Final <5ms Local Semantic Merge Gate */
    uint32_t final_code = 0U;
    if (!vcs_trial_check(repo, &g_ns_out, &final_code)) {
        seed_buf_t db; seed_buf_init(&db, g_vcs_diag, sizeof(g_vcs_diag));
        seed_diag_format_agent(&g_vcs_unit, &db); fputs(g_vcs_diag, stdout);
        printf("MERGE_ABORTED semantic_errors=%u (HEAD untouched)\n", g_vcs_unit.diag_count);
        return 2;
    }

    seed_hash128_t nh = vcs_write_ns(repo, &g_ns_out);
    seed_vcs_op_t op; seed_memset_s(&op, 0U, sizeof(op));
    op.op_kind = SEED_VCS_OP_MERGE; op.parent0 = id_a; op.parent1 = id_b; op.ns_hash = nh;
    op.receipt_mask = (op_a.receipt_mask & op_b.receipt_mask) | SEED_RCPT_CHECK;
    op.seq = seq_next; op.conflict_cnt = conflicts;
    seed_strcpy_s(op.agent_id, sizeof(op.agent_id), agent);
    seed_strcpy_s(op.change_id, sizeof(op.change_id), resolve_mdl ? "merge-mdl" : "merge");
    seed_strcpy_s(op.ns_name, sizeof(op.ns_name), g_ns_out.ns_name);
    seed_hash128_t oid = vcs_write_op(repo, &op);
    (void)vcs_write_ref(repo, "HEAD", oid);

    char o16[17], n16[17]; vcs_h128_hex16(oid, o16); vcs_h128_hex16(nh, n16);
    printf("MERGE op=%s ns=%s atoms=%u conflicts=%u ms=%.2f\n",
           o16, n16, g_ns_out.count, conflicts, vcs_now_ms() - t0);
    return (strict && conflicts > 0U) ? 3 : 0;
}

static int vcs_cmd_pin(const char *repo, const char *sym, bool unpin) {
    seed_hash128_t head_id; seed_vcs_op_t par_op;
    if (!vcs_read_ref(repo, "HEAD", &head_id) || !vcs_load_op(repo, head_id, &par_op) ||
        !vcs_load_ns(repo, par_op.ns_hash, &g_ns_out)) {
        printf("E0100 vcs:0 cannot load HEAD\n"); return 1;
    }
    int32_t idx = vcs_ns_find(&g_ns_out, sym);
    if (idx < 0) { printf("E0100 vcs:0 symbol %s not found\n", sym); return 1; }
    g_ns_out.entries[idx].kan_pin = unpin ? 0U : 1U;
    seed_hash128_t nh = vcs_write_ns(repo, &g_ns_out);
    seed_vcs_op_t op; seed_memset_s(&op, 0U, sizeof(op));
    op.op_kind = SEED_VCS_OP_PIN; op.parent0 = head_id; op.ns_hash = nh;
    op.receipt_mask = par_op.receipt_mask; op.seq = par_op.seq + 1U;
    seed_strcpy_s(op.agent_id, sizeof(op.agent_id), "human");
    seed_strcpy_s(op.change_id, sizeof(op.change_id), unpin ? "unpin" : "pin");
    seed_strcpy_s(op.ns_name, sizeof(op.ns_name), g_ns_out.ns_name);
    seed_hash128_t oid = vcs_write_op(repo, &op);
    (void)vcs_write_ref(repo, "HEAD", oid);
    printf("%s %s abi=0x%016llX\n", unpin ? "UNPIN" : "PIN", sym,
           (unsigned long long)g_ns_out.entries[idx].abi_hash);
    return 0;
}

static int vcs_cmd_refute(const char *repo, const char *in_path, const char *fn_name,
                          const char *code_s) {
    size_t n = vcs_read_file(in_path, (uint8_t *)g_vcs_src, sizeof(g_vcs_src));
    if (n == 0U || !fn_name) return 1;
    (void)seed_parse_source(&g_vcs_unit, g_vcs_src, n);
    vcs_compute_all_abis(&g_vcs_unit);
    int32_t fi = -1;
    for (uint32_t i = 0U; i < g_vcs_unit.fn_count; ++i) {
        char fn[SEED_MAX_IDENT];
        seed_sym_read(&g_vcs_unit, g_vcs_unit.fns[i].name_sym, fn, sizeof(fn));
        if (seed_streq(fn, fn_name)) { fi = (int32_t)i; break; }
    }
    if (fi < 0) { printf("E0100 vcs:0 function %s not found\n", fn_name); return 1; }
    vcs_sha256_t sh; vcs_sha256_init(&sh);
    vcs_hash_subgraph(&g_vcs_unit, g_vcs_unit.fns[fi].body_root, &sh, 0U);
    uint64_t skel_h = vcs_sha256_final128(&sh).hi;
    uint32_t fail_code = 205U;
    if (code_s) fail_code = (uint32_t)strtoul((code_s[0] == 'E' || code_s[0] == 'e') ? code_s + 1 : code_s, NULL, 10);
    seed_hash128_t head_id = {0U, 0U}; seed_vcs_op_t par_op; seed_memset_s(&par_op, 0U, sizeof(par_op));
    if (vcs_read_ref(repo, "HEAD", &head_id)) (void)vcs_load_op(repo, head_id, &par_op);
    if (!vcs_write_tombstone(repo, fn_name, skel_h, fail_code, par_op.seq)) return 1;
    printf("REFUTE %s skel=0x%016llX code=E0%u\n", fn_name, (unsigned long long)skel_h, fail_code);
    return 0;
}

static int vcs_cmd_log(const char *repo, uint32_t limit) {
    seed_hash128_t cur;
    if (!vcs_read_ref(repo, "HEAD", &cur)) { printf("E0100 vcs:0 empty repo\n"); return 1; }
    static const char *kOpNames[9] = {"?", "INIT", "SNAP", "MERGE", "PIN", "UNDO", "REFUTE", "PUT", "RM"};
    uint32_t n = 0U; seed_vcs_op_t op;
    while (!vcs_h128_is_zero(cur) && n < limit) {
        if (!vcs_load_op(repo, cur, &op)) break;
        char o16[17]; vcs_h128_hex16(op.op_id, o16);
        printf("#%u %s %s agent=%s change=%s rcpt=0x%X conflicts=%u\n",
               op.seq, (op.op_kind <= 8U) ? kOpNames[op.op_kind] : "?", o16,
               op.agent_id, op.change_id, op.receipt_mask, op.conflict_cnt);
        cur = op.parent0; n++;
    }
    return 0;
}

static int vcs_cmd_undo(const char *repo, const char *target_ref) {
    seed_hash128_t head_id, tgt_id; seed_vcs_op_t head_op, tgt_op;
    if (!vcs_read_ref(repo, "HEAD", &head_id) || !vcs_load_op(repo, head_id, &head_op)) return 1;
    if (target_ref) { if (!vcs_resolve_ref(repo, target_ref, &tgt_id)) return 1; }
    else tgt_id = head_op.parent0;
    if (vcs_h128_is_zero(tgt_id) || !vcs_load_op(repo, tgt_id, &tgt_op)) {
        printf("E0100 vcs:0 nothing to undo\n"); return 1;
    }
    seed_vcs_op_t op; seed_memset_s(&op, 0U, sizeof(op));
    op.op_kind = SEED_VCS_OP_UNDO; op.parent0 = head_id; op.parent1 = tgt_id;
    op.ns_hash = tgt_op.ns_hash; op.receipt_mask = tgt_op.receipt_mask; op.seq = head_op.seq + 1U;
    seed_strcpy_s(op.agent_id, sizeof(op.agent_id), "human");
    seed_strcpy_s(op.change_id, sizeof(op.change_id), "undo");
    seed_strcpy_s(op.ns_name, sizeof(op.ns_name), tgt_op.ns_name);
    seed_hash128_t oid = vcs_write_op(repo, &op);
    (void)vcs_write_ref(repo, "HEAD", oid);
    char o16[17], t16[17]; vcs_h128_hex16(oid, o16); vcs_h128_hex16(tgt_id, t16);
    printf("UNDO op=%s restored=%s\n", o16, t16);
    return 0;
}

static int vcs_cmd_export_git(const char *repo, const char *out_path, const char *ref) {
    seed_hash128_t id; seed_vcs_op_t op;
    if (!vcs_resolve_ref(repo, ref ? ref : "HEAD", &id) || !vcs_load_op(repo, id, &op) ||
        !vcs_load_ns(repo, op.ns_hash, &g_ns_out)) return 1;
    for (uint32_t i = 0U; i < g_ns_out.count; ++i) {
        if (g_ns_out.entries[i].conflict_cnt > 0U) {
            printf("E0703 %s:0 unresolved SUPERPOS conflict | fix: run merge --resolve=mdl\n",
                   g_ns_out.entries[i].name);
            return 3;
        }
    }
    size_t slen = 0U;
    if (!vcs_synthesize_ns_source(repo, &g_ns_out, g_vcs_syn, sizeof(g_vcs_syn), &slen)) return 1;
    if (!vcs_write_atomic(out_path, g_vcs_syn, slen)) return 1;
    printf("EXPORT %s atoms=%u bytes=%zu\n", out_path, g_ns_out.count, slen);
    return 0;
}

/* --- Multi-Namespace Root Manifest (`SDMF`) --- */
static bool vcs_load_manifest(const char *repo, vcs_manifest_t *mf) {
    seed_memset_s(mf, 0U, sizeof(*mf));
    seed_hash128_t mid;
    if (!vcs_read_ref(repo, "MANIFEST", &mid)) return true;
    char hex[33], path[600]; vcs_h128_hex32(mid, hex);
    snprintf(path, sizeof(path), "%s/store/manifest/%s.sdmf", repo, hex);
    FILE *fp = fopen(path, "rb");
    if (!fp) return true;
    size_t n = fread(g_vcs_bin, 1U, sizeof(g_vcs_bin), fp);
    fclose(fp);
    if (n < 16U || seed_get_u32_le(g_vcs_bin) != SEED_SDMF_MAGIC) return false;
    uint32_t nsc = seed_get_u32_le(g_vcs_bin + 8U);
    uint32_t lkc = seed_get_u32_le(g_vcs_bin + 12U);
    size_t need = 16U + (size_t)nsc * sizeof(seed_vcs_mf_ns_t) + (size_t)lkc * sizeof(seed_vcs_mf_link_t);
    if (nsc > SEED_VCS_MAX_NS || lkc > SEED_VCS_MAX_LINKS || need > n) return false;
    mf->ns_count = nsc; mf->link_count = lkc;
    seed_memcpy_s(mf->nss, g_vcs_bin + 16U, (size_t)nsc * sizeof(seed_vcs_mf_ns_t));
    seed_memcpy_s(mf->links, g_vcs_bin + 16U + (size_t)nsc * sizeof(seed_vcs_mf_ns_t),
                  (size_t)lkc * sizeof(seed_vcs_mf_link_t));
    return true;
}

static bool vcs_save_manifest(const char *repo, const vcs_manifest_t *mf) {
    size_t nsb = (size_t)mf->ns_count * sizeof(seed_vcs_mf_ns_t);
    size_t lkb = (size_t)mf->link_count * sizeof(seed_vcs_mf_link_t);
    size_t total = 16U + nsb + lkb;
    if (total > sizeof(g_vcs_bin)) return false;
    seed_put_u32_le(g_vcs_bin + 0U, SEED_SDMF_MAGIC);
    seed_put_u32_le(g_vcs_bin + 4U, 1U);
    seed_put_u32_le(g_vcs_bin + 8U, mf->ns_count);
    seed_put_u32_le(g_vcs_bin + 12U, mf->link_count);
    if (nsb > 0U) seed_memcpy_s(g_vcs_bin + 16U, mf->nss, nsb);
    if (lkb > 0U) seed_memcpy_s(g_vcs_bin + 16U + nsb, mf->links, lkb);
    vcs_sha256_t h; vcs_sha256_init(&h); vcs_sha256_update(&h, g_vcs_bin, total);
    seed_hash128_t mid = vcs_sha256_final128(&h);
    char hex[33], path[600]; vcs_h128_hex32(mid, hex);
    snprintf(path, sizeof(path), "%s/store/manifest/%s.sdmf", repo, hex);
    if (!vcs_write_atomic(path, g_vcs_bin, total)) return false;
    return vcs_write_ref(repo, "MANIFEST", mid);
}

static int32_t vcs_mf_find_ns(const vcs_manifest_t *mf, const char *name) {
    for (uint32_t i = 0U; i < mf->ns_count; ++i) {
        if (seed_streq(mf->nss[i].ns_name, name)) return (int32_t)i;
    }
    return -1;
}

static int vcs_cmd_manifest(const char *repo, uint64_t argc, char **argv) {
    if (argc < UINT64_C(1)) {
        puts("Usage: seed vcs manifest <sync|link|check|status> [--repo <dir>]");
        return 1;
    }
    const char *action = argv[0];
    if (!vcs_load_manifest(repo, &g_mf)) return 1;

    if (seed_streq(action, "sync")) {
        const char *ref = vcs_find_opt(argc, argv, "--ref"); if (!ref) ref = "HEAD";
        seed_hash128_t oid; seed_vcs_op_t op;
        if (!vcs_resolve_ref(repo, ref, &oid) || !vcs_load_op(repo, oid, &op) ||
            !vcs_load_ns(repo, op.ns_hash, &g_ns_a)) {
            printf("E0100 manifest:0 cannot resolve %s\n", ref); return 1;
        }
        uint64_t cabi = vcs_ns_contract_abi(&g_ns_a);
        int32_t idx = vcs_mf_find_ns(&g_mf, g_ns_a.ns_name);
        if (idx < 0) {
            if (g_mf.ns_count >= SEED_VCS_MAX_NS) return 1;
            idx = (int32_t)g_mf.ns_count++;
            seed_memset_s(&g_mf.nss[idx], 0U, sizeof(seed_vcs_mf_ns_t));
            seed_strcpy_s(g_mf.nss[idx].ns_name, 24U, g_ns_a.ns_name);
        }
        g_mf.nss[idx].ns_hash = op.ns_hash;
        g_mf.nss[idx].op_id = oid;
        g_mf.nss[idx].abi_hash = cabi;
        if (!vcs_save_manifest(repo, &g_mf)) return 1;
        printf("MANIFEST_SYNC ns=%s abi=0x%016llX\n", g_ns_a.ns_name, (unsigned long long)cabi);
        return 0;
    }
    if (seed_streq(action, "link") && argc >= UINT64_C(3)) {
        const char *caller = argv[1], *callee = argv[2];
        int32_t bi = vcs_mf_find_ns(&g_mf, callee);
        if (bi < 0) { printf("E0100 manifest:0 callee %s not registered\n", callee); return 1; }
        int32_t li = -1;
        for (uint32_t i = 0U; i < g_mf.link_count; ++i) {
            if (seed_streq(g_mf.links[i].caller_ns, caller) &&
                seed_streq(g_mf.links[i].callee_ns, callee)) { li = (int32_t)i; break; }
        }
        if (li < 0) {
            if (g_mf.link_count >= SEED_VCS_MAX_LINKS) return 1;
            li = (int32_t)g_mf.link_count++;
            seed_memset_s(&g_mf.links[li], 0U, sizeof(seed_vcs_mf_link_t));
            seed_strcpy_s(g_mf.links[li].caller_ns, 24U, caller);
            seed_strcpy_s(g_mf.links[li].callee_ns, 24U, callee);
        }
        g_mf.links[li].pinned_abi = g_mf.nss[bi].abi_hash;
        if (!vcs_save_manifest(repo, &g_mf)) return 1;
        printf("MANIFEST_LINK %s->%s pinned_abi=0x%016llX\n", caller, callee,
               (unsigned long long)g_mf.links[li].pinned_abi);
        return 0;
    }
    if (seed_streq(action, "check")) {
        /* E0501: Detect cross-namespace dependency cycles (H^1 obstruction) */
        for (uint32_t s = 0U; s < g_mf.ns_count; ++s) {
            uint8_t vis[SEED_VCS_MAX_NS];
            uint32_t stack[SEED_VCS_MAX_NS];
            uint32_t sp = 0U;
            seed_memset_s(vis, 0U, sizeof(vis));
            stack[sp++] = s;
            while (sp > 0U) {
                uint32_t cur = stack[--sp];
                for (uint32_t li = 0U; li < g_mf.link_count; ++li) {
                    int32_t ci = vcs_mf_find_ns(&g_mf, g_mf.links[li].caller_ns);
                    int32_t di = vcs_mf_find_ns(&g_mf, g_mf.links[li].callee_ns);
                    if (ci == (int32_t)cur && di >= 0) {
                        if ((uint32_t)di == s) {
                            puts("E0501 manifest:0 cyclic namespace manifest dependency | fix: break cycle");
                            return 2;
                        }
                        if (!vis[di] && sp < SEED_VCS_MAX_NS) {
                            vis[di] = 1U;
                            stack[sp++] = (uint32_t)di;
                        }
                    }
                }
            }
        }
        bool dirty = false;
        for (uint32_t i = 0U; i < g_mf.link_count; ++i) {
            seed_vcs_mf_link_t *lk = &g_mf.links[i];
            int32_t ai = vcs_mf_find_ns(&g_mf, lk->caller_ns);
            int32_t bi = vcs_mf_find_ns(&g_mf, lk->callee_ns);
            if (ai < 0 || bi < 0) { printf("MANIFEST_FAIL missing ns %s->%s\n", lk->caller_ns, lk->callee_ns); return 2; }
            if (g_mf.nss[bi].abi_hash == lk->pinned_abi) {
                printf("MANIFEST_SKIP %s->%s (L0/L1 contract unchanged)\n", lk->caller_ns, lk->callee_ns);
                continue;
            }
            if (!vcs_load_ns(repo, g_mf.nss[bi].ns_hash, &g_ns_b) ||
                !vcs_load_ns(repo, g_mf.nss[ai].ns_hash, &g_ns_a)) return 1;
            /* Combine callee + caller atoms into one verification unit */
            seed_buf_t sb; seed_buf_init(&sb, g_vcs_syn, sizeof(g_vcs_syn));
            seed_buf_puts(&sb, "namespace manifest_check\n\n");
            for (uint32_t k = 0U; k < g_ns_b.count; ++k) {
                if (!vcs_emit_atom_seed(repo, g_ns_b.entries[k].atom_id, &sb)) return 1;
                seed_buf_putc(&sb, '\n');
            }
            for (uint32_t k = 0U; k < g_ns_a.count; ++k) {
                if (vcs_ns_find(&g_ns_b, g_ns_a.entries[k].name) >= 0) continue;
                if (!vcs_emit_atom_seed(repo, g_ns_a.entries[k].atom_id, &sb)) return 1;
                seed_buf_putc(&sb, '\n');
            }
            (void)seed_parse_source(&g_vcs_unit, g_vcs_syn, sb.len);
            (void)seed_air_check_and_erase(&g_vcs_unit);
            if (g_vcs_unit.diag_count > 0U) {
                seed_buf_t db; seed_buf_init(&db, g_vcs_diag, sizeof(g_vcs_diag));
                seed_diag_format_agent(&g_vcs_unit, &db); fputs(g_vcs_diag, stdout);
                printf("MANIFEST_FAIL %s->%s\n", lk->caller_ns, lk->callee_ns);
                return 2;
            }
            lk->pinned_abi = g_mf.nss[bi].abi_hash;
            dirty = true;
            printf("MANIFEST_REVERIFY_OK %s->%s\n", lk->caller_ns, lk->callee_ns);
        }
        if (dirty) (void)vcs_save_manifest(repo, &g_mf);
        puts("MANIFEST_OK");
        return 0;
    }
    if (seed_streq(action, "status")) {
        for (uint32_t i = 0U; i < g_mf.ns_count; ++i) {
            char h16[17]; vcs_h128_hex16(g_mf.nss[i].ns_hash, h16);
            printf("NS %s ns=%s abi=0x%016llX\n", g_mf.nss[i].ns_name, h16,
                   (unsigned long long)g_mf.nss[i].abi_hash);
        }
        for (uint32_t i = 0U; i < g_mf.link_count; ++i) {
            printf("LINK %s->%s pinned=0x%016llX\n", g_mf.links[i].caller_ns,
                   g_mf.links[i].callee_ns, (unsigned long long)g_mf.links[i].pinned_abi);
        }
        return 0;
    }
    return 1;
}

int seed_vcs_cli_main(uint32_t argc, char **argv) {
    uint64_t uargc = (uint64_t)argc;
    if (uargc < UINT64_C(2) || uargc > UINT64_C(1024)) {
        puts("Usage: seed vcs <init|snap|put|rm|diff|merge|pin|refute|log|undo|export-git|manifest> [--repo <dir>]");
        return 1;
    }
    const char *sub = argv[1];
    const char *repo = vcs_find_opt(uargc, argv, "--repo");
    if (!repo) repo = ".seed";

    if (seed_streq(sub, "init")) return vcs_cmd_init(repo);
    if (seed_streq(sub, "snap") && uargc >= UINT64_C(3)) return vcs_cmd_snap(repo, argv[2], uargc - UINT64_C(3), argv + 3);
    if (seed_streq(sub, "put") && uargc >= UINT64_C(3)) return vcs_cmd_put(repo, argv[2], uargc - UINT64_C(3), argv + 3);
    if (seed_streq(sub, "rm") && uargc >= UINT64_C(3)) return vcs_cmd_rm(repo, argv[2], uargc - UINT64_C(3), argv + 3);
    if (seed_streq(sub, "diff") && uargc >= UINT64_C(4)) return vcs_cmd_diff(repo, argv[2], argv[3], vcs_has_flag(uargc, argv, "--verbose"));
    if (seed_streq(sub, "merge") && uargc >= UINT64_C(4)) return vcs_cmd_merge(repo, argv[2], argv[3], uargc - UINT64_C(4), argv + 4);
    if (seed_streq(sub, "pin") && uargc >= UINT64_C(3)) return vcs_cmd_pin(repo, argv[2], vcs_has_flag(uargc, argv, "--unpin"));
    if (seed_streq(sub, "refute") && uargc >= UINT64_C(3)) return vcs_cmd_refute(repo, argv[2], vcs_find_opt(uargc, argv, "--fn"), vcs_find_opt(uargc, argv, "--code"));
    if (seed_streq(sub, "log")) {
        const char *ls = vcs_find_opt(uargc, argv, "--limit");
        uint32_t lim = ls ? (uint32_t)strtoul(ls, NULL, 10) : 20U;
        return vcs_cmd_log(repo, lim > 0U ? lim : 20U);
    }
    if (seed_streq(sub, "undo")) return vcs_cmd_undo(repo, (uargc >= UINT64_C(3) && argv[2][0] != '-') ? argv[2] : NULL);
    if (seed_streq(sub, "export-git") && uargc >= UINT64_C(3)) return vcs_cmd_export_git(repo, argv[2], vcs_find_opt(uargc, argv, "--ref"));
    if (seed_streq(sub, "manifest") && uargc >= UINT64_C(3)) return vcs_cmd_manifest(repo, uargc - UINT64_C(2), argv + 2);
    puts("Usage: seed vcs <init|snap|put|rm|diff|merge|pin|refute|log|undo|export-git|manifest> [--repo <dir>]");
    return 1;
}
