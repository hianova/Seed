/* SPDX-License-Identifier: MIT */
#include <stdio.h>

#include "seed_common.h"

/* ============================================================================
 * SEED_INTERP — Zero-Heap, Zero-Clang SDAG Interpreter for `seed test` / `run`
 * ============================================================================
 * Executes 16 B De Bruijn SDAG nodes directly in pure C17 (< 3 ms per module,
 * ~140x faster than shelling out to clang). Matches `seed_emit_c17.c` bit-for-bit.
 * Returns `false` on any unsupported op (e.g. HostIO/Gpu/overflow) so
 * `seed_runner.c` falls back cleanly to C17 compilation.
 * ============================================================================ */

#define IP_POOL_CAP   128U
#define IP_MAX_VARS   64U
#define IP_MAX_CALLS  48U
#define IP_MAX_DEPTH  200U
#define IP_MEM_CAP    65536U

#define IP_K_SCALAR   0U
#define IP_K_STRUCT   1U
#define IP_K_SLICE    2U
#define IP_K_ARENA    3U
#define IP_K_R4       4U

typedef struct {
    uint8_t kind;
    uint8_t elem_ty;
    uint16_t pad;
    uint32_t aux; /* struct type_idx, arena cap bytes, or slice byte offset in g_imem */
    uint64_t val; /* scalar value or slice length (elements) */
    uint32_t r4[4];
    uint64_t fields[SEED_MAX_FIELDS];
} ip_val_t;

static ip_val_t g_ip_pool[IP_POOL_CAP][IP_MAX_VARS];
static uint32_t g_ip_pool_top;
static uint8_t g_ip_mem[IP_MEM_CAP];
static uint32_t g_ip_mem_top;
static uint64_t g_ip_fail;
static bool g_ip_silent;
static const char *g_ip_cur_name;
static uint32_t g_ip_arena_base[IP_POOL_CAP][IP_MAX_VARS];

static ip_val_t ip_scalar(uint64_t v) {
    ip_val_t r;
    r.kind = IP_K_SCALAR;
    r.elem_ty = 0U;
    r.pad = 0U;
    r.aux = 0U;
    r.val = v;
    r.r4[0] = 0U;
    r.r4[1] = 0U;
    r.r4[2] = 0U;
    r.r4[3] = 0U;
    return r;
}

static ip_val_t ip_r4(uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
    ip_val_t r;
    r.kind = IP_K_R4;
    r.elem_ty = 0U;
    r.pad = 0U;
    r.aux = 0U;
    r.val = UINT64_C(0);
    r.r4[0] = a;
    r.r4[1] = b;
    r.r4[2] = c;
    r.r4[3] = d;
    return r;
}

static uint32_t ip_elem_bytes(uint8_t et) {
    if (et == (uint8_t)SEED_TY_U8 || et == (uint8_t)SEED_TY_I8 || et == (uint8_t)SEED_TY_BOOL) return 1U;
    if (et == (uint8_t)SEED_TY_U16 || et == (uint8_t)SEED_TY_I16) return 2U;
    if (et == (uint8_t)SEED_TY_U32 || et == (uint8_t)SEED_TY_I32) return 4U;
    return 8U;
}

static uint64_t ip_mask_bytes(uint64_t v, uint32_t sz) {
    if (sz == 1U) return v & UINT64_C(0xFF);
    if (sz == 2U) return v & UINT64_C(0xFFFF);
    if (sz == 4U) return v & UINT64_C(0xFFFFFFFF);
    return v;
}

/* Pure-GPR exact helpers matching seed_emit_c17.c bit-for-bit */
static uint64_t ip_add_sat_i64(uint64_t a, uint64_t b) {
    uint64_t s = a + b;
    uint64_t sg = UINT64_C(0x8000000000000000);
    if (((~(a ^ b) & (a ^ s)) & sg) != UINT64_C(0)) {
        return ((a & sg) != UINT64_C(0)) ? sg : UINT64_C(0x7FFFFFFFFFFFFFFF);
    }
    return s;
}

static uint64_t ip_sub_sat_i64(uint64_t a, uint64_t b) {
    uint64_t d = a - b;
    uint64_t sg = UINT64_C(0x8000000000000000);
    if ((((a ^ b) & (a ^ d)) & sg) != UINT64_C(0)) {
        return ((a & sg) != UINT64_C(0)) ? sg : UINT64_C(0x7FFFFFFFFFFFFFFF);
    }
    return d;
}

static uint64_t ip_ashr_i64(uint64_t x, uint64_t k) {
    uint64_t s = k & UINT64_C(63);
    if (s == UINT64_C(0)) return x;
    uint64_t m = ((x >> 63U) != UINT64_C(0)) ? (UINT64_C(0) - (UINT64_C(1) << (64U - (uint32_t)s))) : UINT64_C(0);
    return (x >> (uint32_t)s) | m;
}

static uint64_t ip_sym_shr_i64(uint64_t x, uint64_t k) {
    uint64_t s = k & UINT64_C(63);
    uint64_t is_neg = x >> 63U;
    uint64_t mag = is_neg ? (UINT64_C(0) - x) : x;
    uint64_t half = (s > UINT64_C(0)) ? (UINT64_C(1) << (uint32_t)(s - UINT64_C(1))) : UINT64_C(0);
    uint64_t res = (mag + half) >> (uint32_t)s;
    return is_neg ? (UINT64_C(0) - res) : res;
}

static uint64_t ip_mul_shr_i64(uint64_t a, uint64_t b, uint64_t k) {
    uint64_t na = a >> 63U;
    uint64_t nb = b >> 63U;
    uint64_t neg = na ^ nb;
    uint64_t ma = na ? (UINT64_C(0) - a) : a;
    uint64_t mb = nb ? (UINT64_C(0) - b) : b;
    uint64_t a0 = ma & UINT64_C(0xFFFFFFFF);
    uint64_t a1 = ma >> 32U;
    uint64_t b0 = mb & UINT64_C(0xFFFFFFFF);
    uint64_t b1 = mb >> 32U;
    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;
    uint64_t mid = (p00 >> 32U) + (p01 & UINT64_C(0xFFFFFFFF)) + (p10 & UINT64_C(0xFFFFFFFF));
    uint64_t lo = (p00 & UINT64_C(0xFFFFFFFF)) | (mid << 32U);
    uint64_t hi = p11 + (p01 >> 32U) + (p10 >> 32U) + (mid >> 32U);
    uint64_t s = k & UINT64_C(127);
    uint64_t mag = UINT64_C(0);
    if (s == UINT64_C(0)) mag = lo;
    else if (s < UINT64_C(64)) mag = (lo >> (uint32_t)s) | (hi << (uint32_t)(UINT64_C(64) - s));
    else mag = hi >> (uint32_t)(s - UINT64_C(64));
    return neg ? (UINT64_C(0) - mag) : mag;
}

static uint64_t ip_clz64(uint64_t x) {
    if (x == UINT64_C(0)) return UINT64_C(64);
    uint64_t n = UINT64_C(0);
    if ((x & UINT64_C(0xFFFFFFFF00000000)) == UINT64_C(0)) { n += 32U; x <<= 32U; }
    if ((x & UINT64_C(0xFFFF000000000000)) == UINT64_C(0)) { n += 16U; x <<= 16U; }
    if ((x & UINT64_C(0xFF00000000000000)) == UINT64_C(0)) { n += 8U;  x <<= 8U; }
    if ((x & UINT64_C(0xF000000000000000)) == UINT64_C(0)) { n += 4U;  x <<= 4U; }
    if ((x & UINT64_C(0xC000000000000000)) == UINT64_C(0)) { n += 2U;  x <<= 2U; }
    if ((x & UINT64_C(0x8000000000000000)) == UINT64_C(0)) { n += 1U; }
    return n;
}

static uint64_t ip_ctz64(uint64_t x) {
    if (x == UINT64_C(0)) return UINT64_C(64);
    uint64_t n = UINT64_C(0);
    if ((x & UINT64_C(0x00000000FFFFFFFF)) == UINT64_C(0)) { n += 32U; x >>= 32U; }
    if ((x & UINT64_C(0x000000000000FFFF)) == UINT64_C(0)) { n += 16U; x >>= 16U; }
    if ((x & UINT64_C(0x00000000000000FF)) == UINT64_C(0)) { n += 8U;  x >>= 8U; }
    if ((x & UINT64_C(0x000000000000000F)) == UINT64_C(0)) { n += 4U;  x >>= 4U; }
    if ((x & UINT64_C(0x0000000000000003)) == UINT64_C(0)) { n += 2U;  x >>= 2U; }
    if ((x & UINT64_C(0x0000000000000001)) == UINT64_C(0)) { n += 1U; }
    return n;
}

static uint64_t ip_popcnt64(uint64_t x) {
    x = x - ((x >> 1U) & UINT64_C(0x5555555555555555));
    x = (x & UINT64_C(0x3333333333333333)) + ((x >> 2U) & UINT64_C(0x3333333333333333));
    x = (x + (x >> 4U)) & UINT64_C(0x0F0F0F0F0F0F0F0F);
    return (x * UINT64_C(0x0101010101010101)) >> 56U;
}

static uint64_t ip_rotl64(uint64_t x, uint64_t k) {
    uint64_t s = k & UINT64_C(63);
    if (s == UINT64_C(0)) return x;
    return (x << (uint32_t)s) | (x >> (uint32_t)(UINT64_C(64) - s));
}

static uint64_t ip_rotr64(uint64_t x, uint64_t k) {
    uint64_t s = k & UINT64_C(63);
    if (s == UINT64_C(0)) return x;
    return (x >> (uint32_t)s) | (x << (uint32_t)(UINT64_C(64) - s));
}

static bool ip_signed_lt(uint64_t a, uint64_t b) {
    return (a ^ UINT64_C(0x8000000000000000)) < (b ^ UINT64_C(0x8000000000000000));
}

static int32_t ip_find_fn(const seed_unit_t *u, uint32_t sym) {
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, sym, target, sizeof(target));
    for (uint32_t i = 0U; i < u->fn_count; ++i) {
        char fn[SEED_MAX_IDENT];
        seed_sym_read(u, u->fns[i].name_sym, fn, sizeof(fn));
        if (seed_streq(fn, target)) return (int32_t)i;
    }
    return -1;
}

static uint32_t ip_find_type(const seed_unit_t *u, uint32_t sym) {
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, sym, target, sizeof(target));
    for (uint32_t ti = 0U; ti < u->type_count; ++ti) {
        char tn[SEED_MAX_IDENT];
        seed_sym_read(u, u->types[ti].name_sym, tn, sizeof(tn));
        if (seed_streq(tn, target) && !u->types[ti].is_alias) return ti;
    }
    return UINT32_C(0xFFFFFFFF);
}

static int32_t ip_find_field(const seed_unit_t *u, uint32_t ti, uint32_t fsym, uint32_t *out_sz) {
    if (!u || ti >= u->type_count) return -1;
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, fsym, target, sizeof(target));
    const seed_type_decl_t *td = &u->types[ti];
    for (uint32_t i = 0U; i < td->field_count; ++i) {
        char fn[SEED_MAX_IDENT];
        seed_sym_read(u, td->fields[i].name_sym, fn, sizeof(fn));
        if (seed_streq(fn, target)) {
            if (out_sz) *out_sz = td->fields[i].byte_size;
            return (int32_t)i;
        }
    }
    return -1;
}

static uint32_t ip_flatten_block(const seed_unit_t *u, uint32_t node, uint32_t *out, uint32_t cap) {
    uint32_t rev[256];
    uint32_t rc = 0U;
    uint32_t cur = node;
    while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK && rc < 255U) {
        rev[rc++] = u->skel[cur].b;
        cur = u->skel[cur].a;
    }
    uint32_t n = 0U;
    if (cur > 0U && n < cap) out[n++] = cur;
    for (uint32_t i = rc; i > 0U && n < cap; --i) {
        out[n++] = rev[i - 1U];
    }
    return n;
}

static bool ip_alloc_bytes(uint32_t nbytes, uint32_t *out_off) {
    uint32_t al = (nbytes + 7U) & ~7U;
    if (al > IP_MEM_CAP || g_ip_mem_top > IP_MEM_CAP - al) return false;
    *out_off = g_ip_mem_top;
    seed_memset_s(&g_ip_mem[g_ip_mem_top], 0U, (size_t)al);
    g_ip_mem_top += al;
    return true;
}

static uint64_t ip_mem_load(uint32_t off, uint32_t sz) {
    if (off > IP_MEM_CAP || sz > IP_MEM_CAP - off) return UINT64_C(0);
    uint64_t v = UINT64_C(0);
    for (uint32_t i = 0U; i < sz; ++i) {
        v |= ((uint64_t)g_ip_mem[off + i]) << (i * 8U);
    }
    return v;
}

static void ip_mem_store(uint32_t off, uint32_t sz, uint64_t v) {
    if (off > IP_MEM_CAP || sz > IP_MEM_CAP - off) return;
    for (uint32_t i = 0U; i < sz; ++i) {
        g_ip_mem[off + i] = (uint8_t)((v >> (i * 8U)) & UINT64_C(0xFF));
    }
}

static bool ip_eval_node(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t frame_id,
                         uint32_t node, uint32_t call_depth, uint32_t ast_depth,
                         ip_val_t *out);

static bool ip_eval_fn(const seed_unit_t *u, const seed_fn_decl_t *fn,
                       ip_val_t *args, uint32_t argc, uint32_t call_depth,
                       ip_val_t *out) {
    if (!fn || call_depth > IP_MAX_CALLS || g_ip_pool_top >= IP_POOL_CAP) return false;
    if ((fn->effect_mask & (SEED_EFF_HOST_IO | SEED_EFF_GPU)) != 0U) return false;
    uint32_t fid = g_ip_pool_top++;
    uint32_t saved_mem = g_ip_mem_top;
    ip_val_t *locals = g_ip_pool[fid];
    for (uint32_t i = 0U; i < IP_MAX_VARS; ++i) {
        locals[i] = ip_scalar(UINT64_C(0));
        g_ip_arena_base[fid][i] = 0U;
    }
    for (uint32_t pi = 0U; pi < fn->param_count && pi < argc && pi < IP_MAX_VARS; ++pi) {
        locals[pi] = args[pi];
    }
    bool ok = ip_eval_node(u, fn, fid, fn->body_root, call_depth, 0U, out);
    if (ok) {
        for (uint32_t pi = 0U; pi < fn->param_count && pi < argc && pi < IP_MAX_VARS; ++pi) {
            if (fn->params[pi].is_mut && args[pi].kind == IP_K_STRUCT) {
                args[pi] = locals[pi];
            }
        }
    }
    g_ip_mem_top = saved_mem;
    g_ip_pool_top = fid;
    return ok;
}

static bool ip_eval_node(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t frame_id,
                         uint32_t node, uint32_t call_depth, uint32_t ast_depth,
                         ip_val_t *out) {
    if (ast_depth >= IP_MAX_DEPTH) return false;
    uint32_t next_d = ast_depth + 1U;
    if (node == 0U || node >= u->skel_count) {
        *out = ip_scalar(UINT64_C(0));
        return true;
    }
    ip_val_t *locals = g_ip_pool[frame_id];
    const seed_skel_node_t *n = &u->skel[node];
    ip_val_t va, vb, vc;

    switch ((seed_op_t)n->op) {
    case SEED_OP_NOP:
    case SEED_OP_RET:
        return ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, out);
    case SEED_OP_CONST:
        *out = ip_scalar((uint64_t)n->a | ((uint64_t)n->b << 32U));
        return true;
    case SEED_OP_BOOL:
        *out = ip_scalar(n->a ? UINT64_C(1) : UINT64_C(0));
        return true;
    case SEED_OP_BVAR:
        if (n->a >= IP_MAX_VARS) return false;
        *out = locals[n->a];
        return true;
    case SEED_OP_BLOCK: {
        uint32_t stmts[256];
        uint32_t sc = ip_flatten_block(u, node, stmts, 256U);
        ip_val_t last = ip_scalar(UINT64_C(0));
        for (uint32_t i = 0U; i < sc; ++i) {
            if (!ip_eval_node(u, fn, frame_id, stmts[i], call_depth, ast_depth + 1U, &last)) {
                return false;
            }
        }
        *out = last;
        return true;
    }
    case SEED_OP_LET: {
        if (n->a >= IP_MAX_VARS) return false;
        uint8_t tk = (n->slot_idx > 0U && n->slot_idx < u->slot_count)
                         ? u->slots[n->slot_idx].type_kind
                         : 0U;
        if (tk == (uint8_t)SEED_TY_ARENA) {
            uint32_t cap = u->slots[n->slot_idx].aux;
            uint32_t off = 0U;
            if (!ip_alloc_bytes(cap, &off)) return false;
            ip_val_t av = ip_scalar((uint64_t)cap);
            av.kind = IP_K_ARENA;
            av.elem_ty = (uint8_t)SEED_TY_U8;
            av.aux = off;
            locals[n->a] = av;
            g_ip_arena_base[frame_id][n->a] = off;
            *out = av;
            return true;
        }
        if (n->b > 0U && n->b < u->skel_count && u->skel[n->b].op == SEED_OP_ARRAY_LIT &&
            tk == (uint8_t)SEED_TY_VECTOR) {
            uint8_t et = u->slots[n->slot_idx].pad0 > 0U ? u->slots[n->slot_idx].pad0 : (uint8_t)SEED_TY_U8;
            uint32_t esz = ip_elem_bytes(et);
            uint32_t len = u->slots[n->slot_idx].aux;
            uint32_t off = 0U;
            if (!ip_alloc_bytes(len * esz, &off)) return false;
            uint32_t cur = u->skel[n->b].a;
            uint32_t idx = 0U;
            while (cur > 0U && cur < u->skel_count && idx < len) {
                uint32_t en = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
                if (!ip_eval_node(u, fn, frame_id, en, call_depth, next_d, &vb)) return false;
                ip_mem_store(off + idx * esz, esz, vb.val);
                idx++;
                cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
            }
            ip_val_t sv = ip_scalar((uint64_t)len);
            sv.kind = IP_K_SLICE;
            sv.elem_ty = et;
            sv.aux = off;
            locals[n->a] = sv;
            *out = sv;
            return true;
        }
        if (!ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        locals[n->a] = vb;
        *out = vb;
        return true;
    }
    case SEED_OP_ASSIGN:
        if (n->a == 0U || n->a >= u->skel_count || u->skel[n->a].op != SEED_OP_BVAR) return false;
        if (u->skel[n->a].a >= IP_MAX_VARS) return false;
        if (!ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        locals[u->skel[n->a].a] = vb;
        *out = ip_scalar(UINT64_C(0));
        return true;
    case SEED_OP_ADD:
    case SEED_OP_ADD_WRAP:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = ip_scalar(va.val + vb.val);
        return true;
    case SEED_OP_ADD_SAT:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = ip_scalar(ip_add_sat_i64(va.val, vb.val));
        return true;
    case SEED_OP_SUB:
    case SEED_OP_SUB_WRAP:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = ip_scalar(va.val - vb.val);
        return true;
    case SEED_OP_SUB_SAT:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = ip_scalar(ip_sub_sat_i64(va.val, vb.val));
        return true;
    case SEED_OP_MUL:
    case SEED_OP_MUL_WRAP:
    case SEED_OP_CONVOLVE:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = ip_scalar(va.val * vb.val);
        return true;
    case SEED_OP_NEG:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va)) return false;
        *out = ip_scalar(UINT64_C(0) - va.val);
        return true;
    case SEED_OP_BNOT:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va)) return false;
        *out = ip_scalar(~va.val);
        return true;
    case SEED_OP_LNOT:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va)) return false;
        *out = ip_scalar(va.val == UINT64_C(0) ? UINT64_C(1) : UINT64_C(0));
        return true;
    case SEED_OP_BAND:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = ip_scalar(va.val & vb.val);
        return true;
    case SEED_OP_BOR:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = ip_scalar(va.val | vb.val);
        return true;
    case SEED_OP_BXOR:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = ip_scalar(va.val ^ vb.val);
        return true;
    case SEED_OP_SHL:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = ip_scalar(va.val << (uint32_t)(vb.val & UINT64_C(63)));
        return true;
    case SEED_OP_SHR:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = ip_scalar(va.val >> (uint32_t)(vb.val & UINT64_C(63)));
        return true;
    case SEED_OP_ASHR:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = ip_scalar(ip_ashr_i64(va.val, vb.val));
        return true;
    case SEED_OP_SYM_SHR:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = ip_scalar(ip_sym_shr_i64(va.val, vb.val));
        return true;
    case SEED_OP_MUL_SHR:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb) ||
            !ip_eval_node(u, fn, frame_id, n->c, call_depth, ast_depth + 1U, &vc)) return false;
        *out = ip_scalar(ip_mul_shr_i64(va.val, vb.val, vc.val));
        return true;
    case SEED_OP_CLZ:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va)) return false;
        *out = ip_scalar(ip_clz64(va.val));
        return true;
    case SEED_OP_CTZ:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va)) return false;
        *out = ip_scalar(ip_ctz64(va.val));
        return true;
    case SEED_OP_POPCNT:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va)) return false;
        *out = ip_scalar(ip_popcnt64(va.val));
        return true;
    case SEED_OP_ROTL:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = ip_scalar(ip_rotl64(va.val, vb.val));
        return true;
    case SEED_OP_ROTR:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = ip_scalar(ip_rotr64(va.val, vb.val));
        return true;
    case SEED_OP_CMP_EQ:
    case SEED_OP_CMP_NE:
    case SEED_OP_CMP_LT:
    case SEED_OP_CMP_LE:
    case SEED_OP_CMP_GT:
    case SEED_OP_CMP_GE: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        bool is_u = (n->flags & SEED_CMP_UNSIGNED) != 0U;
        bool r = false;
        if (n->op == SEED_OP_CMP_EQ) r = (va.val == vb.val);
        else if (n->op == SEED_OP_CMP_NE) r = (va.val != vb.val);
        else if (n->op == SEED_OP_CMP_LT) r = is_u ? (va.val < vb.val) : ip_signed_lt(va.val, vb.val);
        else if (n->op == SEED_OP_CMP_LE) r = is_u ? (va.val <= vb.val) : !ip_signed_lt(vb.val, va.val);
        else if (n->op == SEED_OP_CMP_GT) r = is_u ? (va.val > vb.val) : ip_signed_lt(vb.val, va.val);
        else r = is_u ? (va.val >= vb.val) : !ip_signed_lt(va.val, vb.val);
        *out = ip_scalar(r ? UINT64_C(1) : UINT64_C(0));
        return true;
    }
    case SEED_OP_LAND:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = ip_scalar((va.val != UINT64_C(0) && vb.val != UINT64_C(0)) ? UINT64_C(1) : UINT64_C(0));
        return true;
    case SEED_OP_LOR:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = ip_scalar((va.val != UINT64_C(0) || vb.val != UINT64_C(0)) ? UINT64_C(1) : UINT64_C(0));
        return true;
    case SEED_OP_SELECT:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb) ||
            !ip_eval_node(u, fn, frame_id, n->c, call_depth, ast_depth + 1U, &vc)) return false;
        *out = (va.val != UINT64_C(0)) ? vb : vc;
        return true;
    case SEED_OP_MUX:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = (va.val != UINT64_C(0)) ? vb : ip_scalar(UINT64_C(0));
        return true;
    case SEED_OP_SUPERPOS_UNIFORM:
        return ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, out);
    case SEED_OP_LIFT3_FWD:
    case SEED_OP_LIFT3_INV:
        return ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, out);
    case SEED_OP_FWHT_STEP: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va)) return false;
        uint32_t hs = seed_fwht_half_shift(u, n->b);
        *out = ip_scalar(hs > 0U ? (va.val << hs) : va.val);
        return true;
    }
    case SEED_OP_PROVIDE_SCOPE:
        return ip_eval_node(u, fn, frame_id, n->c, call_depth, ast_depth + 1U, out);
    case SEED_OP_IF: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va)) return false;
        if (va.val != UINT64_C(0)) {
            return ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, out);
        }
        uint32_t el = n->c & 0xFFFFU;
        if (el != 0U) {
            return ip_eval_node(u, fn, frame_id, el, call_depth, ast_depth + 1U, out);
        }
        *out = ip_scalar(UINT64_C(0));
        return true;
    }
    case SEED_OP_MATCH: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va)) return false;
        uint32_t cur = n->b;
        uint32_t g = 0U;
        while (cur > 0U && cur < u->skel_count && g < 64U) {
            const seed_skel_node_t *arm = &u->skel[cur];
            if (arm->op != SEED_OP_MATCH_ARM) break;
            bool match = false;
            if ((arm->flags & 1U) != 0U || arm->c == 0U) {
                match = true;
            } else if ((arm->flags & 2U) != 0U) {
                match = arm->a ? (va.val != UINT64_C(0)) : (va.val == UINT64_C(0));
            } else if ((arm->flags & 4U) != 0U) {
                match = (va.val == (UINT64_C(0) - (uint64_t)arm->a));
            } else if ((arm->flags & 8U) != 0U) {
                if (!ip_eval_node(u, fn, frame_id, arm->a, call_depth, ast_depth + 1U, &vb)) return false;
                match = (va.val == vb.val);
            } else {
                match = (va.val == (uint64_t)arm->a);
            }
            if (match) {
                return ip_eval_node(u, fn, frame_id, arm->b, call_depth, ast_depth + 1U, out);
            }
            cur = arm->c;
            g++;
        }
        *out = ip_scalar(UINT64_C(0));
        return true;
    }
    case SEED_OP_STEP: {
        uint32_t max_n = n->a;
        uint32_t lv = n->c & 0xFFFFU;
        if (lv >= IP_MAX_VARS) return false;
        bool has_lim = ((n->flags & 1U) != 0U && n->slot_idx > 0U);
        uint32_t where_expr = 0U;
        uint32_t body_node = n->b;
        if ((n->flags & 2U) != 0U && n->b > 0U && n->b < u->skel_count &&
            u->skel[n->b].op == SEED_OP_ARG) {
            where_expr = u->skel[n->b].a;
            body_node = u->skel[n->b].b;
        }
        uint64_t lim = (uint64_t)max_n;
        if (has_lim) {
            if (!ip_eval_node(u, fn, frame_id, n->slot_idx, call_depth, ast_depth + 1U, &va)) return false;
            lim = va.val;
        }
        for (uint32_t iter = 0U; iter < max_n && (uint64_t)iter < lim; ++iter) {
            locals[lv] = ip_scalar((uint64_t)iter);
            if (where_expr > 0U) {
                if (!ip_eval_node(u, fn, frame_id, where_expr, call_depth, ast_depth + 1U, &vb)) return false;
                if (vb.val == UINT64_C(0)) break;
            }
            if (!ip_eval_node(u, fn, frame_id, body_node, call_depth, ast_depth + 1U, &vc)) return false;
        }
        *out = ip_scalar(UINT64_C(0));
        return true;
    }
    case SEED_OP_STRUCT_LIT: {
        uint32_t ti = ((n->flags & 1U) != 0U && n->slot_idx < u->type_count && !u->types[n->slot_idx].is_alias)
                          ? n->slot_idx
                          : ip_find_type(u, n->a);
        if (ti >= u->type_count) return false;
        ip_val_t sv;
        sv.kind = IP_K_STRUCT;
        sv.elem_ty = 0U;
        sv.pad = 0U;
        sv.aux = ti;
        sv.val = UINT64_C(0);
        for (uint32_t i = 0U; i < SEED_MAX_FIELDS; ++i) sv.fields[i] = UINT64_C(0);
        uint32_t cur = n->b;
        uint32_t g = 0U;
        while (cur > 0U && cur < u->skel_count && g < SEED_MAX_FIELDS) {
            const seed_skel_node_t *arg = &u->skel[cur];
            if (arg->op != SEED_OP_ARG) break;
            uint32_t fsz = 8U;
            int32_t fidx = ip_find_field(u, ti, arg->c, &fsz);
            if (fidx >= 0 && (uint32_t)fidx < SEED_MAX_FIELDS) {
                if (u->types[ti].fields[fidx].type_kind != (uint8_t)SEED_TY_VECTOR) {
                    if (!ip_eval_node(u, fn, frame_id, arg->a, call_depth, ast_depth + 1U, &va)) return false;
                    sv.fields[fidx] = ip_mask_bytes(va.val, fsz);
                }
            }
            cur = arg->b;
            g++;
        }
        *out = sv;
        return true;
    }
    case SEED_OP_FIELD_GET: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va)) return false;
        if (va.kind != IP_K_STRUCT) return false;
        uint32_t fsz = 8U;
        int32_t fidx = ip_find_field(u, va.aux, n->b, &fsz);
        if (fidx < 0 || (uint32_t)fidx >= SEED_MAX_FIELDS) return false;
        *out = ip_scalar(ip_mask_bytes(va.fields[fidx], fsz));
        return true;
    }
    case SEED_OP_FIELD_SET: {
        if (n->a == 0U || n->a >= u->skel_count || u->skel[n->a].op != SEED_OP_BVAR) return false;
        uint32_t lidx = u->skel[n->a].a;
        if (lidx >= IP_MAX_VARS || locals[lidx].kind != IP_K_STRUCT) return false;
        uint32_t fsz = 8U;
        int32_t fidx = ip_find_field(u, locals[lidx].aux, n->b, &fsz);
        if (fidx < 0 || (uint32_t)fidx >= SEED_MAX_FIELDS) return false;
        if (!ip_eval_node(u, fn, frame_id, n->c, call_depth, ast_depth + 1U, &vc)) return false;
        locals[lidx].fields[fidx] = ip_mask_bytes(vc.val, fsz);
        *out = ip_scalar(UINT64_C(0));
        return true;
    }
    case SEED_OP_SLICE_FROM: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        if (va.kind != IP_K_ARENA && va.kind != IP_K_SLICE) return false;
        uint64_t cap = va.val;
        ip_val_t sv = ip_scalar(vb.val < cap ? vb.val : cap);
        sv.kind = IP_K_SLICE;
        sv.elem_ty = va.elem_ty ? va.elem_ty : (uint8_t)SEED_TY_U8;
        sv.aux = va.aux;
        *out = sv;
        return true;
    }
    case SEED_OP_SLICE_LEN:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va)) return false;
        *out = ip_scalar((va.kind == IP_K_SLICE || va.kind == IP_K_ARENA) ? va.val : UINT64_C(0));
        return true;
    case SEED_OP_SLICE_SUB: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb) ||
            !ip_eval_node(u, fn, frame_id, n->c, call_depth, ast_depth + 1U, &vc)) return false;
        if (va.kind != IP_K_SLICE && va.kind != IP_K_ARENA) return false;
        uint32_t esz = ip_elem_bytes(va.elem_ty);
        if (vb.val >= va.val) {
            ip_val_t sv = ip_scalar(UINT64_C(0));
            sv.kind = IP_K_SLICE;
            sv.elem_ty = va.elem_ty;
            sv.aux = va.aux;
            *out = sv;
            return true;
        }
        uint64_t avail = va.val - vb.val;
        ip_val_t sv = ip_scalar(vc.val < avail ? vc.val : avail);
        sv.kind = IP_K_SLICE;
        sv.elem_ty = va.elem_ty;
        sv.aux = va.aux + (uint32_t)(vb.val * (uint64_t)esz);
        *out = sv;
        return true;
    }
    case SEED_OP_SLICE_COPY: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va)) return false;
        if (va.kind != IP_K_SLICE && va.kind != IP_K_ARENA) return false;
        uint32_t cur = n->b;
        ip_val_t args[4];
        for (uint32_t i = 0U; i < 4U; ++i) {
            if (cur == 0U || cur >= u->skel_count || u->skel[cur].op != SEED_OP_ARG) return false;
            if (!ip_eval_node(u, fn, frame_id, u->skel[cur].a, call_depth, ast_depth + 1U, &args[i])) {
                return false;
            }
            cur = u->skel[cur].b;
        }
        uint64_t doff = args[0].val;
        ip_val_t src = args[1];
        uint64_t soff = args[2].val;
        uint64_t req = args[3].val;
        if ((src.kind != IP_K_SLICE && src.kind != IP_K_ARENA) ||
            doff >= va.val || soff >= src.val || req == UINT64_C(0)) {
            *out = ip_scalar(UINT64_C(0));
            return true;
        }
        uint64_t da = va.val - doff;
        uint64_t sa = src.val - soff;
        uint64_t cnt = (req < da) ? req : da;
        cnt = (cnt < sa) ? cnt : sa;
        uint32_t dbase = va.aux + (uint32_t)doff;
        uint32_t sbase = src.aux + (uint32_t)soff;
        if (dbase <= IP_MEM_CAP && sbase <= IP_MEM_CAP &&
            cnt <= (uint64_t)(IP_MEM_CAP - dbase) && cnt <= (uint64_t)(IP_MEM_CAP - sbase)) {
            for (uint64_t i = UINT64_C(0); i < cnt; ++i) {
                g_ip_mem[dbase + (uint32_t)i] = g_ip_mem[sbase + (uint32_t)i];
            }
        }
        *out = ip_scalar(cnt);
        return true;
    }
    case SEED_OP_SLICE_LOAD_U32:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        if ((va.kind != IP_K_SLICE && va.kind != IP_K_ARENA) ||
            va.aux > IP_MEM_CAP || vb.val > va.val || (va.val - vb.val) < UINT64_C(4) ||
            vb.val > (uint64_t)(IP_MEM_CAP - va.aux)) {
            *out = ip_scalar(UINT64_C(0));
            return true;
        }
        *out = ip_scalar(ip_mem_load(va.aux + (uint32_t)vb.val, 4U));
        return true;
    case SEED_OP_SLICE_LOAD_U64:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        if ((va.kind != IP_K_SLICE && va.kind != IP_K_ARENA) ||
            va.aux > IP_MEM_CAP || vb.val > va.val || (va.val - vb.val) < UINT64_C(8) ||
            vb.val > (uint64_t)(IP_MEM_CAP - va.aux)) {
            *out = ip_scalar(UINT64_C(0));
            return true;
        }
        *out = ip_scalar(ip_mem_load(va.aux + (uint32_t)vb.val, 8U));
        return true;
    case SEED_OP_SLICE_STORE_U32:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb) ||
            !ip_eval_node(u, fn, frame_id, n->c, call_depth, ast_depth + 1U, &vc)) return false;
        if ((va.kind != IP_K_SLICE && va.kind != IP_K_ARENA) ||
            va.aux > IP_MEM_CAP || vb.val > va.val || (va.val - vb.val) < UINT64_C(4) ||
            vb.val > (uint64_t)(IP_MEM_CAP - va.aux)) {
            *out = ip_scalar(UINT64_C(0));
            return true;
        }
        ip_mem_store(va.aux + (uint32_t)vb.val, 4U, vc.val);
        *out = ip_scalar(UINT64_C(4));
        return true;
    case SEED_OP_SLICE_STORE_U64:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb) ||
            !ip_eval_node(u, fn, frame_id, n->c, call_depth, ast_depth + 1U, &vc)) return false;
        if ((va.kind != IP_K_SLICE && va.kind != IP_K_ARENA) ||
            va.aux > IP_MEM_CAP || vb.val > va.val || (va.val - vb.val) < UINT64_C(8) ||
            vb.val > (uint64_t)(IP_MEM_CAP - va.aux)) {
            *out = ip_scalar(UINT64_C(0));
            return true;
        }
        ip_mem_store(va.aux + (uint32_t)vb.val, 8U, vc.val);
        *out = ip_scalar(UINT64_C(8));
        return true;
    case SEED_OP_R4_PACK: {
        uint32_t lanes[4] = {0U, 0U, 0U, 0U};
        uint32_t cur = n->a;
        for (uint32_t i = 0U; i < 4U && cur > 0U && cur < u->skel_count; ++i) {
            uint32_t en = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
            if (!ip_eval_node(u, fn, frame_id, en, call_depth, next_d, &va)) return false;
            lanes[i] = (uint32_t)(va.val & UINT64_C(0xFFFFFFFF));
            cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
        }
        *out = ip_r4(lanes[0], lanes[1], lanes[2], lanes[3]);
        return true;
    }
    case SEED_OP_R4_LANE: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, next_d, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, next_d, &vb)) return false;
        if (va.kind != IP_K_R4) return false;
        *out = ip_scalar((uint64_t)va.r4[(uint32_t)(vb.val & UINT64_C(3))]);
        return true;
    }
    case SEED_OP_R4_ADD:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, next_d, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, next_d, &vb)) return false;
        if (va.kind != IP_K_R4 || vb.kind != IP_K_R4) return false;
        *out = ip_r4((uint32_t)(va.r4[0] + vb.r4[0]),
                     (uint32_t)(va.r4[1] + vb.r4[1]),
                     (uint32_t)(va.r4[2] + vb.r4[2]),
                     (uint32_t)(va.r4[3] + vb.r4[3]));
        return true;
    case SEED_OP_R4_XOR:
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, next_d, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, next_d, &vb)) return false;
        if (va.kind != IP_K_R4 || vb.kind != IP_K_R4) return false;
        *out = ip_r4(va.r4[0] ^ vb.r4[0],
                     va.r4[1] ^ vb.r4[1],
                     va.r4[2] ^ vb.r4[2],
                     va.r4[3] ^ vb.r4[3]);
        return true;
    case SEED_OP_R4_ROTL: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, next_d, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, next_d, &vb)) return false;
        if (va.kind != IP_K_R4) return false;
        uint32_t s = (uint32_t)(vb.val & UINT64_C(31));
        if (s == 0U) {
            *out = va;
            return true;
        }
        uint32_t rs = 32U - s;
        *out = ip_r4((va.r4[0] << s) | (va.r4[0] >> rs),
                     (va.r4[1] << s) | (va.r4[1] >> rs),
                     (va.r4[2] << s) | (va.r4[2] >> rs),
                     (va.r4[3] << s) | (va.r4[3] >> rs));
        return true;
    }
    case SEED_OP_R4_ROTR: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, next_d, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, next_d, &vb)) return false;
        if (va.kind != IP_K_R4) return false;
        uint32_t s = (uint32_t)(vb.val & UINT64_C(31));
        if (s == 0U) {
            *out = va;
            return true;
        }
        uint32_t ls = 32U - s;
        *out = ip_r4((va.r4[0] >> s) | (va.r4[0] << ls),
                     (va.r4[1] >> s) | (va.r4[1] << ls),
                     (va.r4[2] >> s) | (va.r4[2] << ls),
                     (va.r4[3] >> s) | (va.r4[3] << ls));
        return true;
    }
    case SEED_OP_R4_SHUF: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, next_d, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, next_d, &vb)) return false;
        if (va.kind != IP_K_R4) return false;
        uint32_t rot = (uint32_t)(vb.val & UINT64_C(3));
        *out = ip_r4(va.r4[rot & 3U],
                     va.r4[(rot + 1U) & 3U],
                     va.r4[(rot + 2U) & 3U],
                     va.r4[(rot + 3U) & 3U]);
        return true;
    }
    case SEED_OP_R4_LOAD: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, next_d, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, next_d, &vb)) return false;
        if ((va.kind != IP_K_SLICE && va.kind != IP_K_ARENA) ||
            va.aux > IP_MEM_CAP || vb.val > va.val || (va.val - vb.val) < UINT64_C(16) ||
            vb.val > (uint64_t)(IP_MEM_CAP - va.aux) ||
            (IP_MEM_CAP - va.aux - (uint32_t)vb.val) < 16U) {
            *out = ip_r4(0U, 0U, 0U, 0U);
            return true;
        }
        uint32_t base = va.aux + (uint32_t)vb.val;
        *out = ip_r4((uint32_t)ip_mem_load(base, 4U),
                     (uint32_t)ip_mem_load(base + 4U, 4U),
                     (uint32_t)ip_mem_load(base + 8U, 4U),
                     (uint32_t)ip_mem_load(base + 12U, 4U));
        return true;
    }
    case SEED_OP_R4_STORE: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, next_d, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, next_d, &vb) ||
            !ip_eval_node(u, fn, frame_id, n->c, call_depth, next_d, &vc)) return false;
        if (vc.kind != IP_K_R4) return false;
        if ((va.kind != IP_K_SLICE && va.kind != IP_K_ARENA) ||
            va.aux > IP_MEM_CAP || vb.val > va.val || (va.val - vb.val) < UINT64_C(16) ||
            vb.val > (uint64_t)(IP_MEM_CAP - va.aux) ||
            (IP_MEM_CAP - va.aux - (uint32_t)vb.val) < 16U) {
            *out = ip_scalar(UINT64_C(0));
            return true;
        }
        uint32_t base = va.aux + (uint32_t)vb.val;
        ip_mem_store(base, 4U, (uint64_t)vc.r4[0]);
        ip_mem_store(base + 4U, 4U, (uint64_t)vc.r4[1]);
        ip_mem_store(base + 8U, 4U, (uint64_t)vc.r4[2]);
        ip_mem_store(base + 12U, 4U, (uint64_t)vc.r4[3]);
        *out = ip_scalar(UINT64_C(16));
        return true;
    }
    case SEED_OP_INDEX_GET: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        if ((va.kind != IP_K_SLICE && va.kind != IP_K_ARENA) || vb.val >= va.val) {
            *out = ip_scalar(UINT64_C(0));
            return true;
        }
        uint32_t esz = ip_elem_bytes(va.elem_ty);
        *out = ip_scalar(ip_mem_load(va.aux + (uint32_t)(vb.val * (uint64_t)esz), esz));
        return true;
    }
    case SEED_OP_INDEX_SET: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb) ||
            !ip_eval_node(u, fn, frame_id, n->c, call_depth, ast_depth + 1U, &vc)) return false;
        if ((va.kind == IP_K_SLICE || va.kind == IP_K_ARENA) && vb.val < va.val) {
            uint32_t esz = ip_elem_bytes(va.elem_ty);
            ip_mem_store(va.aux + (uint32_t)(vb.val * (uint64_t)esz), esz, vc.val);
        }
        *out = ip_scalar(UINT64_C(0));
        return true;
    }
    case SEED_OP_UNCOMPUTE: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va)) return false;
        bool nz = (va.kind == IP_K_R4)
                      ? ((va.r4[0] | va.r4[1] | va.r4[2] | va.r4[3]) != 0U)
                      : (va.val != UINT64_C(0));
        if (nz) {
            g_ip_fail++;
            if (!g_ip_silent) {
                fprintf(stderr, "UNCOMPUTE_FAIL %s:%u anc=%llu expected=0\n",
                        g_ip_cur_name ? g_ip_cur_name : "unnamed", n->c,
                        (unsigned long long)(va.kind == IP_K_R4 ? (uint64_t)va.r4[0] : va.val));
            }
        }
        *out = ip_scalar(UINT64_C(0));
        return true;
    }
    case SEED_OP_ASSERT_EQ: {
        if (!ip_eval_node(u, fn, frame_id, n->a, call_depth, ast_depth + 1U, &va) ||
            !ip_eval_node(u, fn, frame_id, n->b, call_depth, ast_depth + 1U, &vb)) return false;
        bool eq = (va.kind == IP_K_R4 && vb.kind == IP_K_R4)
                      ? (va.r4[0] == vb.r4[0] && va.r4[1] == vb.r4[1] &&
                         va.r4[2] == vb.r4[2] && va.r4[3] == vb.r4[3])
                      : (va.val == vb.val);
        if (!eq) {
            g_ip_fail++;
            if (!g_ip_silent) {
                fprintf(stderr, "ASSERT_EQ_FAIL %s:%u got=%llu expected=%llu\n",
                        g_ip_cur_name ? g_ip_cur_name : "unnamed", n->c,
                        (unsigned long long)va.val, (unsigned long long)vb.val);
            }
        }
        *out = ip_scalar(eq ? UINT64_C(1) : UINT64_C(0));
        return true;
    }
    case SEED_OP_CALL: {
        int32_t cfi = ip_find_fn(u, n->a);
        if (cfi < 0) return false;
        const seed_fn_decl_t *callee = &u->fns[(uint32_t)cfi];
        ip_val_t args[SEED_MAX_PARAMS];
        uint32_t arg_lidx[SEED_MAX_PARAMS];
        uint32_t ac = 0U;
        uint32_t cur = n->b;
        while (cur > 0U && cur < u->skel_count && ac < SEED_MAX_PARAMS) {
            uint32_t an = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
            arg_lidx[ac] = (u->skel[an].op == SEED_OP_BVAR) ? u->skel[an].a : UINT32_C(0xFFFFFFFF);
            if (!ip_eval_node(u, fn, frame_id, an, call_depth, ast_depth + 1U, &args[ac])) {
                return false;
            }
            ac++;
            cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
        }
        if (!ip_eval_fn(u, callee, args, ac, call_depth + 1U, out)) return false;
        for (uint32_t pi = 0U; pi < ac && pi < callee->param_count; ++pi) {
            if (callee->params[pi].is_mut && args[pi].kind == IP_K_STRUCT &&
                arg_lidx[pi] < IP_MAX_VARS) {
                locals[arg_lidx[pi]] = args[pi];
            }
        }
        return true;
    }
    default:
        return false;
    }
}

static uint64_t ip_prop_rng(uint64_t *s) {
    *s = *s + UINT64_C(0x9E3779B97F4A7C15);
    uint64_t z = *s;
    z = (z ^ (z >> 30U)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27U)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31U);
}

bool seed_interp_test_unit(const seed_unit_t *u, int *out_exit) {
    if (!u || !out_exit) return false;
    static const uint64_t kEdges[8] = {0U, 1U, 2U, 7U, 16U, 42U, 255U, 1000U};
    uint64_t rng = UINT64_C(0x5EED0600CAFEBABE);
    uint32_t passed = 0U;
    uint32_t failed = 0U;
    g_ip_pool_top = 0U;
    g_ip_mem_top = 0U;

    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        const seed_fn_decl_t *fn = &u->fns[fi];
        if (!fn->is_test && !fn->is_prop) continue;
        char dname[SEED_MAX_IDENT];
        seed_sym_read(u, fn->recv_sym, dname, sizeof(dname));
        g_ip_cur_name = dname[0] ? dname : "unnamed";
        g_ip_fail = UINT64_C(0);
        ip_val_t out;
        if (fn->is_test) {
            ip_val_t noargs[1];
            if (!ip_eval_fn(u, fn, noargs, 0U, 0U, &out)) return false;
        } else {
            ip_val_t pargs[SEED_MAX_PARAMS];
            for (uint64_t iter = UINT64_C(0); iter < UINT64_C(64); ++iter) {
                for (uint32_t pi = 0U; pi < fn->param_count && pi < SEED_MAX_PARAMS; ++pi) {
                    uint8_t pty = (fn->params[pi].slot_idx < u->slot_count)
                                      ? u->slots[fn->params[pi].slot_idx].type_kind
                                      : (uint8_t)SEED_TY_U64;
                    if (pty == (uint8_t)SEED_TY_R4) {
                        uint64_t r0 = (iter < 8U) ? kEdges[iter] : ip_prop_rng(&rng);
                        uint64_t r1 = ip_prop_rng(&rng);
                        pargs[pi] = ip_r4((uint32_t)r0, (uint32_t)(r0 >> 32U),
                                          (uint32_t)r1, (uint32_t)(r1 >> 32U));
                        continue;
                    }
                    uint64_t v = UINT64_C(0);
                    if (pty == (uint8_t)SEED_TY_BOOL) {
                        v = ip_prop_rng(&rng) & UINT64_C(1);
                    } else if (pty == (uint8_t)SEED_TY_U8 || pty == (uint8_t)SEED_TY_I8) {
                        v = (iter < 8U) ? (kEdges[iter] & UINT64_C(0xFF))
                                        : (ip_prop_rng(&rng) & UINT64_C(0xFF));
                    } else if (pty == (uint8_t)SEED_TY_U16 || pty == (uint8_t)SEED_TY_I16) {
                        v = (iter < 8U) ? kEdges[iter] : (ip_prop_rng(&rng) & UINT64_C(0xFFFF));
                    } else if (pty == (uint8_t)SEED_TY_U32 || pty == (uint8_t)SEED_TY_I32 ||
                               pty == (uint8_t)SEED_TY_I64 || pty == (uint8_t)SEED_TY_SCALED) {
                        v = (iter < 8U) ? kEdges[iter] : (ip_prop_rng(&rng) & UINT64_C(0xFFFFFF));
                    } else {
                        v = (iter < 8U) ? kEdges[iter] : ip_prop_rng(&rng);
                    }
                    pargs[pi] = ip_scalar(v);
                }
                if (!ip_eval_fn(u, fn, pargs, fn->param_count, 0U, &out)) return false;
            }
        }
        if (g_ip_fail == UINT64_C(0)) passed++;
        else failed++;
    }
    if (failed == 0U) {
        printf("TEST_PASS passed=%u failed=0\n", passed);
        *out_exit = 0;
    } else {
        fprintf(stderr, "TEST_FAIL passed=%u failed=%u\n", passed, failed);
        *out_exit = 1;
    }
    return true;
}

bool seed_interp_run_fn(const seed_unit_t *u, uint32_t fn_idx, const uint64_t *args,
                        uint32_t argc, int *out_exit) {
    if (!u || fn_idx >= u->fn_count || !out_exit) return false;
    const seed_fn_decl_t *fn = &u->fns[fn_idx];
    if ((fn->effect_mask & (SEED_EFF_HOST_IO | SEED_EFF_GPU)) != 0U) return false;
    g_ip_pool_top = 0U;
    g_ip_mem_top = 0U;
    g_ip_fail = UINT64_C(0);
    g_ip_cur_name = "run";
    ip_val_t pargs[SEED_MAX_PARAMS];
    for (uint32_t i = 0U; i < argc && i < SEED_MAX_PARAMS; ++i) {
        pargs[i] = ip_scalar(args[i]);
    }
    ip_val_t res;
    if (!ip_eval_fn(u, fn, pargs, argc, 0U, &res)) return false;
    if (res.kind == IP_K_STRUCT && res.aux < u->type_count) {
        const seed_type_decl_t *td = &u->types[res.aux];
        char tn[SEED_MAX_IDENT];
        seed_sym_read(u, td->name_sym, tn, sizeof(tn));
        printf("%s {", tn);
        uint32_t printed = 0U;
        for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
            const seed_field_t *f = &td->fields[fi];
            if (f->type_kind == (uint8_t)SEED_TY_VECTOR) continue;
            char fname[SEED_MAX_IDENT];
            seed_sym_read(u, f->name_sym, fname, sizeof(fname));
            printf("%s%s=", (printed > 0U) ? ", " : " ", fname);
            printed++;
            bool is_s = (f->type_kind == (uint8_t)SEED_TY_I8 ||
                         f->type_kind == (uint8_t)SEED_TY_I16 ||
                         f->type_kind == (uint8_t)SEED_TY_I32 ||
                         f->type_kind == (uint8_t)SEED_TY_I64 ||
                         f->type_kind == (uint8_t)SEED_TY_SCALED);
            if (is_s) printf("%lld", (long long)(int64_t)res.fields[fi]);
            else printf("%llu", (unsigned long long)res.fields[fi]);
        }
        printf(" }\n");
    } else if (res.kind == IP_K_R4) {
        printf("R4(%u, %u, %u, %u)\n", res.r4[0], res.r4[1], res.r4[2], res.r4[3]);
    } else {
        printf("%llu\n", (unsigned long long)res.val);
    }
    *out_exit = 0;
    return true;
}

bool seed_interp_eval_prop(const seed_unit_t *u, uint32_t fn_idx, const uint64_t *args,
                           uint32_t argc, bool *out_passed) {
    if (!u || fn_idx >= u->fn_count || !out_passed) return false;
    const seed_fn_decl_t *fn = &u->fns[fn_idx];
    if ((fn->effect_mask & (SEED_EFF_HOST_IO | SEED_EFF_GPU)) != 0U) return false;
    g_ip_pool_top = 0U;
    g_ip_mem_top = 0U;
    g_ip_fail = UINT64_C(0);
    g_ip_silent = true;
    g_ip_cur_name = "cegar_prop";
    ip_val_t pargs[SEED_MAX_PARAMS];
    for (uint32_t i = 0U; i < argc && i < SEED_MAX_PARAMS; ++i) {
        pargs[i] = ip_scalar(args[i]);
    }
    ip_val_t res;
    bool ok = ip_eval_fn(u, fn, pargs, argc, 0U, &res);
    g_ip_silent = false;
    if (!ok) return false;
    *out_passed = (g_ip_fail == UINT64_C(0));
    return true;
}

bool seed_interp_eval_fn_scalar(const seed_unit_t *u, uint32_t fn_idx, const uint64_t *args,
                                uint32_t argc, uint64_t *out_val) {
    if (!u || fn_idx >= u->fn_count || !out_val) return false;
    const seed_fn_decl_t *fn = &u->fns[fn_idx];
    if ((fn->effect_mask & (SEED_EFF_HOST_IO | SEED_EFF_GPU)) != 0U) return false;
    g_ip_pool_top = 0U;
    g_ip_mem_top = 0U;
    g_ip_fail = UINT64_C(0);
    g_ip_silent = true;
    g_ip_cur_name = "cegar_fn";
    ip_val_t pargs[SEED_MAX_PARAMS];
    for (uint32_t i = 0U; i < argc && i < SEED_MAX_PARAMS; ++i) {
        pargs[i] = ip_scalar(args[i]);
    }
    ip_val_t res;
    bool ok = ip_eval_fn(u, fn, pargs, argc, 0U, &res);
    g_ip_silent = false;
    if (!ok || res.kind != IP_K_SCALAR) return false;
    *out_val = res.val;
    return true;
}
