/* SPDX-License-Identifier: MIT */
#ifndef SEED_COMMON_H
#define SEED_COMMON_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* ============================================================================
 * SEED_COMMON — Pure-C17 Zero-Heap Compiler Core Data Model & Helpers
 * ============================================================================
 * - Zero malloc/calloc/realloc/free anywhere in compiler/
 * - Strict NSW-clean unsigned wrapping arithmetic helpers
 * - Three-fiber SDAG (SDGR runtime + SDGC columnar archive)
 * - Fixed diagnostic budget: <= 25 tokens per line in `seed check --agent`
 * ============================================================================ */

#define SEED_SDGR_MAGIC UINT32_C(0x52474453) /* "SDGR" LE */
#define SEED_SDGC_MAGIC UINT32_C(0x43474453) /* "SDGC" LE */
#define SEED_SDAG_VER   1U
#define SEED_FLAG_SYMTAB 1U
#define SEED_FLAG_DECLS  2U

#define SEED_MAX_SRC     (262144U)
#define SEED_MAX_TOKS    (65536U)
#define SEED_MAX_SKEL    (32768U)
#define SEED_MAX_SLOTS   (16384U)
#define SEED_MAX_SYMS    (65536U)
#define SEED_MAX_FNS     (1024U)
#define SEED_MAX_TYPES   (256U)
#define SEED_MAX_FIELDS  (32U)
#define SEED_MAX_PARAMS  (16U)
#define SEED_MAX_DIAGS   (64U)
#define SEED_MAX_EDGES   (2048U)
#define SEED_MAX_IDENT   48U
#define SEED_MAX_RING0_STACK 8192U
#define SEED_HOST_WS_BYTES UINT32_C(4194304)

/* Effect bitmask */
#define SEED_EFF_NONE    UINT16_C(0)
#define SEED_EFF_OBSERVE UINT16_C(1U << 0)
#define SEED_EFF_MAGIC   UINT16_C(1U << 1)
#define SEED_EFF_ENTROPY UINT16_C(1U << 2)
#define SEED_EFF_HOST_IO UINT16_C(1U << 3)
#define SEED_EFF_GPU     UINT16_C(1U << 4)
#define SEED_EFF_SECRET  UINT16_C(1U << 5)
#define SEED_EFF_ERASE   UINT16_C(1U << 6)
#define SEED_EFF_SCALE   UINT16_C(1U << 7)

#define SEED_MAX_HOLO_DEPTH  16U
#define SEED_MAX_HOLO_LEAVES 65536U

/* Basis & Ring packed nibble values */
#define SEED_BASIS_TIME      0U
#define SEED_BASIS_WALSH     1U
#define SEED_BASIS_GAUSS_V   2U
#define SEED_BASIS_LIFTING   3U
#define SEED_BASIS_HOLO_AME  4U

#define SEED_RING_INT        0U
#define SEED_RING_ZI         1U
#define SEED_RING_ZW         2U

typedef enum {
    SEED_TY_NONE = 0,
    SEED_TY_U8,
    SEED_TY_I8,
    SEED_TY_U16,
    SEED_TY_I16,
    SEED_TY_U32,
    SEED_TY_I32,
    SEED_TY_U64,
    SEED_TY_I64,
    SEED_TY_U128,
    SEED_TY_I128,
    SEED_TY_BOOL,
    SEED_TY_SCALED,
    SEED_TY_PROJECTIVE,
    SEED_TY_DYADIC,
    SEED_TY_GROUPBITS,
    SEED_TY_SUPERPOS,
    SEED_TY_SECRET,
    SEED_TY_UNIFORM,
    SEED_TY_LANE,
    SEED_TY_FIN,
    SEED_TY_SHIFT,
    SEED_TY_VECTOR,
    SEED_TY_OPTION,
    SEED_TY_INTERVAL64,
    SEED_TY_EXT_F32,
    SEED_TY_EXT_F64,
    SEED_TY_STRUCT,
    SEED_TY_CELL64,
    SEED_TY_ALIAS,
    SEED_TY_SLICE,
    SEED_TY_ARENA,
    SEED_TY_PERIOD,
    SEED_TY_GAUGE,
    SEED_TY_R4
} seed_ty_kind_t;

typedef enum {
    SEED_OP_NOP = 0,
    SEED_OP_CONST,
    SEED_OP_BOOL,
    SEED_OP_BVAR,
    SEED_OP_PARAM,
    SEED_OP_FN_REF,
    SEED_OP_CALL,
    SEED_OP_ADD,
    SEED_OP_ADD_SAT,
    SEED_OP_ADD_WRAP,
    SEED_OP_SUB,
    SEED_OP_SUB_SAT,
    SEED_OP_SUB_WRAP,
    SEED_OP_MUL,
    SEED_OP_MUL_WRAP,
    SEED_OP_NEG,
    SEED_OP_BNOT,
    SEED_OP_LNOT,
    SEED_OP_BAND,
    SEED_OP_BOR,
    SEED_OP_BXOR,
    SEED_OP_SHL,
    SEED_OP_SHR,
    SEED_OP_CMP_EQ,
    SEED_OP_CMP_NE,
    SEED_OP_CMP_LT,
    SEED_OP_CMP_LE,
    SEED_OP_CMP_GT,
    SEED_OP_CMP_GE,
    SEED_OP_LAND,
    SEED_OP_LOR,
    SEED_OP_MUX,
    SEED_OP_PROJ_LT,
    SEED_OP_LIFT3_FWD,
    SEED_OP_LIFT3_INV,
    SEED_OP_FWHT_STEP,
    SEED_OP_SUPERPOS_UNIFORM,
    SEED_OP_SUPERPOS_PROJ,
    SEED_OP_BARRIER,
    SEED_OP_OBSERVE,
    SEED_OP_ENTROPY,
    SEED_OP_LET,
    SEED_OP_ASSIGN,
    SEED_OP_IF,
    SEED_OP_STEP,
    SEED_OP_BLOCK,
    SEED_OP_RET,
    SEED_OP_FIELD_GET,
    SEED_OP_INDEX_GET,
    SEED_OP_ARRAY_LIT,
    SEED_OP_STRUCT_LIT,
    SEED_OP_ARG,
    SEED_OP_ASHR,
    SEED_OP_SYM_SHR,
    SEED_OP_MUL_SHR,
    SEED_OP_CLZ,
    SEED_OP_RESCALE,
    SEED_OP_CONVOLVE,
    SEED_OP_FIELD_SET,
    SEED_OP_INDEX_SET,
    SEED_OP_ROTL,
    SEED_OP_ROTR,
    SEED_OP_CTZ,
    SEED_OP_POPCNT,
    SEED_OP_SELECT,
    SEED_OP_MATCH,         /* a=scrutinee, b=arm_list_head, c=line */
    SEED_OP_MATCH_ARM,     /* a=pat_val_or_wildcard_flag, b=body_expr, c=next_arm; flags&1 = wildcard '_' */
    SEED_OP_ASSERT_EQ,     /* a=lhs, b=rhs, c=line */
    SEED_OP_PROVIDE_SCOPE, /* a=cap_sym, b=val_expr, c=body_expr */
    SEED_OP_SLICE_LEN,       /* a=slice */
    SEED_OP_SLICE_SUB,       /* a=slice, b=off, c=len */
    SEED_OP_SLICE_FROM,      /* a=arena_or_vec, b=len */
    SEED_OP_SLICE_COPY,      /* a=dst, b=SEED_OP_ARG list [dst_off, src, src_off, len], c=line */
    SEED_OP_SLICE_LOAD_U32,  /* a=src, b=off, c=line */
    SEED_OP_SLICE_LOAD_U64,  /* a=src, b=off, c=line */
    SEED_OP_SLICE_STORE_U32, /* a=dst, b=off, c=val */
    SEED_OP_PERIOD_MUL,      /* a=lhs, b=rhs, c=shift_k (Layer-3 Period mult, exp sums mod Z^3) */
    SEED_OP_OBSERVE_PERIOD,  /* a=expr, b=collapse_id (0=NOP/exact), c=line */
    SEED_OP_GAUGE_READ,      /* a=gauge_id (1=EulerGamma,2=Log2Pi), b=scale_exp, c=line */
    SEED_OP_UNCOMPUTE,       /* a=anc_bvar_node, b=0, c=line; flags&1 = static-zero proved */
    SEED_OP_SLICE_STORE_U64, /* a=dst, b=off, c=val */
    SEED_OP_R4_PACK,         /* a=arg_chain(4 scalars), b=0, c=0 */
    SEED_OP_R4_LANE,         /* a=r4_expr, b=lane_idx_expr, c=0 */
    SEED_OP_R4_ADD,          /* a=r4_a, b=r4_b, c=0 */
    SEED_OP_R4_XOR,          /* a=r4_a, b=r4_b, c=0 */
    SEED_OP_R4_ROTL,         /* a=r4_v, b=shift_expr, c=0 */
    SEED_OP_R4_ROTR,         /* a=r4_v, b=shift_expr, c=0 */
    SEED_OP_R4_SHUF,         /* a=r4_v, b=rot_lanes_expr (0..3), c=0 */
    SEED_OP_R4_LOAD,         /* a=slice_expr, b=off_expr, c=0; flags&SEED_NODE_BOUNDS_PROVED */
    SEED_OP_R4_STORE         /* a=slice_expr, b=off_expr, c=r4_val; flags&SEED_NODE_BOUNDS_PROVED */
} seed_op_t;

#define SEED_GAUGE_EULER_GAMMA UINT32_C(1)
#define SEED_GAUGE_LOG2PI      UINT32_C(2)

#define SEED_PCONST_NONE    UINT32_C(0)
#define SEED_PCONST_PI      UINT32_C(1)
#define SEED_PCONST_INV_PI  UINT32_C(2)
#define SEED_PCONST_LN2     UINT32_C(3)
#define SEED_PCONST_INV_LN2 UINT32_C(4)
#define SEED_PCONST_LN3     UINT32_C(5)
#define SEED_PCONST_INV_LN3 UINT32_C(6)

#define SEED_CMP_UNSIGNED UINT8_C(0x04)
#define SEED_NODE_BOUNDS_PROVED UINT8_C(0x80)

/* Fixed 16-byte SDAG Skeleton node (De Bruijn indexed, alpha-invariant) */
typedef struct {
    uint8_t op;
    uint8_t flags;
    uint16_t slot_idx;
    uint32_t a;
    uint32_t b;
    uint32_t c;
} seed_skel_node_t;

/* Fixed 16-byte SDAG Slot/Constraint record */
typedef struct {
    uint8_t type_kind;
    uint8_t bit_width;
    uint8_t basis_ring;
    uint8_t pad0;
    int16_t scale_exp;
    uint16_t magic_cap;
    uint16_t effect_mask;
    uint16_t pad1;
    uint32_t aux;
} seed_slot_rec_t;

/* Fixed 64-byte SDAG header (matches spec/sdag_format.md) */
typedef struct {
    uint32_t magic;
    uint16_t version;
    uint16_t flags;
    uint32_t skel_count;
    uint32_t slot_count;
    uint32_t sym_bytes;
    uint32_t fn_count;
    uint64_t skel_hash;
    uint64_t slot_hash;
    uint64_t pod_abi_hash;
    uint64_t total_payload_bytes;
    uint32_t checksum_crc32;
    uint32_t reserved;
} seed_sdag_hdr_t;

_Static_assert(sizeof(seed_skel_node_t) == 16U, "seed_skel_node_t must be 16B");
_Static_assert(sizeof(seed_slot_rec_t) == 16U, "seed_slot_rec_t must be 16B");
_Static_assert(sizeof(seed_sdag_hdr_t) == 64U, "seed_sdag_hdr_t must be 64B");

typedef struct {
    uint32_t name_sym;
    uint8_t type_kind;
    uint8_t bit_width;
    uint8_t elem_kind;
    uint8_t elem_width;
    int16_t scale_exp;
    uint16_t align;
    uint32_t array_len;
    uint32_t byte_offset;
    uint32_t byte_size;
    uint32_t line;
    uint32_t type_ref;
    uint8_t is_secret;
    uint8_t is_uniform;
    uint8_t is_lane;
    uint8_t pad;
} seed_field_t;

typedef struct {
    uint32_t name_sym;
    uint8_t is_pub;
    uint8_t is_cell64;
    uint8_t is_alias;
    uint8_t has_inv;
    uint32_t line;
    uint32_t field_count;
    uint32_t byte_size;
    uint32_t max_align;
    uint32_t alias_slot;
    uint32_t where_node;
    uint32_t inv_node;
    uint32_t src_start;
    uint32_t src_end;
    seed_field_t fields[SEED_MAX_FIELDS];
} seed_type_decl_t;

typedef struct {
    uint32_t name_sym;
    uint32_t slot_idx;
    uint32_t type_idx;
    uint8_t is_mut;
    uint8_t is_secret;
    uint8_t is_uniform;
    uint8_t is_lane;
    uint32_t line;
} seed_param_t;

typedef struct {
    uint32_t name_sym;
    uint32_t recv_sym;
    uint8_t is_pub;
    uint8_t is_test;
    uint8_t is_prop;
    uint8_t is_lean_proj;
    uint16_t effect_mask;
    uint16_t magic_cap;
    uint16_t magic_used;
    uint16_t fails_count;
    uint16_t lin_ops;
    uint16_t nl_ops;
    uint16_t betti1;
    uint16_t mu_q16;
    uint8_t phase_class; /* 0=LINEAR_POD, 1=TRANSITIONAL, 2=NONLINEAR_NP */
    uint8_t phase_pad[3];
    uint32_t line;
    uint32_t param_count;
    uint32_t ret_slot;
    uint32_t body_root;
    uint32_t stack_est;
    uint32_t src_start;
    uint32_t src_end;
    uint32_t erase_cap;
    uint32_t erase_used;
    uint16_t clean_ancillas;
    uint16_t dirty_locals;
    uint8_t scale_depth_max;
    uint8_t scale_param_idx;     /* 0xFF if none */
    uint8_t scale_branch_factor; /* static self-call fanout b */
    uint8_t scale_stratified;    /* 1 after Page-Wootters DAG stratification */
    uint32_t holo_leaves;         /* exact b^(L-1) */
    uint32_t holo_internal_nodes; /* exact sum_{i=0}^{L-2} b^i */
    uint64_t abi_hash;
    seed_param_t params[SEED_MAX_PARAMS];
} seed_fn_decl_t;

typedef struct {
    uint16_t code;
    uint16_t reserved;
    uint32_t line;
    char subject[SEED_MAX_IDENT];
    char msg[96];
    char fix[96];
} seed_diag_t;

typedef struct {
    uint32_t from_fn;
    uint32_t to_fn;
} seed_call_edge_t;

/* Whole compiled unit inside a single static/caller-owned Arena (zero heap) */
typedef struct {
    char ns_name[SEED_MAX_IDENT];
    uint32_t skel_count;
    uint32_t slot_count;
    uint32_t sym_bytes;
    uint32_t type_count;
    uint32_t fn_count;
    uint32_t test_count;
    uint32_t import_count;
    char imports[16][96];
    uint32_t diag_count;
    uint32_t edge_count;
    uint32_t basis_cancellations;
    uint32_t scale_folds;
    uint32_t proj_lowerings;
    uint32_t unfold_rank;
    uint8_t is_stratified;
    uint64_t skel_hash;
    uint64_t slot_hash;
    uint64_t pod_abi_hash;

    seed_skel_node_t skel[SEED_MAX_SKEL];
    seed_slot_rec_t slots[SEED_MAX_SLOTS];
    uint8_t syms[SEED_MAX_SYMS];
    seed_type_decl_t types[SEED_MAX_TYPES];
    seed_fn_decl_t fns[SEED_MAX_FNS];
    seed_diag_t diags[SEED_MAX_DIAGS];
    seed_call_edge_t edges[SEED_MAX_EDGES];
} seed_unit_t;

/* Static string writer (zero heap) */
typedef struct {
    char *buf;
    size_t cap;
    size_t len;
    bool overflow;
} seed_buf_t;

/* --- Shared NSW-clean Pure-C17 helpers --- */

static inline uint32_t seed_u32_add(uint32_t a, uint32_t b) { return a + b; }
static inline uint64_t seed_u64_add(uint64_t a, uint64_t b) { return a + b; }

static inline size_t seed_strlen(const char *s) {
    size_t n = 0U;
    if (!s) {
        return 0U;
    }
    while (s[n] != '\0') {
        n++;
    }
    return n;
}

static inline bool seed_streq(const char *a, const char *b) {
    if (!a || !b) {
        return false;
    }
    size_t i = 0U;
    while (a[i] != '\0' && b[i] != '\0') {
        if (a[i] != b[i]) {
            return false;
        }
        i++;
    }
    return a[i] == b[i];
}

static inline void seed_strcpy_s(char *dst, size_t cap, const char *src) {
    if (!dst || cap == 0U) {
        return;
    }
    size_t i = 0U;
    if (src) {
        while (i + 1U < cap && src[i] != '\0') {
            dst[i] = src[i];
            i++;
        }
    }
    dst[i] = '\0';
}

static inline void seed_memcpy_s(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    if (!d || !s) {
        return;
    }
    for (size_t i = 0U; i < n; ++i) {
        d[i] = s[i];
    }
}

static inline void seed_memset_s(void *dst, uint8_t v, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    if (!d) {
        return;
    }
    for (size_t i = 0U; i < n; ++i) {
        d[i] = v;
    }
}

static inline uint64_t seed_fnv1a64(const void *data, size_t n) {
    const uint8_t *p = (const uint8_t *)data;
    uint64_t h = UINT64_C(0xCBF29CE484222325);
    const uint64_t prime = UINT64_C(0x00000100000001B3);
    if (!p) {
        return h;
    }
    for (size_t i = 0U; i < n; ++i) {
        h ^= (uint64_t)p[i];
        h *= prime;
    }
    return h;
}

static inline uint32_t seed_crc32_ieee(const uint8_t *data, size_t n) {
    uint32_t crc = UINT32_C(0xFFFFFFFF);
    if (!data) {
        return UINT32_C(0);
    }
    for (size_t i = 0U; i < n; ++i) {
        crc ^= (uint32_t)data[i];
        for (uint32_t b = 0U; b < 8U; ++b) {
            uint32_t mask = UINT32_C(0) - (crc & UINT32_C(1));
            crc = (crc >> 1U) ^ (UINT32_C(0xEDB88320) & mask);
        }
    }
    return ~crc;
}

static inline uint32_t seed_get_u32_le(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8U) | ((uint32_t)p[2] << 16U) |
           ((uint32_t)p[3] << 24U);
}

static inline uint64_t seed_get_u64_le(const uint8_t *p) {
    return (uint64_t)seed_get_u32_le(p) | ((uint64_t)seed_get_u32_le(p + 4U) << 32U);
}

static inline void seed_put_u16_le(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & UINT16_C(0xFF));
    p[1] = (uint8_t)((v >> 8U) & UINT16_C(0xFF));
}

static inline void seed_put_u32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & UINT32_C(0xFF));
    p[1] = (uint8_t)((v >> 8U) & UINT32_C(0xFF));
    p[2] = (uint8_t)((v >> 16U) & UINT32_C(0xFF));
    p[3] = (uint8_t)((v >> 24U) & UINT32_C(0xFF));
}

static inline void seed_put_u64_le(uint8_t *p, uint64_t v) {
    seed_put_u32_le(p, (uint32_t)(v & UINT64_C(0xFFFFFFFF)));
    seed_put_u32_le(p + 4U, (uint32_t)(v >> 32U));
}

static inline void seed_buf_init(seed_buf_t *b, char *mem, size_t cap) {
    b->buf = mem;
    b->cap = cap;
    b->len = 0U;
    b->overflow = false;
    if (mem && cap > 0U) {
        mem[0] = '\0';
    }
}

static inline void seed_buf_putc(seed_buf_t *b, char ch) {
    if (!b || !b->buf || b->overflow) {
        return;
    }
    if (b->len + 1U >= b->cap) {
        b->overflow = true;
        return;
    }
    b->buf[b->len++] = ch;
    b->buf[b->len] = '\0';
}

static inline void seed_buf_puts(seed_buf_t *b, const char *s) {
    if (!b || !s) {
        return;
    }
    for (size_t i = 0U; s[i] != '\0'; ++i) {
        seed_buf_putc(b, s[i]);
    }
}

static inline void seed_buf_put_u64(seed_buf_t *b, uint64_t v) {
    char tmp[24];
    uint32_t pos = 0U;
    if (v == UINT64_C(0)) {
        seed_buf_putc(b, '0');
        return;
    }
    while (v > UINT64_C(0) && pos < 24U) {
        uint64_t q = 0U;
        uint64_t r = 0U;
        /* Pure-GPR base-10 digit extraction without hardware division */
        uint64_t x = v;
        if (x < UINT64_C(10)) {
            q = UINT64_C(0);
            r = x;
        } else {
            uint64_t rem = UINT64_C(0);
            for (int bit = 63; bit >= 0; --bit) {
                rem = (rem << 1U) | ((x >> (uint32_t)bit) & UINT64_C(1));
                q <<= 1U;
                if (rem >= UINT64_C(10)) {
                    rem -= UINT64_C(10);
                    q |= UINT64_C(1);
                }
            }
            r = rem;
        }
        tmp[pos++] = (char)('0' + (char)r);
        v = q;
    }
    while (pos > 0U) {
        seed_buf_putc(b, tmp[--pos]);
    }
}

static inline void seed_buf_put_i64(seed_buf_t *b, int64_t v) {
    if (v < 0) {
        seed_buf_putc(b, '-');
        uint64_t mag = UINT64_C(0) - (uint64_t)v;
        seed_buf_put_u64(b, mag);
    } else {
        seed_buf_put_u64(b, (uint64_t)v);
    }
}

static inline void seed_buf_put_hex64(seed_buf_t *b, uint64_t v) {
    static const char kHex[17] = "0123456789ABCDEF";
    seed_buf_puts(b, "0x");
    for (int i = 15; i >= 0; --i) {
        uint32_t nib = (uint32_t)((v >> (uint32_t)(i * 4)) & UINT64_C(0xF));
        seed_buf_putc(b, kHex[nib]);
    }
}

/* --- SymTable helpers (Fiber 3: display-only) --- */

static inline void seed_add_diag(seed_unit_t *u, uint16_t code, uint32_t line, const char *subject,
                                 const char *msg, const char *fix) {
    if (!u || u->diag_count >= SEED_MAX_DIAGS) {
        return;
    }
    seed_diag_t *d = &u->diags[u->diag_count++];
    d->code = code;
    d->reserved = 0U;
    d->line = line;
    seed_strcpy_s(d->subject, sizeof(d->subject), subject ? subject : "unit");
    seed_strcpy_s(d->msg, sizeof(d->msg), msg ? msg : "error");
    seed_strcpy_s(d->fix, sizeof(d->fix), fix ? fix : "check spec");
}

static inline void seed_add_diag_once(seed_unit_t *u, uint16_t code, uint32_t line,
                                      const char *subject, const char *msg, const char *fix) {
    if (!u || u->diag_count >= SEED_MAX_DIAGS) {
        return;
    }
    for (uint32_t i = 0U; i < u->diag_count; ++i) {
        if (u->diags[i].code == code && seed_streq(u->diags[i].msg, msg ? msg : "error")) {
            return;
        }
    }
    seed_add_diag(u, code, line, subject, msg, fix);
}

static inline uint32_t seed_sym_intern(seed_unit_t *u, const char *s) {
    if (!u || !s) {
        return UINT32_C(0);
    }
    size_t slen = seed_strlen(s);
    if (slen > 250U) {
        slen = 250U;
    }
    uint32_t pos = 0U;
    while (pos + 2U <= u->sym_bytes) {
        uint16_t len = (uint16_t)((uint32_t)u->syms[pos] | ((uint32_t)u->syms[pos + 1U] << 8U));
        if (pos + 2U + (uint32_t)len > u->sym_bytes) {
            break;
        }
        if ((size_t)len == slen) {
            bool eq = true;
            for (size_t i = 0U; i < slen; ++i) {
                if ((char)u->syms[pos + 2U + (uint32_t)i] != s[i]) {
                    eq = false;
                    break;
                }
            }
            if (eq) {
                return pos;
            }
        }
        pos += 2U + (uint32_t)len;
    }
    uint32_t out = u->sym_bytes;
    if (out + 2U + (uint32_t)slen + 1U > SEED_MAX_SYMS) {
        seed_add_diag_once(u, 603U, 0U, "cap", "sym cap exceeded", "split module");
        return UINT32_C(0);
    }
    seed_put_u16_le(&u->syms[out], (uint16_t)slen);
    for (size_t i = 0U; i < slen; ++i) {
        u->syms[out + 2U + (uint32_t)i] = (uint8_t)s[i];
    }
    u->sym_bytes = out + 2U + (uint32_t)slen;
    return out;
}

static inline void seed_sym_read(const seed_unit_t *u, uint32_t sym_off, char *dst, size_t cap) {
    if (!dst || cap == 0U) {
        return;
    }
    dst[0] = '\0';
    if (!u || sym_off + 2U > u->sym_bytes) {
        return;
    }
    uint16_t len = (uint16_t)((uint32_t)u->syms[sym_off] | ((uint32_t)u->syms[sym_off + 1U] << 8U));
    if (sym_off + 2U + (uint32_t)len > u->sym_bytes) {
        return;
    }
    size_t n = (size_t)len;
    if (n + 1U > cap) {
        n = cap - 1U;
    }
    for (size_t i = 0U; i < n; ++i) {
        dst[i] = (char)u->syms[sym_off + 2U + (uint32_t)i];
    }
    dst[n] = '\0';
}

static inline uint32_t seed_add_slot(seed_unit_t *u, uint8_t ty, uint8_t bw, int16_t scale_exp,
                                     uint8_t basis_ring, uint16_t eff, uint16_t magic_cap,
                                     uint32_t aux) {
    if (!u) {
        return UINT32_C(0);
    }
    if (u->slot_count >= SEED_MAX_SLOTS) {
        seed_add_diag_once(u, 603U, 0U, "cap", "slot cap exceeded", "split module");
        return UINT32_C(0);
    }
    uint32_t idx = u->slot_count++;
    seed_slot_rec_t *s = &u->slots[idx];
    s->type_kind = ty;
    s->bit_width = bw;
    s->basis_ring = basis_ring;
    s->pad0 = 0U;
    s->scale_exp = scale_exp;
    s->magic_cap = magic_cap;
    s->effect_mask = eff;
    s->pad1 = 0U;
    s->aux = aux;
    return idx;
}

static inline uint32_t seed_add_skel(seed_unit_t *u, uint8_t op, uint8_t flags, uint16_t slot_idx,
                                     uint32_t a, uint32_t b, uint32_t c) {
    if (!u) {
        return UINT32_C(0);
    }
    if (u->skel_count >= SEED_MAX_SKEL) {
        seed_add_diag_once(u, 603U, 0U, "cap", "skel cap exceeded", "split module");
        return UINT32_C(0);
    }
    uint32_t idx = u->skel_count++;
    seed_skel_node_t *n = &u->skel[idx];
    n->op = op;
    n->flags = flags;
    n->slot_idx = slot_idx;
    n->a = a;
    n->b = b;
    n->c = c;
    return idx;
}

static inline uint8_t seed_type_size_bytes(uint8_t ty, uint8_t bw) {
    if (ty == (uint8_t)SEED_TY_BOOL) {
        return 1U;
    }
    if (ty == (uint8_t)SEED_TY_INTERVAL64 || ty == (uint8_t)SEED_TY_PROJECTIVE ||
        ty == (uint8_t)SEED_TY_R4) {
        return 16U;
    }
    if (bw == 8U) {
        return 1U;
    }
    if (bw == 16U) {
        return 2U;
    }
    if (bw == 32U) {
        return 4U;
    }
    if (bw == 64U) {
        return 8U;
    }
    if (bw == 128U) {
        return 16U;
    }
    return 8U;
}

static inline uint32_t seed_fwht_half_shift(const seed_unit_t *u, uint32_t arg_node) {
    if (!u || arg_node == 0U || arg_node >= u->skel_count ||
        u->skel[arg_node].op != (uint8_t)SEED_OP_CONST) {
        return 0U;
    }
    uint64_t nv = (uint64_t)u->skel[arg_node].a | ((uint64_t)u->skel[arg_node].b << 32U);
    if (nv < UINT64_C(4) || (nv & (nv - UINT64_C(1))) != UINT64_C(0)) {
        return 0U;
    }
    uint32_t l2 = 0U;
    uint64_t t = nv;
    while (t > UINT64_C(1)) {
        t >>= 1U;
        l2++;
    }
    return ((l2 & 1U) == 0U) ? (l2 >> 1U) : 0U;
}

static inline uint32_t seed_period_pack(int32_t epi, int32_t el2, int32_t el3) {
    uint32_t b0 = (uint32_t)(uint8_t)((uint32_t)epi & 0xFFU);
    uint32_t b1 = (uint32_t)(uint8_t)((uint32_t)el2 & 0xFFU);
    uint32_t b2 = (uint32_t)(uint8_t)((uint32_t)el3 & 0xFFU);
    return b0 | (b1 << 8U) | (b2 << 16U);
}

static inline uint32_t seed_period_add_exp(uint32_t p1, uint32_t p2) {
    int32_t a0 = (int32_t)(int8_t)(p1 & 0xFFU);
    int32_t a1 = (int32_t)(int8_t)((p1 >> 8U) & 0xFFU);
    int32_t a2 = (int32_t)(int8_t)((p1 >> 16U) & 0xFFU);
    int32_t b0 = (int32_t)(int8_t)(p2 & 0xFFU);
    int32_t b1 = (int32_t)(int8_t)((p2 >> 8U) & 0xFFU);
    int32_t b2 = (int32_t)(int8_t)((p2 >> 16U) & 0xFFU);
    return seed_period_pack(
        (int32_t)((uint32_t)a0 + (uint32_t)b0),
        (int32_t)((uint32_t)a1 + (uint32_t)b1),
        (int32_t)((uint32_t)a2 + (uint32_t)b2));
}

static inline uint32_t seed_period_collapse_id(uint32_t p) {
    int32_t e0 = (int32_t)(int8_t)(p & 0xFFU);
    int32_t e1 = (int32_t)(int8_t)((p >> 8U) & 0xFFU);
    int32_t e2 = (int32_t)(int8_t)((p >> 16U) & 0xFFU);
    if (e0 == 1 && e1 == 0 && e2 == 0) return SEED_PCONST_PI;
    if (e0 == -1 && e1 == 0 && e2 == 0) return SEED_PCONST_INV_PI;
    if (e0 == 0 && e1 == 1 && e2 == 0) return SEED_PCONST_LN2;
    if (e0 == 0 && e1 == -1 && e2 == 0) return SEED_PCONST_INV_LN2;
    if (e0 == 0 && e1 == 0 && e2 == 1) return SEED_PCONST_LN3;
    if (e0 == 0 && e1 == 0 && e2 == -1) return SEED_PCONST_INV_LN3;
    return SEED_PCONST_NONE;
}

static inline uint64_t seed_period_q48_const(uint32_t cid) {
    switch (cid) {
    case SEED_PCONST_PI:      return UINT64_C(884279719003555);
    case SEED_PCONST_INV_PI:  return UINT64_C(89596272464617);
    case SEED_PCONST_LN2:     return UINT64_C(195103586505022);
    case SEED_PCONST_INV_LN2: return UINT64_C(406082534300371);
    case SEED_PCONST_LN3:     return UINT64_C(309231317315726);
    case SEED_PCONST_INV_LN3: return UINT64_C(256209117762537);
    default:                  return UINT64_C(281474976710656);
    }
}

static inline uint64_t seed_gauge_q48_const(uint32_t gid, int16_t scale_exp) {
    uint64_t base = UINT64_C(0);
    if (gid == SEED_GAUGE_EULER_GAMMA) {
        base = UINT64_C(162471514998253); /* gamma * 2^48 */
    } else if (gid == SEED_GAUGE_LOG2PI) {
        base = UINT64_C(517316404464649); /* ln(2*pi) * 2^48 */
    }
    int32_t diff = (int32_t)scale_exp - (-48);
    if (diff > 0) {
        uint32_t rs = (uint32_t)diff;
        return (rs >= 64U) ? UINT64_C(0) : (base >> rs);
    }
    if (diff < 0) {
        uint32_t ls = (uint32_t)(-diff);
        return (ls >= 14U) ? (base << 13U) : (base << ls);
    }
    return base;
}

/* Function declarations across compiler translation units */
bool seed_parse_source(seed_unit_t *u, const char *src, size_t src_len);
bool seed_parse_file_with_imports(seed_unit_t *u, const char *path);
bool seed_lens_emit_type_decl(const seed_unit_t *u, uint32_t ti, seed_buf_t *out);
bool seed_lens_emit_fn_decl(const seed_unit_t *u, uint32_t fi, seed_buf_t *out);
bool seed_lens_emit_seed(const seed_unit_t *u, seed_buf_t *out);

void seed_sdag_compute_hashes(seed_unit_t *u);
size_t seed_sdag_encode_row(const seed_unit_t *u, uint8_t *dst, size_t cap, bool include_sym);
bool seed_sdag_decode_row(const uint8_t *src, size_t len, seed_unit_t *out);
size_t seed_sdag_encode_col(const seed_unit_t *u, uint8_t *dst, size_t cap, bool include_sym);
bool seed_sdag_decode_col(const uint8_t *src, size_t len, seed_unit_t *out);
size_t seed_sdag_encode_col_full(const seed_unit_t *u, uint8_t *dst, size_t cap, bool include_sym,
                                 bool include_decls);
bool seed_sdag_decode_col_full(const uint8_t *src, size_t len, seed_unit_t *out);

typedef struct {
    uint32_t total_accesses;
    uint32_t proved_accesses;
    uint32_t unproved_accesses;
    uint32_t oob_errors;
} seed_bounds_stats_t;

bool seed_air_check_and_erase(seed_unit_t *u);
bool seed_air_verify_bounds(seed_unit_t *u, bool strict_bounds, seed_bounds_stats_t *out_stats);
bool seed_air_stratify_scale(seed_unit_t *u);

int seed_smt_prove_uncomputes(const seed_unit_t *u, uint32_t *proved_out, uint32_t *failed_out,
                              seed_buf_t *diag_out);
int seed_thermo_cli_main(uint32_t argc, char **argv);
int seed_holo_cli_main(uint32_t argc, char **argv);
bool seed_thermo_to_buf(const char *path, bool prove_smt, bool strict, seed_buf_t *out,
                        bool *ok_out);
bool seed_holo_to_buf(const char *path, bool strict, seed_buf_t *out, bool *ok_out);

void seed_diag_format_agent(const seed_unit_t *u, seed_buf_t *out);
bool seed_fix_safe_source(const char *src, size_t src_len, seed_unit_t *tmp_u, seed_buf_t *out);
void seed_catalog_compact(const seed_unit_t *u, seed_buf_t *out);

bool seed_emit_c17(const seed_unit_t *u, seed_buf_t *out, bool include_pod_abi);
bool seed_emit_c17_ex(const seed_unit_t *u, seed_buf_t *out, bool include_pod_abi,
                      bool ring0_strict);
bool seed_emit_c17_test_runner(const seed_unit_t *u, seed_buf_t *out);
bool seed_emit_pod_js(const seed_unit_t *u, seed_buf_t *out);
bool seed_emit_lean_spec(const seed_unit_t *u, seed_buf_t *out);
bool seed_emit_lean_spec_ex(const seed_unit_t *u, seed_buf_t *out, bool emit_eval_main);
size_t seed_emit_wasm(const seed_unit_t *u, uint8_t *out, size_t cap);
size_t seed_emit_wasm_ex(const seed_unit_t *u, uint8_t *out, size_t cap, uint32_t req_pages);
bool seed_emit_ts(const seed_unit_t *u, seed_buf_t *out, uint32_t wasm_pages);

/* --- Seed v0.3 SDAG-V Semantic Version Control Structures (Zero-Heap) --- */
#define SEED_SDAT_MAGIC UINT32_C(0x54414453) /* "SDAT" LE */
#define SEED_SDNS_MAGIC UINT32_C(0x534E4453) /* "SDNS" LE */
#define SEED_SDOP_MAGIC UINT32_C(0x504F4453) /* "SDOP" LE */
#define SEED_SDTB_MAGIC UINT32_C(0x42544453) /* "SDTB" LE */
#define SEED_SDMF_MAGIC UINT32_C(0x464D4453) /* "SDMF" LE */
#define SEED_VCS_MAX_ENTRIES 256U
#define SEED_VCS_MAX_NS      32U
#define SEED_VCS_MAX_LINKS   64U

#define SEED_VCS_KIND_FN     1U
#define SEED_VCS_KIND_TYPE   2U
#define SEED_VCS_KIND_CELL64 3U

#define SEED_VCS_OP_INIT   1U
#define SEED_VCS_OP_SNAP   2U
#define SEED_VCS_OP_MERGE  3U
#define SEED_VCS_OP_PIN    4U
#define SEED_VCS_OP_UNDO   5U
#define SEED_VCS_OP_REFUTE 6U

#define SEED_RCPT_CHECK UINT32_C(1U << 0)
#define SEED_RCPT_BUG   UINT32_C(1U << 1)
#define SEED_RCPT_ASM   UINT32_C(1U << 2)
#define SEED_RCPT_CT    UINT32_C(1U << 3)
#define SEED_RCPT_WASM  UINT32_C(1U << 4)
#define SEED_RCPT_LEAN  UINT32_C(1U << 5)
#define SEED_RCPT_TEST  UINT32_C(1U << 6)

typedef struct {
    uint64_t hi;
    uint64_t lo;
} seed_hash128_t;

typedef struct {
    uint32_t magic;
    uint16_t version;
    uint8_t kind;
    uint8_t flags;
    seed_hash128_t atom_id;
    uint64_t skel_hash;
    uint64_t slot_hash;
    uint64_t abi_hash;
    uint16_t magic_used;
    uint16_t magic_cap;
    uint16_t effect_mask;
    uint16_t reserved0;
    uint32_t sdgc_bytes;
    uint32_t src_bytes;
    uint32_t name_len;
    uint32_t crc32;
    uint64_t reserved1;
} seed_vcs_atom_hdr_t;

typedef struct {
    char name[32];
    uint8_t kind;
    uint8_t kan_pin;
    uint8_t conflict_cnt;
    uint8_t pad0;
    uint16_t magic_used;
    uint16_t pad1;
    uint32_t sdgc_bytes;
    uint32_t reserved0;
    seed_hash128_t atom_id;
    seed_hash128_t alt_atom_id;
    uint64_t skel_hash;
    uint64_t abi_hash;
} seed_vcs_ns_entry_t;

typedef struct {
    uint32_t magic;
    uint16_t version;
    uint16_t op_kind;
    seed_hash128_t op_id;
    seed_hash128_t parent0;
    seed_hash128_t parent1;
    seed_hash128_t ns_hash;
    uint32_t receipt_mask;
    uint32_t seq;
    char agent_id[24];
    char change_id[24];
    char ns_name[24];
    uint32_t conflict_cnt;
    uint32_t crc32;
} seed_vcs_op_t;

typedef struct {
    uint64_t sym_hash;
    uint64_t bad_skel_hash;
    uint32_t fail_code;
    uint32_t op_seq;
    uint64_t reserved;
} seed_vcs_tombstone_t;

_Static_assert(sizeof(seed_hash128_t) == 16U, "seed_hash128_t must be 16B");
_Static_assert(sizeof(seed_vcs_atom_hdr_t) == 80U, "seed_vcs_atom_hdr_t must be 80B");
_Static_assert(sizeof(seed_vcs_ns_entry_t) == 96U, "seed_vcs_ns_entry_t must be 96B");
_Static_assert(sizeof(seed_vcs_op_t) == 160U, "seed_vcs_op_t must be 160B");
_Static_assert(sizeof(seed_vcs_tombstone_t) == 32U, "seed_vcs_tombstone_t must be 32B");

typedef struct {
    char ns_name[24];
    seed_hash128_t ns_hash;
    seed_hash128_t op_id;
    uint64_t abi_hash;
} seed_vcs_mf_ns_t;

typedef struct {
    char caller_ns[24];
    char callee_ns[24];
    uint64_t pinned_abi;
    uint32_t flags;
    uint32_t reserved;
} seed_vcs_mf_link_t;

_Static_assert(sizeof(seed_vcs_mf_ns_t) == 64U, "seed_vcs_mf_ns_t must be 64B");
_Static_assert(sizeof(seed_vcs_mf_link_t) == 64U, "seed_vcs_mf_link_t must be 64B");

int seed_vcs_cli_main(uint32_t argc, char **argv);
bool seed_emit_wgsl(const seed_unit_t *u, seed_buf_t *out);
int seed_mdl_cli_main(uint32_t argc, char **argv);
int seed_audit_lean_cli_main(uint32_t argc, char **argv);
int seed_fmt_cli_main(uint32_t argc, char **argv);
int seed_test_cli_main(uint32_t argc, char **argv);
int seed_run_cli_main(uint32_t argc, char **argv);
int seed_pkg_cli_main(uint32_t argc, char **argv);
int seed_mcp_cli_main(uint32_t argc, char **argv);
int seed_lsp_cli_main(uint32_t argc, char **argv);
bool seed_phase_format_to_buf(const seed_unit_t *u, const char *path, uint32_t max_betti1,
                              bool strict_phase, seed_buf_t *out, uint32_t *out_violations);
int seed_phase_cli_main(uint32_t argc, char **argv);

/* v2.0 Proof-Carrying Synthesizer (seed synth) & Zero-Heap SDAG E-Graph (seed opt) */
typedef struct {
    uint32_t classes;
    uint32_t nodes;
    uint32_t rewrites;
    uint32_t sdgc_before;
    uint32_t sdgc_after;
    uint32_t nl_before;
    uint32_t nl_after;
    uint8_t abi_preserved;
    uint8_t pad[3];
} seed_egraph_stats_t;

int seed_synth_cli_main(uint32_t argc, char **argv);
bool seed_egraph_optimize(seed_unit_t *u, uint32_t fuel, seed_buf_t *lean_cert_out,
                          seed_egraph_stats_t *stats_out);
int seed_opt_cli_main(uint32_t argc, char **argv);

/* v2.2 Zero-Heap SMT-LIB2 (QF_BV) Universal Prover & Translation Validation */
bool seed_smt_verify_egraph_equiv(const seed_unit_t *orig_u, const seed_unit_t *opt_u,
                                  uint32_t *out_proved, uint32_t *out_skipped,
                                  uint32_t *out_refuted);
bool seed_smt_verify_wasm_equiv(const seed_unit_t *u, uint32_t *out_proved,
                                uint32_t *out_skipped, uint32_t *out_refuted);
int seed_prove_cli_main(uint32_t argc, char **argv);
int seed_verify_tv_cli_main(uint32_t argc, char **argv);

/* Zero-clang built-in SDAG interpreter for sub-3ms `seed test` / `seed run` */
bool seed_interp_test_unit(const seed_unit_t *u, int *out_exit);
bool seed_interp_run_fn(const seed_unit_t *u, uint32_t fn_idx, const uint64_t *args,
                        uint32_t argc, int *out_exit);
bool seed_interp_eval_prop(const seed_unit_t *u, uint32_t fn_idx, const uint64_t *args,
                           uint32_t argc, bool *out_passed);
bool seed_interp_eval_fn_scalar(const seed_unit_t *u, uint32_t fn_idx, const uint64_t *args,
                                uint32_t argc, uint64_t *out_val);

/* v3.1 Native Zero-Heap CEGAR Engine (`seed cegar`) */
typedef struct {
    int32_t status; /* 0 = PROVED (unsat), 1 = REFUTED (sat), 2 = UNKNOWN/SKIP */
    uint32_t param_count;
    uint64_t cx_vals[SEED_MAX_PARAMS];
    uint32_t asserts_checked;
} seed_smt_prop_res_t;

typedef enum {
    SEED_CG_NEQ_CONST = 0,   /* p0 != imm */
    SEED_CG_GT_CONST,        /* p0 > imm  (signed if is_signed) */
    SEED_CG_GE_CONST,        /* p0 >= imm (signed if is_signed) */
    SEED_CG_LT_CONST,        /* p0 < imm  (signed if is_signed) */
    SEED_CG_LE_CONST,        /* p0 <= imm (signed if is_signed) */
    SEED_CG_LE_PARAM,        /* p0 <= p1  (signed if is_signed) */
    SEED_CG_LT_PARAM,        /* p0 < p1   (signed if is_signed) */
    SEED_CG_MASK_ZERO,       /* (p0 & imm) == 0 */
    SEED_CG_ADD_LE_CONST     /* (p0 + p1) <= imm (unsigned, no wrap) */
} seed_cegar_op_t;

typedef struct {
    uint8_t op;
    uint8_t p0;
    uint8_t p1;
    uint8_t is_signed;
    uint32_t mdl_cost;
    uint64_t imm;
} seed_cegar_atom_t;

int32_t seed_smt_prove_prop_guarded(const seed_unit_t *u, uint32_t fn_idx,
                                    const seed_cegar_atom_t *guards, uint32_t guard_cnt,
                                    seed_smt_prop_res_t *out_res);
bool seed_smt_guard_is_sat(const seed_unit_t *u, uint32_t fn_idx,
                           const seed_cegar_atom_t *guards, uint32_t guard_cnt);
bool seed_audit_lean_check(const char *path, const char *chal_path, uint64_t max_bloat,
                           seed_buf_t *diag_out, uint32_t *out_violations,
                           uint64_t *out_theorems);
bool seed_synth_run_cegar(const char *in_path, const char *out_path, const char *cert_path,
                          uint32_t *out_kernels, uint32_t *out_probes, uint32_t *out_refines,
                          seed_buf_t *log_out);
int seed_cegar_guard_to_buf(const char *in_path, const char *prop_name, uint32_t max_rounds,
                            const char *out_path, const char *cert_path, seed_buf_t *log_out);
int seed_cegar_lean_to_buf(const char *chal_path, const char *cand_path, const char *seed_path,
                           uint64_t max_bloat, seed_buf_t *log_out);
int seed_cegar_cli_main(uint32_t argc, char **argv);

/* v4.0 Five-Pillar Entrypoints */
int seed_evidence_cli_main(uint32_t argc, char **argv);
int seed_causal_cli_main(uint32_t argc, char **argv);
int seed_rev_cli_main(uint32_t argc, char **argv);
int seed_project_cli_main(uint32_t argc, char **argv);
int seed_basis_cli_main(uint32_t argc, char **argv);

/* v5.0 Native AArch64 Backend, Signed Standalone Exec & Self-Verifier */
size_t seed_emit_arm64_obj(const seed_unit_t *u, uint8_t *out, size_t cap);
size_t seed_emit_arm64_exec(const seed_unit_t *u, const char *entry_name,
                            uint8_t *out, size_t cap);
bool seed_arm64_jit_test_unit(const seed_unit_t *u, int *out_exit);
bool seed_arm64_jit_run_fn(const seed_unit_t *u, uint32_t fn_idx, const uint64_t *args,
                           uint32_t argc, int *out_exit);
int seed_emit_arm64_cli_main(uint32_t argc, char **argv);
bool seed_audit_wasm_buf(const uint8_t *buf, size_t len, bool ring0, bool no_path_leaks,
                         uint32_t *out_imports, uint32_t *out_bad_ops, uint32_t *out_leaks);
int seed_audit_bin_cli_main(uint32_t argc, char **argv);
bool seed_smt_verify_arm64_equiv(const seed_unit_t *u, uint32_t *out_proved,
                                 uint32_t *out_skipped, uint32_t *out_refuted);

/* v5.0 Shared MDL & Emitter Helpers (eliminates cross-file clones) */
uint64_t seed_mdl_kt_bits(const seed_unit_t *u);
uint64_t seed_mdl_motif_hash(const seed_unit_t *u, uint32_t i);

static inline uint32_t seed_fn_ret_struct_idx(const seed_unit_t *u, const seed_fn_decl_t *fn) {
    if (!u || !fn || fn->is_test || fn->is_prop || fn->ret_slot >= u->slot_count) {
        return UINT32_C(0xFFFFFFFF);
    }
    const seed_slot_rec_t *s = &u->slots[fn->ret_slot];
    if ((s->type_kind == (uint8_t)SEED_TY_STRUCT || s->type_kind == (uint8_t)SEED_TY_CELL64) &&
        s->aux < u->type_count && !u->types[s->aux].is_alias) {
        return s->aux;
    }
    return UINT32_C(0xFFFFFFFF);
}

#endif /* SEED_COMMON_H */
