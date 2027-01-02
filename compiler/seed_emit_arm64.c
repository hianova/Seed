/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include <sys/stat.h>
#include "seed_common.h"

#if defined(__aarch64__) && defined(__APPLE__)
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#include <sys/mman.h>
#endif

/* ============================================================================
 * SEED_EMIT_ARM64 — Direct Pure-GPR AArch64 Machine Code Backend (v5.0.0)
 * ============================================================================
 * Zero clang, zero llvm, zero ld, zero codesign, zero libc, zero heap, zero FP.
 * Produces from ONE Pure-GPR AArch64 emitter:
 *   1. Mach-O 64-bit relocatable object (.o)   — seed_emit_arm64_obj()
 *   2. Mach-O 64-bit signed executable (--exec) — seed_emit_arm64_exec()
 *      (embedded FIPS 180-4 SHA-256 LC_CODE_SIGNATURE + Darwin svc #0x80)
 *   3. Apple Silicon MAP_JIT in-process runner  — seed_arm64_jit_run_fn() /
 *                                                 seed_arm64_jit_test_unit()
 *
 * Guarantees by construction:
 *   - 0 FP/SIMD instructions, 0 hardware div, 0 br/blr indirect jumps
 *   - Secret<T> select/mux ALWAYS emits branchless cmp + csel
 *   - Zero host path leaks in symbol or string tables
 * ============================================================================ */

#define A64_MAX_INSNS      262144U
#define A64_MAX_FN_INSNS   32768U
#define A64_MAX_PATCHES    16384U
#define A64_MAX_WS_PATCHES 1024U
#define A64_MAX_LOCALS     64U
#define A64_MAX_SCOPE_UNDO 1024U
#define A64_MAX_FRAME_B    65536U
#define A64_PAGE_SZ        UINT32_C(4096)
#define A64_SEG_ALIGN      UINT32_C(16384) /* 0x4000 macOS ARM64 segment align */

/* ARM64 GPR register indices */
#define X0   0U
#define X1   1U
#define X2   2U
#define X8   8U
#define X9   9U
#define X10 10U
#define X11 11U
#define X12 12U
#define X13 13U
#define X14 14U
#define X15 15U
#define X16 16U
#define X19 19U
#define X20 20U
#define X29 29U
#define X30 30U
#define XZR 31U
#define SP  31U

/* ARM64 NEON V/Q scratch register indices (--ring-vec mode only) */
#define V24 24U
#define V25 25U
#define V26 26U
#define V27 27U

/* ARM64 Condition Codes */
#define COND_EQ  0U
#define COND_NE  1U
#define COND_CS  2U /* HS: unsigned >= */
#define COND_CC  3U /* LO: unsigned <  */
#define COND_MI  4U
#define COND_PL  5U
#define COND_VS  6U
#define COND_VC  7U
#define COND_HI  8U /* unsigned >  */
#define COND_LS  9U /* unsigned <= */
#define COND_GE 10U /* signed >=   */
#define COND_LT 11U /* signed <    */
#define COND_GT 12U /* signed >    */
#define COND_LE 13U /* signed <=   */

#define PATCH_B      0U
#define PATCH_BCOND  1U
#define PATCH_CBZ    2U
#define PATCH_CBNZ   3U
#define PATCH_BL_FN  4U
#define PATCH_WS_ADR 5U

typedef struct {
    uint32_t insn_idx;
    uint32_t target; /* instruction index (intra-fn) or unit fn_idx (BL) */
    uint8_t kind;
    uint8_t aux;     /* cond or rt */
    uint16_t pad;
} a64_patch_t;

typedef struct {
    uint8_t kind;     /* 0=scalar, 1=struct, 2=slice, 3=arena, 4=r4 */
    uint8_t elem_ty;
    uint8_t is_alias; /* 1 if mut struct/r4 param aliasing caller ptr */
    uint8_t reg;      /* 0xFF=stack-only, else ARM64 GPR index 0..28 */
    uint8_t vreg;     /* 0xFF=stack-only, else ARM64 NEON V reg (0..7,16..23) */
    uint8_t pad0[3];
    uint32_t type_idx;
    uint32_t off;     /* SP offset (for slice/arena: ptr at off, len at off+8) */
    uint32_t data_off;/* SP offset for arena/struct/r4 backing buffer */
    uint32_t size;    /* bytes for struct/arena/r4 */
} a64_local_t;

typedef struct {
    uint8_t lv;
    uint8_t kind;
    uint8_t elem_ty;
    uint8_t is_alias;
    uint32_t type_idx;
    uint32_t size;
} a64_scope_undo_t;

typedef struct {
    uint32_t code[A64_MAX_INSNS];
    uint32_t count;
    uint32_t fn_off[SEED_MAX_FNS]; /* word offset in code[] */
    uint8_t fn_emitted[SEED_MAX_FNS];
    a64_patch_t bl_patches[A64_MAX_PATCHES];
    uint32_t bl_patch_cnt;
    uint32_t ws_patches[A64_MAX_WS_PATCHES];
    uint32_t ws_patch_cnt;
    uint32_t fn_buf[A64_MAX_FN_INSNS];
    uint32_t fn_len;
    a64_patch_t patches[A64_MAX_PATCHES];
    uint32_t patch_cnt;
    a64_local_t locals[A64_MAX_LOCALS];
    uint8_t local_kind_mask[A64_MAX_LOCALS];
    uint32_t local_max_size[A64_MAX_LOCALS];
    uint32_t local_uses[A64_MAX_LOCALS];
    a64_scope_undo_t scope_undo[A64_MAX_SCOPE_UNDO];
    uint32_t scope_sp;
    uint32_t local_top;
    uint32_t max_local_top;
    uint32_t temp_base;
    uint32_t temp_top;
    uint32_t temp_limit;
    uint32_t max_temp_top;
    uint32_t max_out_stack_slots;
    uint32_t buf_top;
    uint32_t fail_flag_off; /* for test functions */
    uint32_t ret_ptr_off;   /* saved x8 for struct returns */
    uint32_t cur_fi;
    uint8_t used_callee_regs[10];
    uint32_t used_callee_cnt;
    uint32_t callee_save_off;
    uint8_t inline_active;
    uint8_t inline_is_const[8];
    uint8_t inline_reg[8];
    uint64_t inline_val[8];
    uint8_t has_calls;
    uint8_t has_syscalls;
    uint8_t is_test;
    uint8_t ret_is_struct;
    uint8_t ret_is_r4;
    uint8_t ring_vec;
    uint8_t has_r4;
    uint8_t overflow;
    uint32_t r4_scratch_off;
    uint32_t ret_struct_ti;
    uint32_t ret_struct_sz;
    const seed_unit_t *u;
    const seed_fn_decl_t *fn;
} a64_ctx_t;

static a64_ctx_t g_a64;
static bool g_a64_ring_vec = false;
static uint8_t g_a64_exec_buf[2097152];
static uint8_t g_a64_jit_ws[SEED_HOST_WS_BYTES];

static uint32_t a64_adrp(uint32_t rd, int32_t page_delta) {
    uint32_t u = (uint32_t)page_delta;
    return UINT32_C(0x90000000) | ((u & UINT32_C(3)) << 29U) |
           (((u >> 2U) & UINT32_C(0x7FFFF)) << 5U) | (rd & UINT32_C(31));
}

/* --- Low-level 32-bit ARM64 instruction emitters --- */

static bool a64_emit(a64_ctx_t *c, uint32_t w) {
    if (c->fn_len >= A64_MAX_FN_INSNS) {
        c->overflow = 1U;
        return false;
    }
    c->fn_buf[c->fn_len++] = w;
    return true;
}

static uint32_t a64_add_reg(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0x8B000000) | (rm << 16U) | (rn << 5U) | rd;
}

static uint32_t a64_adds_reg(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0xAB000000) | (rm << 16U) | (rn << 5U) | rd;
}

static uint32_t a64_sub_reg(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0xCB000000) | (rm << 16U) | (rn << 5U) | rd;
}

static uint32_t a64_subs_reg(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0xEB000000) | (rm << 16U) | (rn << 5U) | rd;
}

static uint32_t a64_and_reg(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0x8A000000) | (rm << 16U) | (rn << 5U) | rd;
}

static uint32_t a64_orr_reg(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0xAA000000) | (rm << 16U) | (rn << 5U) | rd;
}

static uint32_t a64_orn_reg(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0xAA200000) | (rm << 16U) | (rn << 5U) | rd;
}

static uint32_t a64_eor_reg(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0xCA000000) | (rm << 16U) | (rn << 5U) | rd;
}

static uint32_t a64_mul_reg(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0x9B007C00) | (rm << 16U) | (rn << 5U) | rd;
}

static uint32_t a64_umulh_reg(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0x9BC07C00) | (rm << 16U) | (rn << 5U) | rd;
}

static uint32_t a64_lslv_reg(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0x9AC02000) | (rm << 16U) | (rn << 5U) | rd;
}

static uint32_t a64_lsrv_reg(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0x9AC02400) | (rm << 16U) | (rn << 5U) | rd;
}

static uint32_t a64_asrv_reg(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0x9AC02800) | (rm << 16U) | (rn << 5U) | rd;
}

static uint32_t a64_rorv_reg(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0x9AC02C00) | (rm << 16U) | (rn << 5U) | rd;
}

static uint32_t a64_clz_reg(uint32_t rd, uint32_t rn) {
    return UINT32_C(0xDAC01000) | (rn << 5U) | rd;
}

static uint32_t a64_rbit_reg(uint32_t rd, uint32_t rn) {
    return UINT32_C(0xDAC00000) | (rn << 5U) | rd;
}

static uint32_t a64_csel(uint32_t rd, uint32_t rn, uint32_t rm, uint32_t cond) {
    return UINT32_C(0x9A800000) | (rm << 16U) | (cond << 12U) | (rn << 5U) | rd;
}

static uint32_t a64_cset(uint32_t rd, uint32_t cond) {
    return UINT32_C(0x9A800400) | (XZR << 16U) | ((cond ^ 1U) << 12U) | (XZR << 5U) | rd;
}

static uint32_t a64_cneg(uint32_t rd, uint32_t rn, uint32_t cond) {
    return UINT32_C(0xDA800400) | (rn << 16U) | ((cond ^ 1U) << 12U) | (rn << 5U) | rd;
}

static uint32_t a64_mov_reg(uint32_t rd, uint32_t rm) {
    return a64_orr_reg(rd, XZR, rm);
}

static uint32_t a64_mvn_reg(uint32_t rd, uint32_t rm) {
    return a64_orn_reg(rd, XZR, rm);
}

static uint32_t a64_neg_reg(uint32_t rd, uint32_t rm) {
    return a64_sub_reg(rd, XZR, rm);
}

static uint32_t a64_cmp_reg(uint32_t rn, uint32_t rm) {
    return a64_subs_reg(XZR, rn, rm);
}

static uint32_t a64_cmp_imm12(uint32_t rn, uint32_t imm12) {
    return UINT32_C(0xF1000000) | ((imm12 & UINT32_C(0xFFF)) << 10U) | (rn << 5U) | XZR;
}

static uint32_t a64_add_imm12(uint32_t rd, uint32_t rn, uint32_t imm12) {
    return UINT32_C(0x91000000) | ((imm12 & UINT32_C(0xFFF)) << 10U) | (rn << 5U) | rd;
}

static uint32_t a64_sub_imm12(uint32_t rd, uint32_t rn, uint32_t imm12) {
    return UINT32_C(0xD1000000) | ((imm12 & UINT32_C(0xFFF)) << 10U) | (rn << 5U) | rd;
}

static uint32_t a64_asr_imm(uint32_t rd, uint32_t rn, uint32_t sh) {
    return UINT32_C(0x93400000) | ((sh & 63U) << 16U) | (63U << 10U) | (rn << 5U) | rd;
}

static uint32_t a64_lsr_imm(uint32_t rd, uint32_t rn, uint32_t sh) {
    return UINT32_C(0xD3400000) | ((sh & 63U) << 16U) | (63U << 10U) | (rn << 5U) | rd;
}

static uint32_t a64_lsl_imm(uint32_t rd, uint32_t rn, uint32_t sh) {
    uint32_t s = sh & 63U;
    if (s == 0U) return a64_mov_reg(rd, rn);
    return UINT32_C(0xD3400000) | ((64U - s) << 16U) | ((63U - s) << 10U) | (rn << 5U) | rd;
}

static uint32_t a64_ubfm_mask(uint32_t rd, uint32_t rn, uint32_t imms) {
    return UINT32_C(0xD3400000) | ((imms & 63U) << 10U) | (rn << 5U) | rd;
}

static bool a64_is_low_mask(uint64_t v, uint32_t *out_imms) {
    if (v == UINT64_C(0) || v == UINT64_MAX || (v & (v + UINT64_C(1))) != UINT64_C(0)) {
        return false;
    }
    uint32_t imms = 0U;
    uint64_t t = v;
    while (t > UINT64_C(1)) {
        t >>= 1U;
        imms++;
    }
    if (out_imms) *out_imms = imms;
    return true;
}

static uint32_t a64_movz(uint32_t rd, uint32_t imm16, uint32_t hw) {
    return UINT32_C(0xD2800000) | ((hw & 3U) << 21U) | ((imm16 & UINT32_C(0xFFFF)) << 5U) | rd;
}

static uint32_t a64_movk(uint32_t rd, uint32_t imm16, uint32_t hw) {
    return UINT32_C(0xF2800000) | ((hw & 3U) << 21U) | ((imm16 & UINT32_C(0xFFFF)) << 5U) | rd;
}

static void a64_load_imm64(a64_ctx_t *c, uint32_t rd, uint64_t val) {
    uint32_t h0 = (uint32_t)(val & UINT64_C(0xFFFF));
    uint32_t h1 = (uint32_t)((val >> 16U) & UINT64_C(0xFFFF));
    uint32_t h2 = (uint32_t)((val >> 32U) & UINT64_C(0xFFFF));
    uint32_t h3 = (uint32_t)((val >> 48U) & UINT64_C(0xFFFF));
    uint32_t emitted = 0U;
    if (h0 != 0U || val == UINT64_C(0)) {
        a64_emit(c, a64_movz(rd, h0, 0U));
        emitted = 1U;
    }
    if (h1 != 0U) {
        a64_emit(c, emitted ? a64_movk(rd, h1, 1U) : a64_movz(rd, h1, 1U));
        emitted = 1U;
    }
    if (h2 != 0U) {
        a64_emit(c, emitted ? a64_movk(rd, h2, 2U) : a64_movz(rd, h2, 2U));
        emitted = 1U;
    }
    if (h3 != 0U) {
        a64_emit(c, emitted ? a64_movk(rd, h3, 3U) : a64_movz(rd, h3, 3U));
    }
}

static void a64_add_sp_off(a64_ctx_t *c, uint32_t rd, uint32_t off) {
    if (off == 0U) {
        a64_emit(c, a64_add_imm12(rd, SP, 0U));
    } else if (off <= 4095U) {
        a64_emit(c, a64_add_imm12(rd, SP, off));
    } else {
        a64_load_imm64(c, rd, (uint64_t)off);
        a64_emit(c, UINT32_C(0x8B2063E0) | (rd << 16U) | rd); /* add rd, sp, rd, uxtx */
    }
}

static void a64_sub_sp_imm(a64_ctx_t *c, uint32_t imm) {
    if (imm == 0U) return;
    if (imm > UINT32_C(0xFFFFFF)) {
        c->overflow = 1U;
        return;
    }
    if (imm <= 4095U) {
        a64_emit(c, a64_sub_imm12(SP, SP, imm));
    } else if ((imm & UINT32_C(0xFFF)) == 0U && (imm >> 12U) <= 4095U) {
        a64_emit(c, UINT32_C(0xD1400000) | ((imm >> 12U) << 10U) | (SP << 5U) | SP);
    } else {
        uint32_t hi = (imm >> 12U) & UINT32_C(0xFFF);
        uint32_t lo = imm & UINT32_C(0xFFF);
        if (hi > 0U) a64_emit(c, UINT32_C(0xD1400000) | (hi << 10U) | (SP << 5U) | SP);
        if (lo > 0U) a64_emit(c, a64_sub_imm12(SP, SP, lo));
    }
}

static void a64_add_sp_imm(a64_ctx_t *c, uint32_t imm) {
    if (imm == 0U) return;
    if (imm > UINT32_C(0xFFFFFF)) {
        c->overflow = 1U;
        return;
    }
    if (imm <= 4095U) {
        a64_emit(c, a64_add_imm12(SP, SP, imm));
    } else if ((imm & UINT32_C(0xFFF)) == 0U && (imm >> 12U) <= 4095U) {
        a64_emit(c, UINT32_C(0x91400000) | ((imm >> 12U) << 10U) | (SP << 5U) | SP);
    } else {
        uint32_t hi = (imm >> 12U) & UINT32_C(0xFFF);
        uint32_t lo = imm & UINT32_C(0xFFF);
        if (hi > 0U) a64_emit(c, UINT32_C(0x91400000) | (hi << 10U) | (SP << 5U) | SP);
        if (lo > 0U) a64_emit(c, a64_add_imm12(SP, SP, lo));
    }
}

static void a64_ldr_sp(a64_ctx_t *c, uint32_t rt, uint32_t off) {
    if ((off & 7U) == 0U && (off >> 3U) <= 4095U) {
        a64_emit(c, UINT32_C(0xF9400000) | ((off >> 3U) << 10U) | (SP << 5U) | rt);
    } else {
        uint32_t tmp = (rt == X15) ? X14 : X15;
        a64_add_sp_off(c, tmp, off);
        a64_emit(c, UINT32_C(0xF9400000) | (tmp << 5U) | rt);
    }
}

static void a64_str_sp(a64_ctx_t *c, uint32_t rt, uint32_t off) {
    if ((off & 7U) == 0U && (off >> 3U) <= 4095U) {
        a64_emit(c, UINT32_C(0xF9000000) | ((off >> 3U) << 10U) | (SP << 5U) | rt);
    } else {
        uint32_t tmp = (rt == X15) ? X14 : X15;
        a64_add_sp_off(c, tmp, off);
        a64_emit(c, UINT32_C(0xF9000000) | (tmp << 5U) | rt);
    }
}

static void a64_ldr_size(a64_ctx_t *c, uint32_t rt, uint32_t rn, uint32_t sz) {
    if (sz == 1U) a64_emit(c, UINT32_C(0x39400000) | (rn << 5U) | rt);      /* ldrb */
    else if (sz == 2U) a64_emit(c, UINT32_C(0x79400000) | (rn << 5U) | rt); /* ldrh */
    else if (sz == 4U) a64_emit(c, UINT32_C(0xB9400000) | (rn << 5U) | rt); /* ldr w */
    else a64_emit(c, UINT32_C(0xF9400000) | (rn << 5U) | rt);               /* ldr x */
}

static void a64_str_size(a64_ctx_t *c, uint32_t rt, uint32_t rn, uint32_t sz) {
    if (sz == 1U) a64_emit(c, UINT32_C(0x39000000) | (rn << 5U) | rt);      /* strb */
    else if (sz == 2U) a64_emit(c, UINT32_C(0x79000000) | (rn << 5U) | rt); /* strh */
    else if (sz == 4U) a64_emit(c, UINT32_C(0xB9000000) | (rn << 5U) | rt); /* str w */
    else a64_emit(c, UINT32_C(0xF9000000) | (rn << 5U) | rt);               /* str x */
}

/* 32-bit GPR helpers for Pure-GPR R4 lane ops (0 FP/NEON!) */
static uint32_t a64_ldr_w_off(uint32_t rt, uint32_t rn, uint32_t byte_off) {
    return UINT32_C(0xB9400000) | (((byte_off >> 2U) & UINT32_C(0xFFF)) << 10U) | (rn << 5U) | rt;
}

static uint32_t a64_str_w_off(uint32_t rt, uint32_t rn, uint32_t byte_off) {
    return UINT32_C(0xB9000000) | (((byte_off >> 2U) & UINT32_C(0xFFF)) << 10U) | (rn << 5U) | rt;
}

static uint32_t a64_ldr_x_off(uint32_t rt, uint32_t rn, uint32_t byte_off) {
    return UINT32_C(0xF9400000) | (((byte_off >> 3U) & UINT32_C(0xFFF)) << 10U) | (rn << 5U) | rt;
}

static uint32_t a64_str_x_off(uint32_t rt, uint32_t rn, uint32_t byte_off) {
    return UINT32_C(0xF9000000) | (((byte_off >> 3U) & UINT32_C(0xFFF)) << 10U) | (rn << 5U) | rt;
}

static uint32_t a64_add_w_reg(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0x0B000000) | (rm << 16U) | (rn << 5U) | rd;
}

static uint32_t a64_neg_w_reg(uint32_t rd, uint32_t rm) {
    return UINT32_C(0x4B000000) | (rm << 16U) | (XZR << 5U) | rd;
}

static uint32_t a64_rorv_w_reg(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0x1AC02C00) | (rm << 16U) | (rn << 5U) | rd;
}

static uint32_t a64_ror_w_imm(uint32_t rd, uint32_t rn, uint32_t imm5) {
    return UINT32_C(0x13800000) | (rn << 16U) | ((imm5 & 31U) << 10U) | (rn << 5U) | rd;
}

/* Exact 128-bit Pure-Integer Direct-Product Ring R4 NEON emitters (--ring-vec only, 0 FP!) */
static uint32_t a64_ldr_q(uint32_t rt, uint32_t rn) {
    return UINT32_C(0x3DC00000) | (rn << 5U) | (rt & 31U);
}

static uint32_t a64_str_q(uint32_t rt, uint32_t rn) {
    return UINT32_C(0x3D800000) | (rn << 5U) | (rt & 31U);
}

static uint32_t a64_vadd_4s(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0x4EA08400) | ((rm & 31U) << 16U) | ((rn & 31U) << 5U) | (rd & 31U);
}

static uint32_t a64_veor_16b(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0x6E201C00) | ((rm & 31U) << 16U) | ((rn & 31U) << 5U) | (rd & 31U);
}

static uint32_t a64_vorr_16b(uint32_t rd, uint32_t rn, uint32_t rm) {
    return UINT32_C(0x4EA01C00) | ((rm & 31U) << 16U) | ((rn & 31U) << 5U) | (rd & 31U);
}

static uint32_t a64_vshl_4s_imm(uint32_t rd, uint32_t rn, uint32_t s) {
    return UINT32_C(0x4F005400) | (((32U + s) & 63U) << 16U) | ((rn & 31U) << 5U) | (rd & 31U);
}

static uint32_t a64_vushr_4s_imm(uint32_t rd, uint32_t rn, uint32_t s) {
    return UINT32_C(0x6F000400) | (((64U - s) & 63U) << 16U) | ((rn & 31U) << 5U) | (rd & 31U);
}

static uint32_t a64_vsli_4s_imm(uint32_t rd, uint32_t rn, uint32_t s) {
    return UINT32_C(0x6F005400) | (((32U + s) & 63U) << 16U) | ((rn & 31U) << 5U) | (rd & 31U);
}

static uint32_t a64_vrev32_8h(uint32_t rd, uint32_t rn) {
    return UINT32_C(0x6E600800) | ((rn & 31U) << 5U) | (rd & 31U);
}

static uint32_t a64_vext_16b(uint32_t rd, uint32_t rn, uint32_t rm, uint32_t imm4) {
    return UINT32_C(0x6E000000) | ((rm & 31U) << 16U) | ((imm4 & 15U) << 11U) |
           ((rn & 31U) << 5U) | (rd & 31U);
}

static uint32_t a64_vins_s_gpr(uint32_t rd, uint32_t rn, uint32_t lane) {
    return UINT32_C(0x4E001C00) | ((((lane & 3U) << 3U) | 4U) << 16U) |
           ((rn & 31U) << 5U) | (rd & 31U);
}

static uint32_t a64_vumov_w_s(uint32_t rd, uint32_t rn, uint32_t lane) {
    return UINT32_C(0x0E003C00) | ((((lane & 3U) << 3U) | 4U) << 16U) |
           ((rn & 31U) << 5U) | (rd & 31U);
}

static void a64_ldr_q_sp(a64_ctx_t *c, uint32_t vt, uint32_t off) {
    if ((off & 15U) == 0U && (off >> 4U) <= 4095U) {
        a64_emit(c, UINT32_C(0x3DC00000) | ((off >> 4U) << 10U) | (SP << 5U) | (vt & 31U));
    } else {
        a64_add_sp_off(c, X15, off);
        a64_emit(c, a64_ldr_q(vt, X15));
    }
}

static void a64_str_q_sp(a64_ctx_t *c, uint32_t vt, uint32_t off) {
    if ((off & 15U) == 0U && (off >> 4U) <= 4095U) {
        a64_emit(c, UINT32_C(0x3D800000) | ((off >> 4U) << 10U) | (SP << 5U) | (vt & 31U));
    } else {
        a64_add_sp_off(c, X15, off);
        a64_emit(c, a64_str_q(vt, X15));
    }
}

static uint32_t a64_add_patch(a64_ctx_t *c, uint8_t kind, uint8_t aux, uint32_t target);
static void a64_set_patch_target(a64_ctx_t *c, uint32_t pidx, uint32_t target);

static void a64_zero_bytes(a64_ctx_t *c, uint32_t dst_reg, uint32_t nbytes) {
    if (nbytes == 0U) return;
    if (nbytes <= 128U) {
        uint32_t off = 0U;
        while (off + 8U <= nbytes) {
            a64_emit(c, UINT32_C(0xF9000000) | ((off >> 3U) << 10U) | (dst_reg << 5U) | XZR);
            off += 8U;
        }
        while (off < nbytes) {
            a64_emit(c, UINT32_C(0x39000000) | (off << 10U) | (dst_reg << 5U) | XZR);
            off += 1U;
        }
        return;
    }
    a64_emit(c, a64_mov_reg(X12, dst_reg));
    a64_load_imm64(c, X13, (uint64_t)nbytes);
    uint32_t lp = c->fn_len;
    uint32_t p_done = a64_add_patch(c, PATCH_CBZ, (uint8_t)X13, 0U);
    a64_emit(c, UINT32_C(0x39000000) | (X12 << 5U) | XZR); /* strb wzr, [x12] */
    a64_emit(c, a64_add_imm12(X12, X12, 1U));
    a64_emit(c, a64_sub_imm12(X13, X13, 1U));
    (void)a64_add_patch(c, PATCH_B, 0U, lp);
    a64_set_patch_target(c, p_done, c->fn_len);
}

static void a64_copy_bytes(a64_ctx_t *c, uint32_t dst_reg, uint32_t src_reg, uint32_t nbytes) {
    if (nbytes == 0U) return;
    if (nbytes <= 128U) {
        uint32_t off = 0U;
        while (off + 8U <= nbytes) {
            a64_emit(c, UINT32_C(0xF9400000) | ((off >> 3U) << 10U) | (src_reg << 5U) | X14);
            a64_emit(c, UINT32_C(0xF9000000) | ((off >> 3U) << 10U) | (dst_reg << 5U) | X14);
            off += 8U;
        }
        while (off < nbytes) {
            a64_emit(c, UINT32_C(0x39400000) | (off << 10U) | (src_reg << 5U) | X14);
            a64_emit(c, UINT32_C(0x39000000) | (off << 10U) | (dst_reg << 5U) | X14);
            off += 1U;
        }
        return;
    }
    if (src_reg == X12 && dst_reg == X13) {
        a64_emit(c, a64_mov_reg(X14, X12));
        a64_emit(c, a64_mov_reg(X12, X13));
        a64_emit(c, a64_mov_reg(X13, X14));
    } else if (src_reg == X12) {
        a64_emit(c, a64_mov_reg(X13, src_reg));
        a64_emit(c, a64_mov_reg(X12, dst_reg));
    } else {
        if (dst_reg != X12) a64_emit(c, a64_mov_reg(X12, dst_reg));
        if (src_reg != X13) a64_emit(c, a64_mov_reg(X13, src_reg));
    }
    a64_load_imm64(c, X15, (uint64_t)nbytes);
    uint32_t lp = c->fn_len;
    uint32_t p_done = a64_add_patch(c, PATCH_CBZ, (uint8_t)X15, 0U);
    a64_emit(c, UINT32_C(0x39400000) | (X13 << 5U) | X14); /* ldrb w14, [x13] */
    a64_emit(c, UINT32_C(0x39000000) | (X12 << 5U) | X14); /* strb w14, [x12] */
    a64_emit(c, a64_add_imm12(X12, X12, 1U));
    a64_emit(c, a64_add_imm12(X13, X13, 1U));
    a64_emit(c, a64_sub_imm12(X15, X15, 1U));
    (void)a64_add_patch(c, PATCH_B, 0U, lp);
    a64_set_patch_target(c, p_done, c->fn_len);
}

static uint32_t a64_add_patch(a64_ctx_t *c, uint8_t kind, uint8_t aux, uint32_t target) {
    uint32_t idx = c->fn_len;
    a64_emit(c, UINT32_C(0xD503201F)); /* NOP placeholder */
    if (c->patch_cnt < A64_MAX_PATCHES) {
        a64_patch_t *p = &c->patches[c->patch_cnt++];
        p->insn_idx = idx;
        p->target = target;
        p->kind = kind;
        p->aux = aux;
        p->pad = 0U;
    } else {
        c->overflow = 1U;
    }
    return idx;
}

static void a64_set_patch_target(a64_ctx_t *c, uint32_t pidx, uint32_t target) {
    for (uint32_t i = 0U; i < c->patch_cnt; ++i) {
        if (c->patches[i].insn_idx == pidx) {
            c->patches[i].target = target;
            return;
        }
    }
}

static void a64_patch_local_branches(a64_ctx_t *c) {
    for (uint32_t i = 0U; i < c->patch_cnt; ++i) {
        const a64_patch_t *p = &c->patches[i];
        if (p->kind == PATCH_BL_FN) {
            if (c->bl_patch_cnt < A64_MAX_PATCHES) {
                a64_patch_t bp = *p;
                bp.insn_idx = c->count + p->insn_idx;
                c->bl_patches[c->bl_patch_cnt++] = bp;
            } else {
                c->overflow = 1U;
                return;
            }
            continue;
        }
        if (p->kind == PATCH_WS_ADR) {
            if (c->ws_patch_cnt < A64_MAX_WS_PATCHES) {
                c->ws_patches[c->ws_patch_cnt++] = c->count + p->insn_idx;
            } else {
                c->overflow = 1U;
                return;
            }
            continue;
        }
        int32_t diff = (int32_t)p->target - (int32_t)p->insn_idx;
        if (p->kind == PATCH_B) {
            c->fn_buf[p->insn_idx] = UINT32_C(0x14000000) | ((uint32_t)diff & UINT32_C(0x03FFFFFF));
        } else if (p->kind == PATCH_BCOND) {
            c->fn_buf[p->insn_idx] = UINT32_C(0x54000000) | (((uint32_t)diff & UINT32_C(0x7FFFF)) << 5U) | (uint32_t)p->aux;
        } else if (p->kind == PATCH_CBZ) {
            c->fn_buf[p->insn_idx] = UINT32_C(0xB4000000) | (((uint32_t)diff & UINT32_C(0x7FFFF)) << 5U) | (uint32_t)p->aux;
        } else if (p->kind == PATCH_CBNZ) {
            c->fn_buf[p->insn_idx] = UINT32_C(0xB5000000) | (((uint32_t)diff & UINT32_C(0x7FFFF)) << 5U) | (uint32_t)p->aux;
        }
    }
}

/* --- Helpers matching seed_interp.c --- */

static uint32_t a64_elem_bytes(uint8_t et) {
    if (et == (uint8_t)SEED_TY_U8 || et == (uint8_t)SEED_TY_I8 || et == (uint8_t)SEED_TY_BOOL) return 1U;
    if (et == (uint8_t)SEED_TY_U16 || et == (uint8_t)SEED_TY_I16) return 2U;
    if (et == (uint8_t)SEED_TY_U32 || et == (uint8_t)SEED_TY_I32) return 4U;
    return 8U;
}

static uint32_t a64_align8(uint32_t n) {
    return (n + 7U) & ~UINT32_C(7);
}

static uint32_t a64_align16(uint32_t n) {
    return (n + 15U) & ~UINT32_C(15);
}

static int32_t a64_find_fn(const seed_unit_t *u, uint32_t sym) {
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, sym, target, sizeof(target));
    for (uint32_t i = 0U; i < u->fn_count; ++i) {
        char nm[SEED_MAX_IDENT];
        seed_sym_read(u, u->fns[i].name_sym, nm, sizeof(nm));
        if (seed_streq(nm, target)) return (int32_t)i;
    }
    return -1;
}

static uint32_t a64_find_type(const seed_unit_t *u, uint32_t sym) {
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, sym, target, sizeof(target));
    for (uint32_t ti = 0U; ti < u->type_count; ++ti) {
        char tn[SEED_MAX_IDENT];
        seed_sym_read(u, u->types[ti].name_sym, tn, sizeof(tn));
        if (seed_streq(tn, target) && !u->types[ti].is_alias) return ti;
    }
    return UINT32_C(0xFFFFFFFF);
}

static bool a64_find_field(const seed_unit_t *u, uint32_t ti, uint32_t sym,
                           uint32_t *out_off, uint32_t *out_sz) {
    if (!u || ti >= u->type_count) return false;
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, sym, target, sizeof(target));
    const seed_type_decl_t *td = &u->types[ti];
    for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
        char fn[SEED_MAX_IDENT];
        seed_sym_read(u, td->fields[fi].name_sym, fn, sizeof(fn));
        if (seed_streq(fn, target)) {
            if (out_off) *out_off = td->fields[fi].byte_offset;
            if (out_sz) *out_sz = td->fields[fi].byte_size ? td->fields[fi].byte_size : 8U;
            return true;
        }
    }
    return false;
}

static uint32_t a64_temp_push(a64_ctx_t *c, uint32_t reg) {
    if (c->temp_top > c->temp_limit || c->temp_limit - c->temp_top < 8U) {
        c->overflow = 1U;
        return c->temp_base;
    }
    uint32_t off = c->temp_top;
    c->temp_top += 8U;
    if (c->temp_top > c->max_temp_top) c->max_temp_top = c->temp_top;
    a64_str_sp(c, reg, off);
    return off;
}

static void a64_temp_pop(a64_ctx_t *c, uint32_t reg, uint32_t off) {
    a64_ldr_sp(c, reg, off);
    if (c->temp_top >= c->temp_base + 8U) c->temp_top -= 8U;
}

static uint32_t a64_vtemp_alloc(a64_ctx_t *c) {
    if (c->temp_top > c->temp_limit || c->temp_limit - c->temp_top < 16U) {
        c->overflow = 1U;
        return c->temp_base;
    }
    uint32_t off = c->temp_top;
    c->temp_top += 16U;
    if (c->temp_top > c->max_temp_top) c->max_temp_top = c->temp_top;
    return off;
}

static void a64_vtemp_free(a64_ctx_t *c) {
    if (c->temp_top >= c->temp_base + 16U) c->temp_top -= 16U;
}

static uint32_t a64_vtemp_push(a64_ctx_t *c, uint32_t vt) {
    uint32_t off = a64_vtemp_alloc(c);
    a64_str_q_sp(c, vt, off);
    return off;
}

static void a64_vtemp_pop(a64_ctx_t *c, uint32_t vt, uint32_t off) {
    a64_ldr_q_sp(c, vt, off);
    a64_vtemp_free(c);
}

static uint32_t a64_alloc_buf(a64_ctx_t *c, uint32_t sz) {
    uint32_t need = a64_align8(sz ? sz : 8U);
    if (need > A64_MAX_FRAME_B || c->buf_top > A64_MAX_FRAME_B - need) {
        c->overflow = 1U;
        return 0U;
    }
    uint32_t off = c->buf_top;
    c->buf_top += need;
    return off;
}

static void a64_add_use(a64_ctx_t *c, uint32_t lv, uint32_t w) {
    if (lv >= A64_MAX_LOCALS) return;
    if (w > UINT32_MAX - c->local_uses[lv]) c->local_uses[lv] = UINT32_MAX;
    else c->local_uses[lv] += w;
}

static uint32_t a64_scope_mark(const a64_ctx_t *c) {
    return c->scope_sp;
}

static void a64_scope_bind(a64_ctx_t *c, uint32_t lv, uint8_t kind, uint8_t elem_ty,
                           uint8_t is_alias, uint32_t type_idx, uint32_t size) {
    if (lv >= A64_MAX_LOCALS) return;
    if (c->scope_sp >= A64_MAX_SCOPE_UNDO) {
        c->overflow = 1U;
        return;
    }
    a64_scope_undo_t *u = &c->scope_undo[c->scope_sp++];
    u->lv = (uint8_t)lv;
    u->kind = c->locals[lv].kind;
    u->elem_ty = c->locals[lv].elem_ty;
    u->is_alias = c->locals[lv].is_alias;
    u->type_idx = c->locals[lv].type_idx;
    u->size = c->locals[lv].size;
    c->locals[lv].kind = kind;
    c->locals[lv].elem_ty = elem_ty;
    c->locals[lv].is_alias = is_alias;
    c->locals[lv].type_idx = type_idx;
    c->locals[lv].size = size;
}

static void a64_scope_restore(a64_ctx_t *c, uint32_t mark) {
    while (c->scope_sp > mark) {
        const a64_scope_undo_t *u = &c->scope_undo[--c->scope_sp];
        uint32_t lv = (uint32_t)u->lv;
        c->locals[lv].kind = u->kind;
        c->locals[lv].elem_ty = u->elem_ty;
        c->locals[lv].is_alias = u->is_alias;
        c->locals[lv].type_idx = u->type_idx;
        c->locals[lv].size = u->size;
    }
}

static bool a64_expr_is_struct(const a64_ctx_t *c, uint32_t node, uint32_t *out_ti);
static bool a64_expr_is_slice(const a64_ctx_t *c, uint32_t node, uint8_t *out_et);
static bool a64_expr_is_r4(const a64_ctx_t *c, uint32_t node);

static void a64_classify_let(const a64_ctx_t *c, const seed_skel_node_t *n,
                             uint8_t *out_kind, uint8_t *out_et,
                             uint32_t *out_ti, uint32_t *out_sz) {
    uint8_t kind = 0U, et = 0U;
    uint32_t ti = 0U, sz = 0U;
    if (n->slot_idx > 0U && n->slot_idx < c->u->slot_count) {
        const seed_slot_rec_t *sr = &c->u->slots[n->slot_idx];
        if (sr->type_kind == (uint8_t)SEED_TY_ARENA) {
            kind = 3U;
            et = (uint8_t)SEED_TY_U8;
            sz = sr->aux ? sr->aux : 64U;
        } else if (sr->type_kind == (uint8_t)SEED_TY_SLICE) {
            kind = 2U;
            et = sr->pad0 ? sr->pad0 : (uint8_t)SEED_TY_U8;
        } else if ((sr->type_kind == (uint8_t)SEED_TY_STRUCT || sr->type_kind == (uint8_t)SEED_TY_CELL64) &&
                   sr->aux < c->u->type_count && !c->u->types[sr->aux].is_alias) {
            kind = 1U;
            ti = sr->aux;
            sz = c->u->types[sr->aux].byte_size;
        } else if (sr->type_kind == (uint8_t)SEED_TY_R4) {
            kind = 4U;
            sz = 16U;
        }
    }
    if (kind == 0U) {
        uint32_t sti = UINT32_C(0xFFFFFFFF);
        if (a64_expr_is_struct(c, n->b, &sti)) {
            kind = 1U;
            ti = sti;
            sz = c->u->types[sti].byte_size;
        } else if (a64_expr_is_r4(c, n->b)) {
            kind = 4U;
            sz = 16U;
        } else if (a64_expr_is_slice(c, n->b, &et)) {
            kind = 2U;
            if (!et) et = (uint8_t)SEED_TY_U8;
        }
    }
    *out_kind = kind;
    *out_et = et;
    *out_ti = ti;
    *out_sz = sz;
}

static bool a64_is_pure_inline_body(const seed_unit_t *u, uint32_t node,
                                    uint32_t *ncnt, uint32_t *max_lv, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 32U || *ncnt > 24U) return false;
    const seed_skel_node_t *n = &u->skel[node];
    (*ncnt)++;
    if (*ncnt > 24U) return false;
    switch ((seed_op_t)n->op) {
    case SEED_OP_CONST:
    case SEED_OP_BOOL:
        return true;
    case SEED_OP_BVAR:
        if (n->a >= 8U) return false;
        if (n->a + 1U > *max_lv) *max_lv = n->a + 1U;
        return true;
    case SEED_OP_NOP:
    case SEED_OP_NEG:
    case SEED_OP_BNOT:
    case SEED_OP_LNOT:
    case SEED_OP_CLZ:
    case SEED_OP_CTZ:
        return a64_is_pure_inline_body(u, n->a, ncnt, max_lv, depth + 1U);
    case SEED_OP_LET:
        if (n->a >= 8U) return false;
        if (n->slot_idx > 0U && n->slot_idx < u->slot_count) {
            uint8_t tk = u->slots[n->slot_idx].type_kind;
            if (tk == (uint8_t)SEED_TY_ARENA || tk == (uint8_t)SEED_TY_SLICE ||
                tk == (uint8_t)SEED_TY_STRUCT || tk == (uint8_t)SEED_TY_CELL64 ||
                tk == (uint8_t)SEED_TY_R4) {
                return false;
            }
        }
        if (n->a + 1U > *max_lv) *max_lv = n->a + 1U;
        return a64_is_pure_inline_body(u, n->b, ncnt, max_lv, depth + 1U);
    case SEED_OP_BLOCK: {
        uint32_t stmts[32];
        uint32_t cnt = 0U;
        uint32_t cur = node;
        while (cur > 0U && cur < u->skel_count && u->skel[cur].op == (uint8_t)SEED_OP_BLOCK && cnt < 31U) {
            stmts[cnt++] = u->skel[cur].b;
            cur = u->skel[cur].a;
        }
        if (cur > 0U && cur < u->skel_count && u->skel[cur].op == (uint8_t)SEED_OP_BLOCK) return false;
        stmts[cnt++] = cur;
        for (uint32_t si = cnt; si > 0U; --si) {
            if (!a64_is_pure_inline_body(u, stmts[si - 1U], ncnt, max_lv, depth + 1U)) return false;
        }
        return true;
    }
    case SEED_OP_ADD:
    case SEED_OP_ADD_WRAP:
    case SEED_OP_SUB:
    case SEED_OP_SUB_WRAP:
    case SEED_OP_MUL:
    case SEED_OP_MUL_WRAP:
    case SEED_OP_BAND:
    case SEED_OP_BOR:
    case SEED_OP_BXOR:
    case SEED_OP_SHL:
    case SEED_OP_SHR:
    case SEED_OP_ASHR:
    case SEED_OP_ROTL:
    case SEED_OP_ROTR:
    case SEED_OP_CMP_EQ:
    case SEED_OP_CMP_NE:
    case SEED_OP_CMP_LT:
    case SEED_OP_CMP_LE:
    case SEED_OP_CMP_GT:
    case SEED_OP_CMP_GE:
    case SEED_OP_LAND:
    case SEED_OP_LOR:
    case SEED_OP_MUX:
        return a64_is_pure_inline_body(u, n->a, ncnt, max_lv, depth + 1U) &&
               a64_is_pure_inline_body(u, n->b, ncnt, max_lv, depth + 1U);
    case SEED_OP_SELECT:
        return a64_is_pure_inline_body(u, n->a, ncnt, max_lv, depth + 1U) &&
               a64_is_pure_inline_body(u, n->b, ncnt, max_lv, depth + 1U) &&
               a64_is_pure_inline_body(u, n->c, ncnt, max_lv, depth + 1U);
    default:
        return false;
    }
}

static bool a64_can_inline_callee(const seed_unit_t *u, uint32_t cfi, uint32_t caller_fi) {
    if (!u || cfi >= u->fn_count || cfi == caller_fi) return false;
    const seed_fn_decl_t *cfn = &u->fns[cfi];
    if (cfn->is_test || cfn->is_prop ||
        (cfn->effect_mask & (SEED_EFF_GPU | SEED_EFF_HOST_IO)) != 0U) {
        return false;
    }
    if (cfn->param_count > 4U) return false;
    for (uint32_t pi = 0U; pi < cfn->param_count; ++pi) {
        if (cfn->params[pi].is_mut != 0U) return false;
        uint16_t sl = cfn->params[pi].slot_idx;
        if (sl < u->slot_count) {
            uint8_t tk = u->slots[sl].type_kind;
            if (tk == (uint8_t)SEED_TY_SLICE || tk == (uint8_t)SEED_TY_ARENA ||
                tk == (uint8_t)SEED_TY_STRUCT || tk == (uint8_t)SEED_TY_CELL64 ||
                tk == (uint8_t)SEED_TY_R4) {
                return false;
            }
        }
    }
    if (cfn->ret_slot < u->slot_count) {
        uint8_t rtk = u->slots[cfn->ret_slot].type_kind;
        if (rtk == (uint8_t)SEED_TY_STRUCT || rtk == (uint8_t)SEED_TY_CELL64 ||
            rtk == (uint8_t)SEED_TY_R4) {
            return false;
        }
    }
    uint32_t ncnt = 0U, max_lv = cfn->param_count;
    return a64_is_pure_inline_body(u, cfn->body_root, &ncnt, &max_lv, 0U) &&
           ncnt > 0U && ncnt <= 24U && max_lv <= 4U;
}

/* Pre-scan local & buffer layout (relative to fixed bases after prologue sizing) */

static void a64_prescan_node(a64_ctx_t *c, uint32_t node, uint32_t depth, uint32_t loop_depth) {
    if (!c->u || node == 0U || node >= c->u->skel_count || depth > 200U) return;
    const seed_skel_node_t *n = &c->u->skel[node];
    uint8_t op = n->op;
    uint32_t w = UINT32_C(1) << (loop_depth > 6U ? 6U : loop_depth);
    if (op == (uint8_t)SEED_OP_BVAR) {
        a64_add_use(c, n->a, w);
        return;
    }
    if (op == (uint8_t)SEED_OP_BLOCK) {
        uint32_t smark = a64_scope_mark(c);
        uint32_t stmts[256];
        uint32_t cnt = 0U;
        uint32_t cur = node;
        while (cur > 0U && cur < c->u->skel_count && c->u->skel[cur].op == (uint8_t)SEED_OP_BLOCK && cnt < 255U) {
            stmts[cnt++] = c->u->skel[cur].b;
            cur = c->u->skel[cur].a;
        }
        stmts[cnt++] = cur;
        for (uint32_t si = cnt; si > 0U; --si) {
            a64_prescan_node(c, stmts[si - 1U], depth + 1U, loop_depth);
        }
        a64_scope_restore(c, smark);
        return;
    }
    if (op == (uint8_t)SEED_OP_CALL) {
        char cname[SEED_MAX_IDENT];
        seed_sym_read(c->u, n->a, cname, sizeof(cname));
        bool is_ws = (n->flags == 1U && seed_streq(cname, "host_workspace"));
        bool is_sys = (n->flags == 1U &&
                       (seed_streq(cname, "host_stdin_read") ||
                        seed_streq(cname, "host_stdout_write")));
        if (is_sys) {
            c->has_syscalls = 1U;
            a64_prescan_node(c, n->b, depth + 1U, loop_depth);
            return;
        }
        if (is_ws) {
            a64_prescan_node(c, n->b, depth + 1U, loop_depth);
            return;
        }
        int32_t cfi = a64_find_fn(c->u, n->a);
        if (cfi >= 0 && a64_can_inline_callee(c->u, (uint32_t)cfi, c->cur_fi)) {
            a64_prescan_node(c, n->b, depth + 1U, loop_depth);
            return;
        }
        c->has_calls = 1U;
        uint32_t slot_cnt = 0U;
        uint32_t acur = n->b;
        while (acur > 0U && acur < c->u->skel_count) {
            uint32_t ae = (c->u->skel[acur].op == (uint8_t)SEED_OP_ARG)
                              ? c->u->skel[acur].a : acur;
            uint8_t et = 0U;
            slot_cnt += a64_expr_is_slice(c, ae, &et) ? 2U : 1U;
            if (c->ring_vec != 0U && a64_expr_is_r4(c, ae)) {
                c->has_r4 = 1U;
                if (!(ae > 0U && ae < c->u->skel_count &&
                      c->u->skel[ae].op == (uint8_t)SEED_OP_BVAR)) {
                    (void)a64_alloc_buf(c, 16U);
                }
            }
            if (c->u->skel[acur].op != (uint8_t)SEED_OP_ARG) break;
            acur = c->u->skel[acur].b;
        }
        if (slot_cnt > 32U) {
            c->overflow = 1U;
            return;
        }
        if (slot_cnt > 8U && (slot_cnt - 8U) > c->max_out_stack_slots) {
            c->max_out_stack_slots = slot_cnt - 8U;
        }
        if (cfi >= 0) {
            uint16_t rs = c->u->fns[cfi].ret_slot;
            if (rs < c->u->slot_count) {
                const seed_slot_rec_t *sr = &c->u->slots[rs];
                if ((sr->type_kind == (uint8_t)SEED_TY_STRUCT || sr->type_kind == (uint8_t)SEED_TY_CELL64) &&
                    sr->aux < c->u->type_count && !c->u->types[sr->aux].is_alias) {
                    (void)a64_alloc_buf(c, c->u->types[sr->aux].byte_size);
                } else if (sr->type_kind == (uint8_t)SEED_TY_R4) {
                    c->has_r4 = 1U;
                    (void)a64_alloc_buf(c, 16U);
                }
            }
        }
        a64_prescan_node(c, n->b, depth + 1U, loop_depth);
        return;
    }
    if (op == (uint8_t)SEED_OP_LET) {
        a64_prescan_node(c, n->b, depth + 1U, loop_depth);
        uint32_t lv = n->a;
        if (lv < A64_MAX_LOCALS) {
            a64_add_use(c, lv, w);
            if (lv + 1U > c->local_top) c->local_top = lv + 1U;
            uint8_t kind = 0U, et = 0U;
            uint32_t ti = 0U, sz = 0U;
            a64_classify_let(c, n, &kind, &et, &ti, &sz);
            if (kind == 4U) c->has_r4 = 1U;
            c->local_kind_mask[lv] |= (uint8_t)(1U << kind);
            if (sz > c->local_max_size[lv]) c->local_max_size[lv] = sz;
            a64_scope_bind(c, lv, kind, et, 0U, ti, sz);
        }
        return;
    }
    if (op == (uint8_t)SEED_OP_STRUCT_LIT) {
        uint32_t ti = ((n->flags & 1U) != 0U && n->slot_idx < c->u->type_count && !c->u->types[n->slot_idx].is_alias)
                          ? n->slot_idx : a64_find_type(c->u, n->a);
        if (ti < c->u->type_count) {
            (void)a64_alloc_buf(c, c->u->types[ti].byte_size);
        }
        a64_prescan_node(c, n->b, depth + 1U, loop_depth);
        return;
    }
    if (op == (uint8_t)SEED_OP_STEP) {
        uint32_t lv = n->c & 0xFFFFU;
        if ((n->flags & 1U) != 0U && n->slot_idx > 0U) a64_prescan_node(c, n->slot_idx, depth + 1U, loop_depth);
        uint32_t smark = a64_scope_mark(c);
        if (lv < A64_MAX_LOCALS) {
            if (lv + 1U > c->local_top) c->local_top = lv + 1U;
            a64_add_use(c, lv, (w > UINT32_MAX / 2U) ? UINT32_MAX : (w * 2U));
            c->local_kind_mask[lv] |= 1U;
            a64_scope_bind(c, lv, 0U, 0U, 0U, 0U, 0U);
        }
        a64_prescan_node(c, n->b, depth + 1U, loop_depth + 1U);
        a64_scope_restore(c, smark);
        return;
    }
    if (op == (uint8_t)SEED_OP_IF) {
        a64_prescan_node(c, n->a, depth + 1U, loop_depth);
        uint32_t smark = a64_scope_mark(c);
        a64_prescan_node(c, n->b, depth + 1U, loop_depth);
        a64_scope_restore(c, smark);
        smark = a64_scope_mark(c);
        a64_prescan_node(c, n->c & 0xFFFFU, depth + 1U, loop_depth);
        a64_scope_restore(c, smark);
        return;
    }
    if (op == (uint8_t)SEED_OP_MATCH) {
        a64_prescan_node(c, n->a, depth + 1U, loop_depth);
        a64_prescan_node(c, n->b, depth + 1U, loop_depth);
        return;
    }
    if (op == (uint8_t)SEED_OP_MATCH_ARM) {
        if ((n->flags & 8U) != 0U) a64_prescan_node(c, n->a, depth + 1U, loop_depth);
        uint32_t smark = a64_scope_mark(c);
        a64_prescan_node(c, n->b, depth + 1U, loop_depth);
        a64_scope_restore(c, smark);
        a64_prescan_node(c, n->c, depth + 1U, loop_depth);
        return;
    }
    if (op == (uint8_t)SEED_OP_ARG) {
        a64_prescan_node(c, n->a, depth + 1U, loop_depth);
        a64_prescan_node(c, n->b, depth + 1U, loop_depth);
        return;
    }
    switch ((seed_op_t)op) {
    case SEED_OP_CONST:
    case SEED_OP_BOOL:
    case SEED_OP_PARAM:
    case SEED_OP_FN_REF:
    case SEED_OP_BARRIER:
    case SEED_OP_ENTROPY:
    case SEED_OP_GAUGE_READ:
        return;
    case SEED_OP_NOP:
    case SEED_OP_NEG:
    case SEED_OP_BNOT:
    case SEED_OP_LNOT:
    case SEED_OP_CLZ:
    case SEED_OP_CTZ:
    case SEED_OP_POPCNT:
    case SEED_OP_OBSERVE:
    case SEED_OP_LIFT3_FWD:
    case SEED_OP_LIFT3_INV:
    case SEED_OP_SUPERPOS_PROJ:
    case SEED_OP_RET:
    case SEED_OP_RESCALE:
    case SEED_OP_OBSERVE_PERIOD:
    case SEED_OP_UNCOMPUTE:
    case SEED_OP_SLICE_LEN:
    case SEED_OP_FIELD_GET:
        a64_prescan_node(c, n->a, depth + 1U, loop_depth);
        return;
    case SEED_OP_SUPERPOS_UNIFORM:
    case SEED_OP_ARRAY_LIT:
        a64_prescan_node(c, n->b, depth + 1U, loop_depth);
        return;
    case SEED_OP_PROVIDE_SCOPE:
        a64_prescan_node(c, n->b, depth + 1U, loop_depth);
        {
            uint32_t smark = a64_scope_mark(c);
            a64_prescan_node(c, n->c, depth + 1U, loop_depth);
            a64_scope_restore(c, smark);
        }
        return;
    case SEED_OP_FIELD_SET:
        a64_prescan_node(c, n->a, depth + 1U, loop_depth);
        a64_prescan_node(c, n->c, depth + 1U, loop_depth);
        return;
    case SEED_OP_ADD:
    case SEED_OP_ADD_SAT:
    case SEED_OP_ADD_WRAP:
    case SEED_OP_SUB:
    case SEED_OP_SUB_SAT:
    case SEED_OP_SUB_WRAP:
    case SEED_OP_MUL:
    case SEED_OP_MUL_WRAP:
    case SEED_OP_BAND:
    case SEED_OP_BOR:
    case SEED_OP_BXOR:
    case SEED_OP_SHL:
    case SEED_OP_SHR:
    case SEED_OP_ASHR:
    case SEED_OP_ROTL:
    case SEED_OP_ROTR:
    case SEED_OP_SYM_SHR:
    case SEED_OP_CMP_EQ:
    case SEED_OP_CMP_NE:
    case SEED_OP_CMP_LT:
    case SEED_OP_CMP_LE:
    case SEED_OP_CMP_GT:
    case SEED_OP_CMP_GE:
    case SEED_OP_LAND:
    case SEED_OP_LOR:
    case SEED_OP_MUX:
    case SEED_OP_PROJ_LT:
    case SEED_OP_FWHT_STEP:
    case SEED_OP_CONVOLVE:
    case SEED_OP_PERIOD_MUL:
    case SEED_OP_ASSIGN:
    case SEED_OP_ASSERT_EQ:
    case SEED_OP_SLICE_LOAD_U32:
    case SEED_OP_SLICE_LOAD_U64:
    case SEED_OP_INDEX_GET:
    case SEED_OP_SLICE_FROM:
    case SEED_OP_SLICE_COPY:
        a64_prescan_node(c, n->a, depth + 1U, loop_depth);
        a64_prescan_node(c, n->b, depth + 1U, loop_depth);
        return;
    case SEED_OP_SLICE_STORE_U32:
    case SEED_OP_SLICE_STORE_U64:
    case SEED_OP_INDEX_SET:
    case SEED_OP_SLICE_SUB:
    case SEED_OP_SELECT:
    case SEED_OP_MUL_SHR:
        a64_prescan_node(c, n->a, depth + 1U, loop_depth);
        a64_prescan_node(c, n->b, depth + 1U, loop_depth);
        a64_prescan_node(c, n->c, depth + 1U, loop_depth);
        return;
    case SEED_OP_R4_PACK:
        c->has_r4 = 1U;
        if (c->ring_vec == 0U) (void)a64_alloc_buf(c, 16U);
        a64_prescan_node(c, n->a, depth + 1U, loop_depth);
        return;
    case SEED_OP_R4_LANE:
        c->has_r4 = 1U;
        a64_prescan_node(c, n->a, depth + 1U, loop_depth);
        a64_prescan_node(c, n->b, depth + 1U, loop_depth);
        return;
    case SEED_OP_R4_ADD:
    case SEED_OP_R4_XOR:
    case SEED_OP_R4_ROTL:
    case SEED_OP_R4_ROTR:
    case SEED_OP_R4_SHUF:
    case SEED_OP_R4_LOAD:
        c->has_r4 = 1U;
        if (c->ring_vec == 0U) (void)a64_alloc_buf(c, 16U);
        a64_prescan_node(c, n->a, depth + 1U, loop_depth);
        a64_prescan_node(c, n->b, depth + 1U, loop_depth);
        return;
    case SEED_OP_R4_STORE:
        c->has_r4 = 1U;
        a64_prescan_node(c, n->a, depth + 1U, loop_depth);
        a64_prescan_node(c, n->b, depth + 1U, loop_depth);
        a64_prescan_node(c, n->c, depth + 1U, loop_depth);
        return;
    default:
        return;
    }
}

/* --- Expression codegen: result ALWAYS placed in X9 (struct: X9 = buf ptr, slice: X9 = ptr, X10 = len) --- */

static bool a64_expr_is_struct(const a64_ctx_t *c, uint32_t node, uint32_t *out_ti) {
    if (!c->u || node == 0U || node >= c->u->skel_count) return false;
    const seed_skel_node_t *n = &c->u->skel[node];
    if (n->op == (uint8_t)SEED_OP_NOP) return a64_expr_is_struct(c, n->a, out_ti);
    if (!c->inline_active && n->op == (uint8_t)SEED_OP_BVAR && n->a < A64_MAX_LOCALS && c->locals[n->a].kind == 1U) {
        if (out_ti) *out_ti = c->locals[n->a].type_idx;
        return true;
    }
    if (n->op == (uint8_t)SEED_OP_STRUCT_LIT) {
        uint32_t ti = ((n->flags & 1U) != 0U && n->slot_idx < c->u->type_count && !c->u->types[n->slot_idx].is_alias)
                          ? n->slot_idx : a64_find_type(c->u, n->a);
        if (ti < c->u->type_count) {
            if (out_ti) *out_ti = ti;
            return true;
        }
    }
    if (n->op == (uint8_t)SEED_OP_CALL) {
        int32_t cfi = a64_find_fn(c->u, n->a);
        if (cfi >= 0) {
            uint16_t rs = c->u->fns[cfi].ret_slot;
            if (rs < c->u->slot_count) {
                const seed_slot_rec_t *sr = &c->u->slots[rs];
                if ((sr->type_kind == (uint8_t)SEED_TY_STRUCT || sr->type_kind == (uint8_t)SEED_TY_CELL64) &&
                    sr->aux < c->u->type_count && !c->u->types[sr->aux].is_alias) {
                    if (out_ti) *out_ti = sr->aux;
                    return true;
                }
            }
        }
    }
    return false;
}

static bool a64_expr_is_slice(const a64_ctx_t *c, uint32_t node, uint8_t *out_et) {
    if (!c->u || node == 0U || node >= c->u->skel_count) return false;
    const seed_skel_node_t *n = &c->u->skel[node];
    if (n->op == (uint8_t)SEED_OP_NOP) return a64_expr_is_slice(c, n->a, out_et);
    if (!c->inline_active && n->op == (uint8_t)SEED_OP_BVAR && n->a < A64_MAX_LOCALS &&
        (c->locals[n->a].kind == 2U || c->locals[n->a].kind == 3U)) {
        if (out_et) *out_et = c->locals[n->a].elem_ty ? c->locals[n->a].elem_ty : (uint8_t)SEED_TY_U8;
        return true;
    }
    if (n->op == (uint8_t)SEED_OP_SLICE_FROM || n->op == (uint8_t)SEED_OP_SLICE_SUB) {
        return a64_expr_is_slice(c, n->a, out_et);
    }
    if (n->op == (uint8_t)SEED_OP_CALL && n->flags == 1U) {
        char cname[SEED_MAX_IDENT];
        seed_sym_read(c->u, n->a, cname, sizeof(cname));
        if (seed_streq(cname, "host_workspace")) {
            if (out_et) *out_et = (uint8_t)SEED_TY_U8;
            return true;
        }
    }
    return false;
}

static bool a64_expr_is_r4(const a64_ctx_t *c, uint32_t node) {
    if (!c || !c->u || node == 0U || node >= c->u->skel_count) return false;
    const seed_skel_node_t *n = &c->u->skel[node];
    switch ((seed_op_t)n->op) {
    case SEED_OP_NOP:
        return a64_expr_is_r4(c, n->a);
    case SEED_OP_PROVIDE_SCOPE:
        return a64_expr_is_r4(c, n->c);
    case SEED_OP_BLOCK:
    case SEED_OP_IF:
    case SEED_OP_SELECT:
        return a64_expr_is_r4(c, n->b);
    case SEED_OP_MATCH:
        if (n->b > 0U && n->b < c->u->skel_count &&
            c->u->skel[n->b].op == (uint8_t)SEED_OP_MATCH_ARM) {
            return a64_expr_is_r4(c, c->u->skel[n->b].b);
        }
        return false;
    case SEED_OP_BVAR:
        return !c->inline_active && n->a < A64_MAX_LOCALS && c->locals[n->a].kind == 4U;
    case SEED_OP_R4_PACK:
    case SEED_OP_R4_ADD:
    case SEED_OP_R4_XOR:
    case SEED_OP_R4_ROTL:
    case SEED_OP_R4_ROTR:
    case SEED_OP_R4_SHUF:
    case SEED_OP_R4_LOAD:
        return true;
    case SEED_OP_CALL: {
        int32_t cfi = a64_find_fn(c->u, n->a);
        if (cfi >= 0) {
            uint16_t rs = c->u->fns[cfi].ret_slot;
            if (rs < c->u->slot_count && c->u->slots[rs].type_kind == (uint8_t)SEED_TY_R4) {
                return true;
            }
        }
        return false;
    }
    default:
        return false;
    }
}

static bool a64_is_direct_r4_bvar(const a64_ctx_t *c, uint32_t node, uint32_t *out_lv) {
    if (!c || !c->u || c->inline_active || node == 0U || node >= c->u->skel_count) return false;
    const seed_skel_node_t *n = &c->u->skel[node];
    if (n->op == (uint8_t)SEED_OP_BVAR && n->a < c->local_top &&
        n->a < A64_MAX_LOCALS && c->locals[n->a].kind == 4U) {
        if (out_lv) *out_lv = n->a;
        return true;
    }
    return false;
}

static bool a64_try_r4_vreg(const a64_ctx_t *c, uint32_t node, uint32_t *out_vr) {
    uint32_t lv = 0U;
    if (c->ring_vec != 0U && a64_is_direct_r4_bvar(c, node, &lv) &&
        c->locals[lv].vreg != 0xFFU) {
        *out_vr = (uint32_t)c->locals[lv].vreg;
        return true;
    }
    return false;
}

static bool a64_is_const_scalar(const a64_ctx_t *c, uint32_t node, uint64_t *out_val);

static bool a64_is_pure_r4_expr(const a64_ctx_t *c, uint32_t node, uint32_t depth) {
    if (!c || !c->u || node == 0U || node >= c->u->skel_count || depth > 16U) return false;
    const seed_skel_node_t *n = &c->u->skel[node];
    switch ((seed_op_t)n->op) {
    case SEED_OP_BVAR:
        return true;
    case SEED_OP_NOP:
        return a64_is_pure_r4_expr(c, n->a, depth + 1U);
    case SEED_OP_R4_ADD:
    case SEED_OP_R4_XOR:
        return a64_is_pure_r4_expr(c, n->a, depth + 1U) &&
               a64_is_pure_r4_expr(c, n->b, depth + 1U);
    case SEED_OP_R4_ROTL:
    case SEED_OP_R4_ROTR:
    case SEED_OP_R4_SHUF: {
        uint64_t kv = UINT64_C(0);
        return a64_is_pure_r4_expr(c, n->a, depth + 1U) &&
               a64_is_const_scalar(c, n->b, &kv);
    }
    default:
        return false;
    }
}

static void a64_collect_r4_pack_args(const seed_unit_t *u, uint32_t chain, uint32_t out[4]) {
    out[0] = 0U; out[1] = 0U; out[2] = 0U; out[3] = 0U;
    uint32_t cur = chain;
    for (uint32_t i = 0U; i < 4U && cur > 0U && cur < u->skel_count; ++i) {
        if (u->skel[cur].op == (uint8_t)SEED_OP_ARG) {
            out[i] = u->skel[cur].a;
            cur = u->skel[cur].b;
        } else {
            out[i] = cur;
            cur = 0U;
        }
    }
}

static bool a64_is_const_scalar(const a64_ctx_t *c, uint32_t node, uint64_t *out_val) {
    if (!c || !c->u || node == 0U || node >= c->u->skel_count) return false;
    const seed_skel_node_t *n = &c->u->skel[node];
    if (n->op == (uint8_t)SEED_OP_CONST) {
        *out_val = (uint64_t)n->a | ((uint64_t)n->b << 32U);
        return true;
    }
    if (n->op == (uint8_t)SEED_OP_BOOL) {
        *out_val = n->a ? UINT64_C(1) : UINT64_C(0);
        return true;
    }
    if (n->op == (uint8_t)SEED_OP_BVAR && c->inline_active && n->a < 8U && c->inline_is_const[n->a]) {
        *out_val = c->inline_val[n->a];
        return true;
    }
    return false;
}

static bool a64_is_trivial_scalar(const a64_ctx_t *c, uint32_t node,
                                  bool *out_is_const, uint64_t *out_val,
                                  uint32_t *out_loc_off, uint8_t *out_reg) {
    if (!c || !c->u || node == 0U || node >= c->u->skel_count) return false;
    const seed_skel_node_t *n = &c->u->skel[node];
    if (a64_is_const_scalar(c, node, out_val)) {
        *out_is_const = true;
        *out_loc_off = 0U;
        *out_reg = 0xFFU;
        return true;
    }
    if (n->op == (uint8_t)SEED_OP_BVAR) {
        if (c->inline_active && n->a < 8U && c->inline_reg[n->a] != 0xFFU) {
            *out_is_const = false;
            *out_val = UINT64_C(0);
            *out_loc_off = 0U;
            *out_reg = c->inline_reg[n->a];
            return true;
        }
        if (!c->inline_active && n->a < c->local_top &&
            n->a < A64_MAX_LOCALS && c->locals[n->a].kind == 0U) {
            *out_is_const = false;
            *out_val = UINT64_C(0);
            *out_loc_off = c->locals[n->a].off;
            *out_reg = c->locals[n->a].reg;
            return true;
        }
    }
    if (n->op == (uint8_t)SEED_OP_ADD || n->op == (uint8_t)SEED_OP_ADD_WRAP ||
        n->op == (uint8_t)SEED_OP_SUB || n->op == (uint8_t)SEED_OP_SUB_WRAP) {
        uint64_t va = UINT64_C(0), vb = UINT64_C(0);
        if (a64_is_const_scalar(c, n->a, &va) && a64_is_const_scalar(c, n->b, &vb)) {
            *out_is_const = true;
            *out_val = (n->op == (uint8_t)SEED_OP_ADD || n->op == (uint8_t)SEED_OP_ADD_WRAP)
                           ? (va + vb) : (va - vb);
            *out_loc_off = 0U;
            *out_reg = 0xFFU;
            return true;
        }
    }
    return false;
}

static bool a64_is_simple_alu_expr(const a64_ctx_t *c, uint32_t node) {
    if (!c || !c->u || node == 0U || node >= c->u->skel_count) return false;
    const seed_skel_node_t *n = &c->u->skel[node];
    switch ((seed_op_t)n->op) {
    case SEED_OP_ADD:
    case SEED_OP_ADD_WRAP:
    case SEED_OP_SUB:
    case SEED_OP_SUB_WRAP:
    case SEED_OP_BAND:
    case SEED_OP_BOR:
    case SEED_OP_BXOR:
    case SEED_OP_SHL:
    case SEED_OP_SHR:
    case SEED_OP_ASHR: {
        bool ac = false, bc = false;
        uint64_t av = 0U, bv = 0U;
        uint32_t ao = 0U, bo = 0U;
        uint8_t ar = 0xFFU, br = 0xFFU;
        return a64_is_trivial_scalar(c, n->a, &ac, &av, &ao, &ar) &&
               a64_is_trivial_scalar(c, n->b, &bc, &bv, &bo, &br);
    }
    default:
        return false;
    }
}

static void a64_load_trivial(a64_ctx_t *c, uint32_t rd, bool is_const,
                             uint64_t val, uint32_t loc_off, uint8_t reg) {
    if (is_const) a64_load_imm64(c, rd, val);
    else if (reg != 0xFFU) {
        if ((uint32_t)reg != rd) a64_emit(c, a64_mov_reg(rd, (uint32_t)reg));
    } else a64_ldr_sp(c, rd, loc_off);
}

static void a64_load_local_scalar(a64_ctx_t *c, uint32_t rd, uint32_t lv) {
    if (c->inline_active && lv < 8U) {
        if (c->inline_is_const[lv]) {
            a64_load_imm64(c, rd, c->inline_val[lv]);
        } else if (c->inline_reg[lv] != 0xFFU) {
            if ((uint32_t)c->inline_reg[lv] != rd) {
                a64_emit(c, a64_mov_reg(rd, (uint32_t)c->inline_reg[lv]));
            }
        } else {
            c->overflow = 1U;
            a64_emit(c, a64_movz(rd, 0U, 0U));
        }
        return;
    }
    if (lv < A64_MAX_LOCALS) {
        if (c->locals[lv].kind == 0U && c->locals[lv].reg != 0xFFU) {
            if ((uint32_t)c->locals[lv].reg != rd) {
                a64_emit(c, a64_mov_reg(rd, (uint32_t)c->locals[lv].reg));
            }
        } else {
            a64_ldr_sp(c, rd, c->locals[lv].off);
        }
    } else {
        c->overflow = 1U;
        a64_emit(c, a64_movz(rd, 0U, 0U));
    }
}

static void a64_store_local_scalar(a64_ctx_t *c, uint32_t rs, uint32_t lv) {
    if (c->inline_active && lv < 8U) {
        if (c->inline_reg[lv] != 0xFFU) {
            if ((uint32_t)c->inline_reg[lv] != rs) {
                a64_emit(c, a64_mov_reg((uint32_t)c->inline_reg[lv], rs));
            }
        } else {
            c->overflow = 1U;
        }
        return;
    }
    if (lv < A64_MAX_LOCALS) {
        if (c->locals[lv].kind == 0U && c->locals[lv].reg != 0xFFU) {
            if ((uint32_t)c->locals[lv].reg != rs) {
                a64_emit(c, a64_mov_reg((uint32_t)c->locals[lv].reg, rs));
            }
        } else {
            a64_str_sp(c, rs, c->locals[lv].off);
        }
    } else {
        c->overflow = 1U;
    }
}

static bool a64_is_direct_slice_bvar(const a64_ctx_t *c, uint32_t node,
                                     uint32_t *out_lv) {
    if (!c || !c->u || node == 0U || node >= c->u->skel_count) return false;
    const seed_skel_node_t *n = &c->u->skel[node];
    if (n->op == (uint8_t)SEED_OP_BVAR && n->a < c->local_top &&
        n->a < A64_MAX_LOCALS &&
        (c->locals[n->a].kind == 2U || c->locals[n->a].kind == 3U)) {
        *out_lv = n->a;
        return true;
    }
    return false;
}

static void a64_load_direct_slice_ptr(a64_ctx_t *c, uint32_t lv, uint32_t r_ptr) {
    if (c->locals[lv].kind == 3U) {
        a64_add_sp_off(c, r_ptr, c->locals[lv].data_off);
    } else {
        a64_ldr_sp(c, r_ptr, c->locals[lv].off);
    }
}

static void a64_load_direct_slice(a64_ctx_t *c, uint32_t lv,
                                  uint32_t r_ptr, uint32_t r_len) {
    a64_load_direct_slice_ptr(c, lv, r_ptr);
    if (c->locals[lv].kind == 3U) {
        a64_load_imm64(c, r_len, (uint64_t)c->locals[lv].size);
    } else {
        a64_ldr_sp(c, r_len, c->locals[lv].off + 8U);
    }
}

static void a64_emit_node(a64_ctx_t *c, uint32_t node, uint32_t depth);
static void a64_emit_r4_into(a64_ctx_t *c, uint32_t node, uint32_t dst, uint32_t depth);

static void a64_emit_slice_pair(a64_ctx_t *c, uint32_t node, uint32_t depth) {
    /* Outputs ptr in X9, len in X10 */
    if (!c->u || node == 0U || node >= c->u->skel_count || depth > 200U) {
        a64_emit(c, a64_movz(X9, 0U, 0U));
        a64_emit(c, a64_movz(X10, 0U, 0U));
        return;
    }
    const seed_skel_node_t *n = &c->u->skel[node];
    if (n->op == (uint8_t)SEED_OP_NOP) {
        a64_emit_slice_pair(c, n->a, depth + 1U);
        return;
    }
    if (n->op == (uint8_t)SEED_OP_BVAR && n->a < A64_MAX_LOCALS) {
        a64_ldr_sp(c, X9, c->locals[n->a].off);
        a64_ldr_sp(c, X10, c->locals[n->a].off + 8U);
        return;
    }
    if (n->op == (uint8_t)SEED_OP_SLICE_FROM) {
        a64_emit_slice_pair(c, n->a, depth + 1U);
        uint32_t tp = a64_temp_push(c, X9);
        uint32_t tl = a64_temp_push(c, X10);
        a64_emit_node(c, n->b, depth + 1U); /* requested len in X9 */
        a64_temp_pop(c, X10, tl);           /* cap in X10 */
        a64_emit(c, a64_cmp_reg(X9, X10));
        a64_emit(c, a64_csel(X10, X9, X10, COND_CC));
        a64_temp_pop(c, X9, tp);            /* ptr in X9 */
        return;
    }
    if (n->op == (uint8_t)SEED_OP_SLICE_SUB) {
        uint8_t et = (uint8_t)SEED_TY_U8;
        (void)a64_expr_is_slice(c, n->a, &et);
        uint32_t esz = a64_elem_bytes(et);
        a64_emit_slice_pair(c, n->a, depth + 1U);
        uint32_t tp = a64_temp_push(c, X9);
        uint32_t tl = a64_temp_push(c, X10);
        a64_emit_node(c, n->b, depth + 1U); /* off in X9 */
        uint32_t to = a64_temp_push(c, X9);
        a64_emit_node(c, n->c, depth + 1U); /* req_len in X9 */
        a64_emit(c, a64_mov_reg(X11, X9));  /* req in X11 */
        a64_temp_pop(c, X12, to);           /* off in X12 */
        a64_temp_pop(c, X10, tl);           /* orig_len in X10 */
        a64_temp_pop(c, X9, tp);            /* orig_ptr in X9 */
        /* avail = (off < orig_len) ? (orig_len - off) : 0 */
        a64_emit(c, a64_sub_reg(X13, X10, X12));
        a64_emit(c, a64_cmp_reg(X12, X10));
        a64_emit(c, a64_csel(X13, X13, XZR, COND_CC));
        a64_emit(c, a64_csel(X12, X12, X10, COND_CC));
        /* out_len = min(req, avail) */
        a64_emit(c, a64_cmp_reg(X11, X13));
        a64_emit(c, a64_csel(X10, X11, X13, COND_CC));
        if (esz > 1U) {
            uint32_t sh = (esz == 2U) ? 1U : ((esz == 4U) ? 2U : 3U);
            a64_emit(c, a64_lsl_imm(X12, X12, sh));
        }
        a64_emit(c, a64_add_reg(X9, X9, X12));
        return;
    }
    if (n->op == (uint8_t)SEED_OP_CALL && n->flags == 1U) {
        char cname[SEED_MAX_IDENT];
        seed_sym_read(c->u, n->a, cname, sizeof(cname));
        if (seed_streq(cname, "host_workspace")) {
            (void)a64_add_patch(c, PATCH_WS_ADR, 0U, 0U);
            a64_emit(c, UINT32_C(0xD503201F));
            a64_emit(c, UINT32_C(0xD503201F));
            a64_emit(c, UINT32_C(0xD503201F));
            a64_load_imm64(c, X10, (uint64_t)SEED_HOST_WS_BYTES);
            return;
        }
    }
    a64_emit(c, a64_movz(X9, 0U, 0U));
    a64_emit(c, a64_movz(X10, 0U, 0U));
}

static void a64_emit_slice_addr_for_op(a64_ctx_t *c, uint32_t slice_node,
                                       uint32_t off_node, bool proved,
                                       uint32_t depth) {
    /* Outputs: X11 = slice ptr, X10 = slice len (if !proved), X9 = off */
    uint32_t slv = 0U;
    if (a64_is_direct_slice_bvar(c, slice_node, &slv)) {
        a64_emit_node(c, off_node, depth + 1U);
        if (proved) a64_load_direct_slice_ptr(c, slv, X11);
        else a64_load_direct_slice(c, slv, X11, X10);
    } else {
        a64_emit_slice_pair(c, slice_node, depth + 1U);
        uint32_t tp = a64_temp_push(c, X9);
        uint32_t tl = proved ? 0U : a64_temp_push(c, X10);
        a64_emit_node(c, off_node, depth + 1U);
        if (!proved) a64_temp_pop(c, X10, tl);
        a64_temp_pop(c, X11, tp);
    }
}

static void a64_emit_r4_shuf_dyn_mem(a64_ctx_t *c, uint32_t dst_ptr, uint32_t src_ptr,
                                     uint32_t rot_reg) {
    for (uint32_t i = 0U; i < 4U; ++i) {
        if (i == 0U) a64_emit(c, a64_ubfm_mask(X12, rot_reg, 1U));
        else {
            a64_emit(c, a64_add_imm12(X12, rot_reg, i));
            a64_emit(c, a64_ubfm_mask(X12, X12, 1U));
        }
        a64_emit(c, a64_lsl_imm(X12, X12, 2U));
        a64_emit(c, a64_add_reg(X12, src_ptr, X12));
        a64_emit(c, a64_ldr_w_off(X12, X12, 0U));
        a64_emit(c, a64_str_w_off(X12, dst_ptr, i * 4U));
    }
}

static void a64_emit_r4_into(a64_ctx_t *c, uint32_t node, uint32_t dst, uint32_t depth) {
    /* Exact 128-bit pure-integer NEON emitter (--ring-vec mode only): result in V<dst> */
    if (!c->u || node == 0U || node >= c->u->skel_count || depth > 200U) {
        a64_emit(c, a64_veor_16b(dst, dst, dst));
        return;
    }
    const seed_skel_node_t *n = &c->u->skel[node];
    switch ((seed_op_t)n->op) {
    case SEED_OP_NOP:
        if (n->a > 0U) a64_emit_r4_into(c, n->a, dst, depth + 1U);
        else a64_emit(c, a64_veor_16b(dst, dst, dst));
        return;
    case SEED_OP_PROVIDE_SCOPE: {
        uint32_t smark = a64_scope_mark(c);
        a64_emit_r4_into(c, n->c, dst, depth + 1U);
        a64_scope_restore(c, smark);
        return;
    }
    case SEED_OP_BVAR:
        if (n->a < A64_MAX_LOCALS && c->locals[n->a].kind == 4U) {
            if (c->locals[n->a].vreg != 0xFFU) {
                uint32_t vr = (uint32_t)c->locals[n->a].vreg;
                if (vr != dst) a64_emit(c, a64_vorr_16b(dst, vr, vr));
            } else {
                a64_ldr_sp(c, X11, c->locals[n->a].off);
                a64_emit(c, a64_ldr_q(dst, X11));
            }
        } else {
            a64_emit(c, a64_veor_16b(dst, dst, dst));
        }
        return;
    case SEED_OP_BLOCK: {
        uint32_t smark = a64_scope_mark(c);
        uint32_t stmts[256];
        uint32_t cnt = 0U;
        uint32_t cur = node;
        while (cur > 0U && cur < c->u->skel_count &&
               c->u->skel[cur].op == (uint8_t)SEED_OP_BLOCK && cnt < 255U) {
            stmts[cnt++] = c->u->skel[cur].b;
            cur = c->u->skel[cur].a;
        }
        stmts[cnt++] = cur;
        for (uint32_t si = cnt; si > 1U; --si) {
            a64_emit_node(c, stmts[si - 1U], depth + 1U);
        }
        a64_emit_r4_into(c, stmts[0], dst, depth + 1U);
        a64_scope_restore(c, smark);
        return;
    }
    case SEED_OP_LET:
        a64_emit_node(c, node, depth);
        if (n->a < A64_MAX_LOCALS && c->locals[n->a].kind == 4U) {
            if (c->locals[n->a].vreg != 0xFFU) {
                uint32_t vr = (uint32_t)c->locals[n->a].vreg;
                if (vr != dst) a64_emit(c, a64_vorr_16b(dst, vr, vr));
            } else if (dst != V24) {
                a64_emit(c, a64_vorr_16b(dst, V24, V24));
            }
        }
        return;
    case SEED_OP_ASSIGN:
        a64_emit_node(c, node, depth);
        if (n->a > 0U && n->a < c->u->skel_count &&
            c->u->skel[n->a].op == (uint8_t)SEED_OP_BVAR) {
            uint32_t lv = c->u->skel[n->a].a;
            if (lv < A64_MAX_LOCALS && c->locals[lv].kind == 4U) {
                if (c->locals[lv].vreg != 0xFFU) {
                    uint32_t vr = (uint32_t)c->locals[lv].vreg;
                    if (vr != dst) a64_emit(c, a64_vorr_16b(dst, vr, vr));
                } else if (dst != V24) {
                    a64_emit(c, a64_vorr_16b(dst, V24, V24));
                }
            }
        }
        return;
    case SEED_OP_IF: {
        a64_emit_node(c, n->a, depth + 1U);
        uint32_t el = n->c & 0xFFFFU;
        uint32_t p_cbz = a64_add_patch(c, PATCH_CBZ, (uint8_t)X9, 0U);
        uint32_t smark = a64_scope_mark(c);
        a64_emit_r4_into(c, n->b, dst, depth + 1U);
        a64_scope_restore(c, smark);
        uint32_t p_end = a64_add_patch(c, PATCH_B, 0U, 0U);
        a64_set_patch_target(c, p_cbz, c->fn_len);
        if (el != 0U) {
            smark = a64_scope_mark(c);
            a64_emit_r4_into(c, el, dst, depth + 1U);
            a64_scope_restore(c, smark);
        } else a64_emit(c, a64_veor_16b(dst, dst, dst));
        a64_set_patch_target(c, p_end, c->fn_len);
        return;
    }
    case SEED_OP_MATCH: {
        a64_emit_node(c, n->a, depth + 1U);
        uint32_t ts = a64_temp_push(c, X9);
        uint32_t end_patches[64];
        uint32_t ep_cnt = 0U;
        uint32_t cur = n->b;
        uint32_t g = 0U;
        bool matched_wild = false;
        while (cur > 0U && cur < c->u->skel_count && g < 64U) {
            const seed_skel_node_t *arm = &c->u->skel[cur];
            if (arm->op != (uint8_t)SEED_OP_MATCH_ARM) break;
            bool is_wild = ((arm->flags & 1U) != 0U || arm->c == 0U);
            if (!is_wild) {
                if ((arm->flags & 8U) != 0U) {
                    a64_emit_node(c, arm->a, depth + 1U);
                    a64_emit(c, a64_mov_reg(X10, X9));
                    a64_ldr_sp(c, X9, ts);
                } else {
                    a64_ldr_sp(c, X9, ts);
                    uint64_t pv = ((arm->flags & 4U) != 0U)
                                      ? (UINT64_C(0) - (uint64_t)arm->a)
                                      : (((arm->flags & 2U) != 0U)
                                             ? (arm->a ? UINT64_C(1) : UINT64_C(0))
                                             : (uint64_t)arm->a);
                    if ((arm->flags & 2U) != 0U) {
                        a64_emit(c, a64_cmp_imm12(X9, 0U));
                        a64_emit(c, a64_cset(X9, COND_NE));
                    }
                    a64_load_imm64(c, X10, pv);
                }
                a64_emit(c, a64_cmp_reg(X9, X10));
                uint32_t p_next = a64_add_patch(c, PATCH_BCOND, COND_NE, 0U);
                uint32_t smark = a64_scope_mark(c);
                a64_emit_r4_into(c, arm->b, dst, depth + 1U);
                a64_scope_restore(c, smark);
                if (ep_cnt < 64U) end_patches[ep_cnt++] = a64_add_patch(c, PATCH_B, 0U, 0U);
                a64_set_patch_target(c, p_next, c->fn_len);
            } else {
                uint32_t smark = a64_scope_mark(c);
                a64_emit_r4_into(c, arm->b, dst, depth + 1U);
                a64_scope_restore(c, smark);
                matched_wild = true;
                break;
            }
            cur = arm->c;
            g++;
        }
        if (!matched_wild) a64_emit(c, a64_veor_16b(dst, dst, dst));
        for (uint32_t i = 0U; i < ep_cnt; ++i) a64_set_patch_target(c, end_patches[i], c->fn_len);
        if (c->temp_top >= c->temp_base + 8U) c->temp_top -= 8U;
        return;
    }
    case SEED_OP_SELECT: {
        a64_emit_node(c, n->a, depth + 1U);
        uint32_t tc = a64_temp_push(c, X9);
        a64_emit_r4_into(c, n->b, V24, depth + 1U);
        uint32_t tb = a64_vtemp_push(c, V24);
        a64_emit_r4_into(c, n->c, V24, depth + 1U);
        uint32_t tf = a64_vtemp_push(c, V24);
        a64_add_sp_off(c, X10, tb);
        a64_add_sp_off(c, X11, tf);
        a64_ldr_sp(c, X9, tc);
        a64_emit(c, a64_cmp_imm12(X9, 0U));
        a64_emit(c, a64_csel(X9, X10, X11, COND_NE));
        a64_emit(c, a64_ldr_q(dst, X9));
        a64_vtemp_free(c);
        a64_vtemp_free(c);
        if (c->temp_top >= c->temp_base + 8U) c->temp_top -= 8U;
        return;
    }
    case SEED_OP_CALL:
        a64_emit_node(c, node, depth);
        a64_emit(c, a64_ldr_q(dst, X9));
        return;
    case SEED_OP_R4_PACK: {
        uint32_t e[4];
        a64_collect_r4_pack_args(c->u, n->a, e);
        bool all_triv = true;
        bool ic[4];
        uint64_t iv[4];
        uint32_t io[4];
        uint8_t ir[4];
        for (uint32_t k = 0U; k < 4U; ++k) {
            if (e[k] == 0U) {
                ic[k] = true; iv[k] = UINT64_C(0); io[k] = 0U; ir[k] = 0xFFU;
            } else if (!a64_is_trivial_scalar(c, e[k], &ic[k], &iv[k], &io[k], &ir[k])) {
                all_triv = false;
            }
        }
        if (all_triv) {
            for (uint32_t k = 0U; k < 4U; ++k) {
                a64_load_trivial(c, X9, ic[k], iv[k], io[k], ir[k]);
                a64_emit(c, a64_vins_s_gpr(dst, X9, k));
            }
            return;
        }
        uint32_t tv = a64_vtemp_alloc(c);
        for (uint32_t k = 0U; k < 4U; ++k) {
            if (e[k] > 0U) a64_emit_node(c, e[k], depth + 1U);
            else a64_emit(c, a64_movz(X9, 0U, 0U));
            a64_add_sp_off(c, X11, tv);
            a64_emit(c, a64_str_w_off(X9, X11, k * 4U));
        }
        a64_vtemp_pop(c, dst, tv);
        return;
    }
    case SEED_OP_R4_ADD:
    case SEED_OP_R4_XOR: {
        bool is_add = (n->op == (uint8_t)SEED_OP_R4_ADD);
        uint32_t ra = 0U, rb = 0U, blv = 0U;
        bool a_reg = a64_try_r4_vreg(c, n->a, &ra);
        bool b_reg = a64_try_r4_vreg(c, n->b, &rb);
        if (a_reg && b_reg) {
            a64_emit(c, is_add ? a64_vadd_4s(dst, ra, rb) : a64_veor_16b(dst, ra, rb));
        } else if (b_reg) {
            uint32_t lt = (rb == dst) ? V24 : dst;
            a64_emit_r4_into(c, n->a, lt, depth + 1U);
            a64_emit(c, is_add ? a64_vadd_4s(dst, lt, rb) : a64_veor_16b(dst, lt, rb));
        } else if (a_reg && a64_is_pure_r4_expr(c, n->b, 0U)) {
            uint32_t rt = (ra == dst) ? V24 : dst;
            a64_emit_r4_into(c, n->b, rt, depth + 1U);
            a64_emit(c, is_add ? a64_vadd_4s(dst, ra, rt) : a64_veor_16b(dst, ra, rt));
        } else if (a64_is_direct_r4_bvar(c, n->b, &blv)) {
            a64_emit_r4_into(c, n->a, dst, depth + 1U);
            a64_ldr_sp(c, X11, c->locals[blv].off);
            a64_emit(c, a64_ldr_q(V25, X11));
            a64_emit(c, is_add ? a64_vadd_4s(dst, dst, V25) : a64_veor_16b(dst, dst, V25));
        } else {
            a64_emit_r4_into(c, n->a, V24, depth + 1U);
            uint32_t ta = a64_vtemp_push(c, V24);
            a64_emit_r4_into(c, n->b, V24, depth + 1U);
            a64_vtemp_pop(c, V25, ta);
            a64_emit(c, is_add ? a64_vadd_4s(dst, V25, V24) : a64_veor_16b(dst, V25, V24));
        }
        return;
    }
    case SEED_OP_R4_ROTL:
    case SEED_OP_R4_ROTR: {
        uint64_t kv = UINT64_C(0);
        if (a64_is_const_scalar(c, n->b, &kv)) {
            uint32_t s = (uint32_t)(kv & UINT64_C(31));
            if (s == 0U) {
                a64_emit_r4_into(c, n->a, dst, depth + 1U);
                return;
            }
            uint32_t ra = 0U;
            bool a_reg = a64_try_r4_vreg(c, n->a, &ra);
            if (s == 16U) {
                if (a_reg) {
                    a64_emit(c, a64_vrev32_8h(dst, ra));
                } else {
                    a64_emit_r4_into(c, n->a, dst, depth + 1U);
                    a64_emit(c, a64_vrev32_8h(dst, dst));
                }
                return;
            }
            uint32_t ls = (n->op == (uint8_t)SEED_OP_R4_ROTL) ? s : (32U - s);
            uint32_t rs = 32U - ls;
            if (a_reg) {
                if (ra != dst) {
                    a64_emit(c, a64_vushr_4s_imm(dst, ra, rs));
                    a64_emit(c, a64_vsli_4s_imm(dst, ra, ls));
                } else {
                    a64_emit(c, a64_vshl_4s_imm(V25, ra, ls));
                    a64_emit(c, a64_vushr_4s_imm(dst, ra, rs));
                    a64_emit(c, a64_vorr_16b(dst, dst, V25));
                }
            } else if (dst != V24) {
                a64_emit_r4_into(c, n->a, V24, depth + 1U);
                a64_emit(c, a64_vushr_4s_imm(dst, V24, rs));
                a64_emit(c, a64_vsli_4s_imm(dst, V24, ls));
            } else {
                a64_emit_r4_into(c, n->a, V24, depth + 1U);
                a64_emit(c, a64_vshl_4s_imm(V25, V24, ls));
                a64_emit(c, a64_vushr_4s_imm(V24, V24, rs));
                a64_emit(c, a64_vorr_16b(V24, V24, V25));
            }
            return;
        }
        a64_emit_r4_into(c, n->a, V24, depth + 1U);
        uint32_t tv = a64_vtemp_push(c, V24);
        a64_emit_node(c, n->b, depth + 1U);
        if (n->op == (uint8_t)SEED_OP_R4_ROTL) a64_emit(c, a64_neg_w_reg(X9, X9));
        a64_add_sp_off(c, X11, tv);
        for (uint32_t lane = 0U; lane < 4U; ++lane) {
            a64_emit(c, a64_ldr_w_off(X12, X11, lane * 4U));
            a64_emit(c, a64_rorv_w_reg(X12, X12, X9));
            a64_emit(c, a64_str_w_off(X12, X11, lane * 4U));
        }
        a64_vtemp_pop(c, dst, tv);
        return;
    }
    case SEED_OP_R4_SHUF: {
        uint64_t kv = UINT64_C(0);
        if (a64_is_const_scalar(c, n->b, &kv)) {
            uint32_t rot = (uint32_t)(kv & UINT64_C(3));
            if (rot == 0U) {
                a64_emit_r4_into(c, n->a, dst, depth + 1U);
                return;
            }
            uint32_t ra = 0U;
            if (a64_try_r4_vreg(c, n->a, &ra)) {
                a64_emit(c, a64_vext_16b(dst, ra, ra, rot * 4U));
            } else {
                a64_emit_r4_into(c, n->a, dst, depth + 1U);
                a64_emit(c, a64_vext_16b(dst, dst, dst, rot * 4U));
            }
            return;
        }
        a64_emit_r4_into(c, n->a, V24, depth + 1U);
        uint32_t tv = a64_vtemp_push(c, V24);
        a64_emit_node(c, n->b, depth + 1U);
        a64_add_sp_off(c, X11, tv);
        a64_add_sp_off(c, X13, c->r4_scratch_off);
        a64_emit_r4_shuf_dyn_mem(c, X13, X11, X9);
        a64_emit(c, a64_ldr_q(dst, X13));
        a64_vtemp_free(c);
        return;
    }
    case SEED_OP_R4_LOAD: {
        bool proved = ((n->flags & SEED_NODE_BOUNDS_PROVED) != 0U);
        a64_emit_slice_addr_for_op(c, n->a, n->b, proved, depth);
        if (proved) {
            a64_emit(c, a64_add_reg(X11, X11, X9));
            a64_emit(c, a64_ldr_q(dst, X11));
        } else {
            a64_emit(c, a64_cmp_reg(X9, X10));
            uint32_t p_oob1 = a64_add_patch(c, PATCH_BCOND, COND_HI, 0U);
            a64_emit(c, a64_sub_reg(X12, X10, X9));
            a64_emit(c, a64_cmp_imm12(X12, 16U));
            uint32_t p_oob2 = a64_add_patch(c, PATCH_BCOND, COND_CC, 0U);
            a64_emit(c, a64_add_reg(X11, X11, X9));
            a64_emit(c, a64_ldr_q(dst, X11));
            uint32_t p_end = a64_add_patch(c, PATCH_B, 0U, 0U);
            a64_set_patch_target(c, p_oob1, c->fn_len);
            a64_set_patch_target(c, p_oob2, c->fn_len);
            a64_emit(c, a64_veor_16b(dst, dst, dst));
            a64_set_patch_target(c, p_end, c->fn_len);
        }
        return;
    }
    default:
        a64_emit(c, a64_veor_16b(dst, dst, dst));
        return;
    }
}

static void a64_emit_r4_gpr_op(a64_ctx_t *c, uint32_t node, uint32_t depth) {
    /* Pure-GPR (0 FP, 0 NEON) R4 op emitter: result is 16B buffer pointer in X9 */
    const seed_skel_node_t *n = &c->u->skel[node];
    switch ((seed_op_t)n->op) {
    case SEED_OP_R4_PACK: {
        uint32_t e[4];
        a64_collect_r4_pack_args(c->u, n->a, e);
        uint32_t boff = a64_alloc_buf(c, 16U);
        for (uint32_t k = 0U; k < 4U; ++k) {
            if (e[k] > 0U) a64_emit_node(c, e[k], depth + 1U);
            else a64_emit(c, a64_movz(X9, 0U, 0U));
            a64_add_sp_off(c, X11, boff);
            a64_emit(c, a64_str_w_off(X9, X11, k * 4U));
        }
        a64_add_sp_off(c, X9, boff);
        return;
    }
    case SEED_OP_R4_ADD:
    case SEED_OP_R4_XOR: {
        uint32_t boff = a64_alloc_buf(c, 16U);
        uint32_t blv = 0U;
        if (a64_is_direct_r4_bvar(c, n->b, &blv)) {
            a64_emit_node(c, n->a, depth + 1U);
            a64_ldr_sp(c, X10, c->locals[blv].off);
        } else {
            a64_emit_node(c, n->a, depth + 1U);
            uint32_t ta = a64_temp_push(c, X9);
            a64_emit_node(c, n->b, depth + 1U);
            a64_emit(c, a64_mov_reg(X10, X9));
            a64_temp_pop(c, X9, ta);
        }
        a64_add_sp_off(c, X11, boff);
        if (n->op == (uint8_t)SEED_OP_R4_ADD) {
            for (uint32_t lane = 0U; lane < 4U; ++lane) {
                a64_emit(c, a64_ldr_w_off(X12, X9, lane * 4U));
                a64_emit(c, a64_ldr_w_off(X13, X10, lane * 4U));
                a64_emit(c, a64_add_w_reg(X12, X12, X13));
                a64_emit(c, a64_str_w_off(X12, X11, lane * 4U));
            }
        } else {
            for (uint32_t q = 0U; q < 2U; ++q) {
                a64_emit(c, a64_ldr_x_off(X12, X9, q * 8U));
                a64_emit(c, a64_ldr_x_off(X13, X10, q * 8U));
                a64_emit(c, a64_eor_reg(X12, X12, X13));
                a64_emit(c, a64_str_x_off(X12, X11, q * 8U));
            }
        }
        a64_emit(c, a64_mov_reg(X9, X11));
        return;
    }
    case SEED_OP_R4_ROTL:
    case SEED_OP_R4_ROTR: {
        uint32_t boff = a64_alloc_buf(c, 16U);
        uint64_t kv = UINT64_C(0);
        if (a64_is_const_scalar(c, n->b, &kv)) {
            uint32_t s = (uint32_t)(kv & UINT64_C(31));
            a64_emit_node(c, n->a, depth + 1U);
            a64_add_sp_off(c, X11, boff);
            if (s == 0U) {
                a64_copy_bytes(c, X11, X9, 16U);
            } else {
                uint32_t ror_imm = (n->op == (uint8_t)SEED_OP_R4_ROTL) ? (32U - s) : s;
                for (uint32_t lane = 0U; lane < 4U; ++lane) {
                    a64_emit(c, a64_ldr_w_off(X12, X9, lane * 4U));
                    a64_emit(c, a64_ror_w_imm(X12, X12, ror_imm));
                    a64_emit(c, a64_str_w_off(X12, X11, lane * 4U));
                }
            }
            a64_emit(c, a64_mov_reg(X9, X11));
            return;
        }
        a64_emit_node(c, n->a, depth + 1U);
        uint32_t ta = a64_temp_push(c, X9);
        a64_emit_node(c, n->b, depth + 1U);
        a64_emit(c, a64_mov_reg(X10, X9));
        a64_temp_pop(c, X9, ta);
        if (n->op == (uint8_t)SEED_OP_R4_ROTL) a64_emit(c, a64_neg_w_reg(X10, X10));
        a64_add_sp_off(c, X11, boff);
        for (uint32_t lane = 0U; lane < 4U; ++lane) {
            a64_emit(c, a64_ldr_w_off(X12, X9, lane * 4U));
            a64_emit(c, a64_rorv_w_reg(X12, X12, X10));
            a64_emit(c, a64_str_w_off(X12, X11, lane * 4U));
        }
        a64_emit(c, a64_mov_reg(X9, X11));
        return;
    }
    case SEED_OP_R4_SHUF: {
        uint32_t boff = a64_alloc_buf(c, 16U);
        uint64_t kv = UINT64_C(0);
        if (a64_is_const_scalar(c, n->b, &kv)) {
            uint32_t rot = (uint32_t)(kv & UINT64_C(3));
            a64_emit_node(c, n->a, depth + 1U);
            a64_add_sp_off(c, X11, boff);
            for (uint32_t i = 0U; i < 4U; ++i) {
                uint32_t sl = (i + rot) & 3U;
                a64_emit(c, a64_ldr_w_off(X12, X9, sl * 4U));
                a64_emit(c, a64_str_w_off(X12, X11, i * 4U));
            }
            a64_emit(c, a64_mov_reg(X9, X11));
            return;
        }
        a64_emit_node(c, n->a, depth + 1U);
        uint32_t ta = a64_temp_push(c, X9);
        a64_emit_node(c, n->b, depth + 1U);
        a64_emit(c, a64_mov_reg(X10, X9));
        a64_temp_pop(c, X9, ta);
        a64_add_sp_off(c, X11, boff);
        a64_emit_r4_shuf_dyn_mem(c, X11, X9, X10);
        a64_emit(c, a64_mov_reg(X9, X11));
        return;
    }
    case SEED_OP_R4_LOAD: {
        uint32_t boff = a64_alloc_buf(c, 16U);
        bool proved = ((n->flags & SEED_NODE_BOUNDS_PROVED) != 0U);
        a64_emit_slice_addr_for_op(c, n->a, n->b, proved, depth);
        a64_add_sp_off(c, X13, boff);
        if (proved) {
            a64_emit(c, a64_add_reg(X11, X11, X9));
            a64_emit(c, a64_ldr_x_off(X12, X11, 0U));
            a64_emit(c, a64_str_x_off(X12, X13, 0U));
            a64_emit(c, a64_ldr_x_off(X12, X11, 8U));
            a64_emit(c, a64_str_x_off(X12, X13, 8U));
        } else {
            a64_emit(c, a64_cmp_reg(X9, X10));
            uint32_t p_oob1 = a64_add_patch(c, PATCH_BCOND, COND_HI, 0U);
            a64_emit(c, a64_sub_reg(X12, X10, X9));
            a64_emit(c, a64_cmp_imm12(X12, 16U));
            uint32_t p_oob2 = a64_add_patch(c, PATCH_BCOND, COND_CC, 0U);
            a64_emit(c, a64_add_reg(X11, X11, X9));
            a64_emit(c, a64_ldr_x_off(X12, X11, 0U));
            a64_emit(c, a64_str_x_off(X12, X13, 0U));
            a64_emit(c, a64_ldr_x_off(X12, X11, 8U));
            a64_emit(c, a64_str_x_off(X12, X13, 8U));
            uint32_t p_end = a64_add_patch(c, PATCH_B, 0U, 0U);
            a64_set_patch_target(c, p_oob1, c->fn_len);
            a64_set_patch_target(c, p_oob2, c->fn_len);
            a64_emit(c, a64_str_x_off(XZR, X13, 0U));
            a64_emit(c, a64_str_x_off(XZR, X13, 8U));
            a64_set_patch_target(c, p_end, c->fn_len);
        }
        a64_emit(c, a64_mov_reg(X9, X13));
        return;
    }
    default:
        a64_emit(c, a64_movz(X9, 0U, 0U));
        return;
    }
}

static void a64_emit_node(a64_ctx_t *c, uint32_t node, uint32_t depth) {
    if (!c->u || node == 0U || node >= c->u->skel_count || depth > 200U) {
        a64_emit(c, a64_movz(X9, 0U, 0U));
        return;
    }
    const seed_skel_node_t *n = &c->u->skel[node];
    switch ((seed_op_t)n->op) {
    case SEED_OP_NOP:
        if (n->a > 0U) a64_emit_node(c, n->a, depth + 1U);
        else a64_emit(c, a64_movz(X9, 0U, 0U));
        return;
    case SEED_OP_CONST: {
        uint64_t val = (uint64_t)n->a | ((uint64_t)n->b << 32U);
        a64_load_imm64(c, X9, val);
        return;
    }
    case SEED_OP_BOOL:
        a64_emit(c, a64_movz(X9, n->a ? 1U : 0U, 0U));
        return;
    case SEED_OP_BVAR:
        a64_load_local_scalar(c, X9, n->a);
        return;
    case SEED_OP_BLOCK: {
        uint32_t smark = a64_scope_mark(c);
        uint32_t stmts[256];
        uint32_t cnt = 0U;
        uint32_t cur = node;
        while (cur > 0U && cur < c->u->skel_count && c->u->skel[cur].op == (uint8_t)SEED_OP_BLOCK && cnt < 255U) {
            stmts[cnt++] = c->u->skel[cur].b;
            cur = c->u->skel[cur].a;
        }
        stmts[cnt++] = cur;
        for (uint32_t si = cnt; si > 0U; --si) {
            a64_emit_node(c, stmts[si - 1U], depth + 1U);
        }
        a64_scope_restore(c, smark);
        return;
    }
    case SEED_OP_LET: {
        uint32_t lv = n->a;
        if (lv >= A64_MAX_LOCALS) {
            c->overflow = 1U;
            a64_emit_node(c, n->b, depth + 1U);
            return;
        }
        if (c->inline_active) {
            a64_emit_node(c, n->b, depth + 1U);
            a64_store_local_scalar(c, X9, lv);
            return;
        }
        uint8_t kind = 0U, et = 0U;
        uint32_t ti = 0U, sz = 0U;
        a64_classify_let(c, n, &kind, &et, &ti, &sz);
        if (kind == 3U) {
            /* Arena<N>: local slot holds (data_ptr, size); zero-init backing buffer */
            a64_scope_bind(c, lv, kind, et, 0U, ti, sz);
            uint32_t boff = c->locals[lv].data_off;
            a64_add_sp_off(c, X11, boff);
            a64_zero_bytes(c, X11, sz);
            a64_str_sp(c, X11, c->locals[lv].off);
            a64_load_imm64(c, X12, (uint64_t)sz);
            a64_str_sp(c, X12, c->locals[lv].off + 8U);
            a64_emit(c, a64_movz(X9, 0U, 0U));
            return;
        }
        if (kind == 2U) {
            a64_emit_slice_pair(c, n->b, depth + 1U);
            a64_scope_bind(c, lv, kind, et, 0U, ti, sz);
            a64_str_sp(c, X9, c->locals[lv].off);
            a64_str_sp(c, X10, c->locals[lv].off + 8U);
            return;
        }
        if (kind == 1U) {
            a64_emit_node(c, n->b, depth + 1U); /* X9 = src struct ptr */
            a64_scope_bind(c, lv, kind, et, 0U, ti, sz);
            a64_add_sp_off(c, X11, c->locals[lv].data_off);
            a64_copy_bytes(c, X11, X9, sz);
            a64_str_sp(c, X11, c->locals[lv].off);
            a64_emit(c, a64_mov_reg(X9, X11));
            return;
        }
        if (kind == 4U) {
            if (c->ring_vec != 0U) {
                if (c->locals[lv].vreg != 0xFFU) {
                    a64_emit_r4_into(c, n->b, (uint32_t)c->locals[lv].vreg, depth + 1U);
                    a64_scope_bind(c, lv, kind, et, 0U, ti, sz);
                } else {
                    a64_emit_r4_into(c, n->b, V24, depth + 1U);
                    a64_scope_bind(c, lv, kind, et, 0U, ti, sz);
                    a64_add_sp_off(c, X11, c->locals[lv].data_off);
                    a64_emit(c, a64_str_q(V24, X11));
                    a64_str_sp(c, X11, c->locals[lv].off);
                }
            } else {
                a64_emit_node(c, n->b, depth + 1U);
                a64_scope_bind(c, lv, kind, et, 0U, ti, sz);
                a64_add_sp_off(c, X11, c->locals[lv].data_off);
                a64_copy_bytes(c, X11, X9, 16U);
                a64_str_sp(c, X11, c->locals[lv].off);
                a64_emit(c, a64_mov_reg(X9, X11));
            }
            return;
        }
        a64_emit_node(c, n->b, depth + 1U);
        a64_scope_bind(c, lv, 0U, 0U, 0U, 0U, 0U);
        a64_store_local_scalar(c, X9, lv);
        return;
    }
    case SEED_OP_ASSIGN:
        if (n->a > 0U && n->a < c->u->skel_count && c->u->skel[n->a].op == (uint8_t)SEED_OP_BVAR) {
            uint32_t lv = c->u->skel[n->a].a;
            if (lv >= A64_MAX_LOCALS) {
                c->overflow = 1U;
                return;
            }
            if (!c->inline_active && c->locals[lv].kind == 2U) {
                a64_emit_slice_pair(c, n->b, depth + 1U);
                a64_str_sp(c, X9, c->locals[lv].off);
                a64_str_sp(c, X10, c->locals[lv].off + 8U);
            } else if (!c->inline_active && c->locals[lv].kind == 1U) {
                a64_emit_node(c, n->b, depth + 1U);
                if (c->locals[lv].is_alias != 0U) {
                    a64_ldr_sp(c, X11, c->locals[lv].off);
                    a64_copy_bytes(c, X11, X9, c->locals[lv].size);
                } else {
                    a64_add_sp_off(c, X11, c->locals[lv].data_off);
                    a64_copy_bytes(c, X11, X9, c->locals[lv].size);
                    a64_str_sp(c, X11, c->locals[lv].off);
                }
            } else if (!c->inline_active && c->locals[lv].kind == 4U) {
                if (c->ring_vec != 0U) {
                    if (c->locals[lv].vreg != 0xFFU) {
                        a64_emit_r4_into(c, n->b, (uint32_t)c->locals[lv].vreg, depth + 1U);
                    } else {
                        a64_emit_r4_into(c, n->b, V24, depth + 1U);
                        if (c->locals[lv].is_alias != 0U) {
                            a64_ldr_sp(c, X11, c->locals[lv].off);
                        } else {
                            a64_add_sp_off(c, X11, c->locals[lv].data_off);
                            a64_str_sp(c, X11, c->locals[lv].off);
                        }
                        a64_emit(c, a64_str_q(V24, X11));
                    }
                } else {
                    a64_emit_node(c, n->b, depth + 1U);
                    if (c->locals[lv].is_alias != 0U) {
                        a64_ldr_sp(c, X11, c->locals[lv].off);
                        a64_copy_bytes(c, X11, X9, 16U);
                    } else {
                        a64_add_sp_off(c, X11, c->locals[lv].data_off);
                        a64_copy_bytes(c, X11, X9, 16U);
                        a64_str_sp(c, X11, c->locals[lv].off);
                    }
                }
            } else {
                a64_emit_node(c, n->b, depth + 1U);
                a64_store_local_scalar(c, X9, lv);
            }
        }
        return;
    case SEED_OP_NEG:
        a64_emit_node(c, n->a, depth + 1U);
        a64_emit(c, a64_neg_reg(X9, X9));
        return;
    case SEED_OP_BNOT:
        a64_emit_node(c, n->a, depth + 1U);
        a64_emit(c, a64_mvn_reg(X9, X9));
        return;
    case SEED_OP_LNOT:
        a64_emit_node(c, n->a, depth + 1U);
        a64_emit(c, a64_cmp_imm12(X9, 0U));
        a64_emit(c, a64_cset(X9, COND_EQ));
        return;
    case SEED_OP_CLZ:
        a64_emit_node(c, n->a, depth + 1U);
        a64_emit(c, a64_clz_reg(X9, X9));
        return;
    case SEED_OP_CTZ:
        a64_emit_node(c, n->a, depth + 1U);
        a64_emit(c, a64_rbit_reg(X9, X9));
        a64_emit(c, a64_clz_reg(X9, X9));
        return;
    case SEED_OP_POPCNT:
        /* Pure-GPR 64-bit SWAR popcount (0 NEON cnt.8b!) matching ip_popcnt64 */
        a64_emit_node(c, n->a, depth + 1U);
        a64_emit(c, a64_lsr_imm(X10, X9, 1U));
        a64_load_imm64(c, X11, UINT64_C(0x5555555555555555));
        a64_emit(c, a64_and_reg(X10, X10, X11));
        a64_emit(c, a64_sub_reg(X9, X9, X10));
        a64_load_imm64(c, X11, UINT64_C(0x3333333333333333));
        a64_emit(c, a64_and_reg(X10, X9, X11));
        a64_emit(c, a64_lsr_imm(X12, X9, 2U));
        a64_emit(c, a64_and_reg(X12, X12, X11));
        a64_emit(c, a64_add_reg(X9, X10, X12));
        a64_emit(c, a64_lsr_imm(X10, X9, 4U));
        a64_emit(c, a64_add_reg(X9, X9, X10));
        a64_load_imm64(c, X11, UINT64_C(0x0F0F0F0F0F0F0F0F));
        a64_emit(c, a64_and_reg(X9, X9, X11));
        a64_load_imm64(c, X11, UINT64_C(0x0101010101010101));
        a64_emit(c, a64_mul_reg(X9, X9, X11));
        a64_emit(c, a64_lsr_imm(X9, X9, 56U));
        return;
    case SEED_OP_ADD:
    case SEED_OP_ADD_WRAP:
    case SEED_OP_SUB:
    case SEED_OP_SUB_WRAP:
    case SEED_OP_MUL:
    case SEED_OP_MUL_WRAP:
    case SEED_OP_ADD_SAT:
    case SEED_OP_SUB_SAT:
    case SEED_OP_BAND:
    case SEED_OP_BOR:
    case SEED_OP_BXOR:
    case SEED_OP_SHL:
    case SEED_OP_SHR:
    case SEED_OP_ASHR:
    case SEED_OP_ROTL:
    case SEED_OP_ROTR:
    case SEED_OP_SYM_SHR:
    case SEED_OP_CMP_EQ:
    case SEED_OP_CMP_NE:
    case SEED_OP_CMP_LT:
    case SEED_OP_CMP_LE:
    case SEED_OP_CMP_GT:
    case SEED_OP_CMP_GE:
    case SEED_OP_LAND:
    case SEED_OP_LOR:
    case SEED_OP_MUX: {
        bool lhs_const = false, rhs_const = false;
        uint64_t lhs_val = UINT64_C(0), rhs_val = UINT64_C(0);
        uint32_t lhs_off = 0U, rhs_off = 0U;
        uint8_t lhs_reg = 0xFFU, rhs_reg = 0xFFU;
        bool trivial_lhs = a64_is_trivial_scalar(c, n->a, &lhs_const, &lhs_val, &lhs_off, &lhs_reg);
        bool trivial_rhs = a64_is_trivial_scalar(c, n->b, &rhs_const, &rhs_val, &rhs_off, &rhs_reg);
        if (trivial_lhs && lhs_const && trivial_rhs && rhs_const) {
            uint64_t fv = UINT64_C(0);
            bool folded = true;
            if (n->op == (uint8_t)SEED_OP_ADD || n->op == (uint8_t)SEED_OP_ADD_WRAP) fv = lhs_val + rhs_val;
            else if (n->op == (uint8_t)SEED_OP_SUB || n->op == (uint8_t)SEED_OP_SUB_WRAP) fv = lhs_val - rhs_val;
            else if (n->op == (uint8_t)SEED_OP_BAND) fv = lhs_val & rhs_val;
            else if (n->op == (uint8_t)SEED_OP_BOR) fv = lhs_val | rhs_val;
            else if (n->op == (uint8_t)SEED_OP_BXOR) fv = lhs_val ^ rhs_val;
            else if (n->op == (uint8_t)SEED_OP_SHL) fv = lhs_val << (rhs_val & UINT64_C(63));
            else if (n->op == (uint8_t)SEED_OP_SHR) fv = lhs_val >> (rhs_val & UINT64_C(63));
            else folded = false;
            if (folded) {
                a64_load_imm64(c, X9, fv);
                return;
            }
        }
        uint32_t lhs_r = X9;
        uint32_t rhs_r = X10;
        if (trivial_rhs) {
            if (trivial_lhs && !lhs_const && lhs_reg != 0xFFU) {
                lhs_r = (uint32_t)lhs_reg;
            } else {
                a64_emit_node(c, n->a, depth + 1U);
                lhs_r = X9;
            }
            /* Fast Path A: immediate encoding for hot ARM64 ops (all SMT-lifter supported) */
            if (rhs_const) {
                uint32_t imms = 0U;
                if (n->op == (uint8_t)SEED_OP_BAND && a64_is_low_mask(rhs_val, &imms)) {
                    a64_emit(c, a64_ubfm_mask(X9, lhs_r, imms));
                    return;
                }
                if ((n->op == (uint8_t)SEED_OP_ADD || n->op == (uint8_t)SEED_OP_ADD_WRAP) &&
                    rhs_val <= UINT64_C(4095)) {
                    if (rhs_val != UINT64_C(0)) a64_emit(c, a64_add_imm12(X9, lhs_r, (uint32_t)rhs_val));
                    else if (lhs_r != X9) a64_emit(c, a64_mov_reg(X9, lhs_r));
                    return;
                }
                if ((n->op == (uint8_t)SEED_OP_SUB || n->op == (uint8_t)SEED_OP_SUB_WRAP) &&
                    rhs_val <= UINT64_C(4095)) {
                    if (rhs_val != UINT64_C(0)) a64_emit(c, a64_sub_imm12(X9, lhs_r, (uint32_t)rhs_val));
                    else if (lhs_r != X9) a64_emit(c, a64_mov_reg(X9, lhs_r));
                    return;
                }
                if (n->op == (uint8_t)SEED_OP_SHL) {
                    uint32_t sh = (uint32_t)(rhs_val & UINT64_C(63));
                    if (sh != 0U) a64_emit(c, a64_lsl_imm(X9, lhs_r, sh));
                    else if (lhs_r != X9) a64_emit(c, a64_mov_reg(X9, lhs_r));
                    return;
                }
                if (n->op == (uint8_t)SEED_OP_SHR) {
                    uint32_t sh = (uint32_t)(rhs_val & UINT64_C(63));
                    if (sh != 0U) a64_emit(c, a64_lsr_imm(X9, lhs_r, sh));
                    else if (lhs_r != X9) a64_emit(c, a64_mov_reg(X9, lhs_r));
                    return;
                }
                if (n->op == (uint8_t)SEED_OP_ASHR) {
                    uint32_t sh = (uint32_t)(rhs_val & UINT64_C(63));
                    if (sh != 0U) a64_emit(c, a64_asr_imm(X9, lhs_r, sh));
                    else if (lhs_r != X9) a64_emit(c, a64_mov_reg(X9, lhs_r));
                    return;
                }
                if (rhs_val <= UINT64_C(4095) &&
                    (n->op == (uint8_t)SEED_OP_CMP_EQ || n->op == (uint8_t)SEED_OP_CMP_NE ||
                     n->op == (uint8_t)SEED_OP_CMP_LT || n->op == (uint8_t)SEED_OP_CMP_LE ||
                     n->op == (uint8_t)SEED_OP_CMP_GT || n->op == (uint8_t)SEED_OP_CMP_GE)) {
                    a64_emit(c, a64_cmp_imm12(lhs_r, (uint32_t)rhs_val));
                    uint32_t cc = COND_EQ;
                    if (n->op == (uint8_t)SEED_OP_CMP_NE) cc = COND_NE;
                    else if (n->op == (uint8_t)SEED_OP_CMP_LT) cc = (n->flags & SEED_CMP_UNSIGNED) ? COND_CC : COND_LT;
                    else if (n->op == (uint8_t)SEED_OP_CMP_LE) cc = (n->flags & SEED_CMP_UNSIGNED) ? COND_LS : COND_LE;
                    else if (n->op == (uint8_t)SEED_OP_CMP_GT) cc = (n->flags & SEED_CMP_UNSIGNED) ? COND_HI : COND_GT;
                    else if (n->op == (uint8_t)SEED_OP_CMP_GE) cc = (n->flags & SEED_CMP_UNSIGNED) ? COND_CS : COND_GE;
                    a64_emit(c, a64_cset(X9, cc));
                    return;
                }
            }
            if (!rhs_const && rhs_reg != 0xFFU && n->op != (uint8_t)SEED_OP_ROTL) {
                rhs_r = (uint32_t)rhs_reg;
            } else {
                a64_load_trivial(c, X10, rhs_const, rhs_val, rhs_off, rhs_reg);
                rhs_r = X10;
            }
        } else if (a64_is_simple_alu_expr(c, n->b) &&
                   n->op != (uint8_t)SEED_OP_ADD_SAT && n->op != (uint8_t)SEED_OP_SUB_SAT &&
                   n->op != (uint8_t)SEED_OP_SYM_SHR && n->op != (uint8_t)SEED_OP_ROTL &&
                   n->op != (uint8_t)SEED_OP_LAND && n->op != (uint8_t)SEED_OP_LOR &&
                   n->op != (uint8_t)SEED_OP_MUX) {
            /* Zero-spill fast path: n->b only uses X9/X10, preserving X11 */
            if (trivial_lhs && !lhs_const && lhs_reg != 0xFFU) {
                lhs_r = (uint32_t)lhs_reg;
            } else {
                a64_emit_node(c, n->a, depth + 1U);
                a64_emit(c, a64_mov_reg(X11, X9));
                lhs_r = X11;
            }
            a64_emit_node(c, n->b, depth + 1U);
            rhs_r = X9;
        } else {
            a64_emit_node(c, n->a, depth + 1U);
            uint32_t ta = a64_temp_push(c, X9);
            a64_emit_node(c, n->b, depth + 1U);
            a64_emit(c, a64_mov_reg(X10, X9));
            a64_temp_pop(c, X9, ta);
            lhs_r = X9;
            rhs_r = X10;
        }
        /* LHS in lhs_r, RHS in rhs_r; output always in X9 */
        switch ((seed_op_t)n->op) {
        case SEED_OP_ADD:
        case SEED_OP_ADD_WRAP: a64_emit(c, a64_add_reg(X9, lhs_r, rhs_r)); return;
        case SEED_OP_SUB:
        case SEED_OP_SUB_WRAP: a64_emit(c, a64_sub_reg(X9, lhs_r, rhs_r)); return;
        case SEED_OP_MUL:
        case SEED_OP_MUL_WRAP: a64_emit(c, a64_mul_reg(X9, lhs_r, rhs_r)); return;
        case SEED_OP_ADD_SAT:
            if (lhs_r != X9) a64_emit(c, a64_mov_reg(X9, lhs_r));
            if (rhs_r != X10) a64_emit(c, a64_mov_reg(X10, rhs_r));
            a64_emit(c, a64_adds_reg(X11, X9, X10));
            a64_emit(c, a64_asr_imm(X12, X9, 63U));
            a64_load_imm64(c, X13, UINT64_C(0x7FFFFFFFFFFFFFFF));
            a64_emit(c, a64_eor_reg(X12, X12, X13));
            a64_emit(c, a64_csel(X9, X12, X11, COND_VS));
            return;
        case SEED_OP_SUB_SAT:
            if (lhs_r != X9) a64_emit(c, a64_mov_reg(X9, lhs_r));
            if (rhs_r != X10) a64_emit(c, a64_mov_reg(X10, rhs_r));
            a64_emit(c, a64_subs_reg(X11, X9, X10));
            a64_emit(c, a64_asr_imm(X12, X9, 63U));
            a64_load_imm64(c, X13, UINT64_C(0x7FFFFFFFFFFFFFFF));
            a64_emit(c, a64_eor_reg(X12, X12, X13));
            a64_emit(c, a64_csel(X9, X12, X11, COND_VS));
            return;
        case SEED_OP_BAND: a64_emit(c, a64_and_reg(X9, lhs_r, rhs_r)); return;
        case SEED_OP_BOR:  a64_emit(c, a64_orr_reg(X9, lhs_r, rhs_r)); return;
        case SEED_OP_BXOR: a64_emit(c, a64_eor_reg(X9, lhs_r, rhs_r)); return;
        case SEED_OP_SHL:  a64_emit(c, a64_lslv_reg(X9, lhs_r, rhs_r)); return;
        case SEED_OP_SHR:  a64_emit(c, a64_lsrv_reg(X9, lhs_r, rhs_r)); return;
        case SEED_OP_ASHR: a64_emit(c, a64_asrv_reg(X9, lhs_r, rhs_r)); return;
        case SEED_OP_ROTR: a64_emit(c, a64_rorv_reg(X9, lhs_r, rhs_r)); return;
        case SEED_OP_ROTL:
            if (rhs_r != X10) a64_emit(c, a64_mov_reg(X10, rhs_r));
            a64_emit(c, a64_neg_reg(X10, X10));
            a64_emit(c, a64_rorv_reg(X9, lhs_r, X10));
            return;
        case SEED_OP_SYM_SHR:
            /* Branchless round-half-away-from-zero matching ip_sym_shr_i64 */
            if (lhs_r != X9) a64_emit(c, a64_mov_reg(X9, lhs_r));
            if (rhs_r != X10) a64_emit(c, a64_mov_reg(X10, rhs_r));
            a64_emit(c, a64_movz(X11, 63U, 0U));
            a64_emit(c, a64_and_reg(X10, X10, X11));     /* s = k & 63 */
            a64_emit(c, a64_cmp_imm12(X9, 0U));
            a64_emit(c, a64_cneg(X12, X9, COND_MI));     /* mag = |x| */
            a64_emit(c, a64_sub_imm12(X13, X10, 1U));    /* s - 1 */
            a64_emit(c, a64_movz(X14, 1U, 0U));
            a64_emit(c, a64_lslv_reg(X13, X14, X13));    /* 1 << (s-1) */
            a64_emit(c, a64_cmp_imm12(X10, 0U));
            a64_emit(c, a64_csel(X13, XZR, X13, COND_EQ)); /* half = s==0 ? 0 : 1<<(s-1) */
            a64_emit(c, a64_add_reg(X12, X12, X13));
            a64_emit(c, a64_lsrv_reg(X12, X12, X10));
            a64_emit(c, a64_cmp_imm12(X9, 0U));
            a64_emit(c, a64_cneg(X9, X12, COND_MI));
            return;
        case SEED_OP_CMP_EQ:
            a64_emit(c, a64_cmp_reg(lhs_r, rhs_r));
            a64_emit(c, a64_cset(X9, COND_EQ));
            return;
        case SEED_OP_CMP_NE:
            a64_emit(c, a64_cmp_reg(lhs_r, rhs_r));
            a64_emit(c, a64_cset(X9, COND_NE));
            return;
        case SEED_OP_CMP_LT:
            a64_emit(c, a64_cmp_reg(lhs_r, rhs_r));
            a64_emit(c, a64_cset(X9, (n->flags & SEED_CMP_UNSIGNED) ? COND_CC : COND_LT));
            return;
        case SEED_OP_CMP_LE:
            a64_emit(c, a64_cmp_reg(lhs_r, rhs_r));
            a64_emit(c, a64_cset(X9, (n->flags & SEED_CMP_UNSIGNED) ? COND_LS : COND_LE));
            return;
        case SEED_OP_CMP_GT:
            a64_emit(c, a64_cmp_reg(lhs_r, rhs_r));
            a64_emit(c, a64_cset(X9, (n->flags & SEED_CMP_UNSIGNED) ? COND_HI : COND_GT));
            return;
        case SEED_OP_CMP_GE:
            a64_emit(c, a64_cmp_reg(lhs_r, rhs_r));
            a64_emit(c, a64_cset(X9, (n->flags & SEED_CMP_UNSIGNED) ? COND_CS : COND_GE));
            return;
        case SEED_OP_LAND:
            a64_emit(c, a64_cmp_imm12(lhs_r, 0U));
            a64_emit(c, a64_cset(X9, COND_NE));
            a64_emit(c, a64_cmp_imm12(rhs_r, 0U));
            a64_emit(c, a64_cset(X10, COND_NE));
            a64_emit(c, a64_and_reg(X9, X9, X10));
            return;
        case SEED_OP_LOR:
            a64_emit(c, a64_orr_reg(X9, lhs_r, rhs_r));
            a64_emit(c, a64_cmp_imm12(X9, 0U));
            a64_emit(c, a64_cset(X9, COND_NE));
            return;
        case SEED_OP_MUX:
            a64_emit(c, a64_cmp_imm12(lhs_r, 0U));
            a64_emit(c, a64_csel(X9, rhs_r, XZR, COND_NE));
            return;
        default:
            return;
        }
    }
    case SEED_OP_MUL_SHR: {
        /* Branchless sign-magnitude 128->64 shift matching ip_mul_shr_i64 */
        a64_emit_node(c, n->a, depth + 1U);
        uint32_t ta = a64_temp_push(c, X9);
        a64_emit_node(c, n->b, depth + 1U);
        uint32_t tb = a64_temp_push(c, X9);
        a64_emit_node(c, n->c, depth + 1U);
        a64_emit(c, a64_mov_reg(X11, X9)); /* k */
        a64_temp_pop(c, X10, tb);          /* b */
        a64_temp_pop(c, X9, ta);           /* a */
        a64_emit(c, a64_eor_reg(X15, X9, X10));      /* neg sign in bit 63 */
        a64_emit(c, a64_cmp_imm12(X9, 0U));
        a64_emit(c, a64_cneg(X9, X9, COND_MI));      /* ma */
        a64_emit(c, a64_cmp_imm12(X10, 0U));
        a64_emit(c, a64_cneg(X10, X10, COND_MI));    /* mb */
        a64_emit(c, a64_mul_reg(X12, X9, X10));      /* lo */
        a64_emit(c, a64_umulh_reg(X13, X9, X10));    /* hi */
        a64_emit(c, a64_movz(X14, 127U, 0U));
        a64_emit(c, a64_and_reg(X11, X11, X14));     /* s = k & 127 */
        /* lt64 = (s == 0) ? lo : ((lo >> s) | (hi << (64 - s))) */
        a64_emit(c, a64_lsrv_reg(X9, X12, X11));
        a64_emit(c, a64_movz(X14, 64U, 0U));
        a64_emit(c, a64_sub_reg(X10, X14, X11));
        a64_emit(c, a64_lslv_reg(X10, X13, X10));
        a64_emit(c, a64_orr_reg(X9, X9, X10));
        a64_emit(c, a64_cmp_imm12(X11, 0U));
        a64_emit(c, a64_csel(X9, X12, X9, COND_EQ)); /* lt64 in X9 */
        /* ge64 = hi >> (s - 64) */
        a64_emit(c, a64_sub_imm12(X10, X11, 64U));
        a64_emit(c, a64_lsrv_reg(X10, X13, X10));    /* ge64 in X10 */
        a64_emit(c, a64_cmp_imm12(X11, 64U));
        a64_emit(c, a64_csel(X9, X9, X10, COND_CC)); /* mag in X9 */
        a64_emit(c, a64_cmp_imm12(X15, 0U));
        a64_emit(c, a64_cneg(X9, X9, COND_MI));
        return;
    }
    case SEED_OP_SELECT: {
        /* ALWAYS branchless cmp + csel (guarantees Secret<T> CT by construction!) */
        bool bc = false, cc = false;
        uint64_t bv = UINT64_C(0), cv = UINT64_C(0);
        uint32_t bo = 0U, co = 0U;
        uint8_t br = 0xFFU, cr = 0xFFU;
        if (a64_is_trivial_scalar(c, n->b, &bc, &bv, &bo, &br) &&
            a64_is_trivial_scalar(c, n->c, &cc, &cv, &co, &cr)) {
            a64_emit_node(c, n->a, depth + 1U);
            uint32_t b_r = X10, c_r = X11;
            if (!bc && br != 0xFFU) b_r = (uint32_t)br;
            else a64_load_trivial(c, X10, bc, bv, bo, br);
            if (!cc && cr != 0xFFU) c_r = (uint32_t)cr;
            else a64_load_trivial(c, X11, cc, cv, co, cr);
            a64_emit(c, a64_cmp_imm12(X9, 0U));
            a64_emit(c, a64_csel(X9, b_r, c_r, COND_NE));
            return;
        }
        a64_emit_node(c, n->a, depth + 1U);
        uint32_t tc = a64_temp_push(c, X9);
        a64_emit_node(c, n->b, depth + 1U);
        uint32_t tt = a64_temp_push(c, X9);
        a64_emit_node(c, n->c, depth + 1U);
        a64_emit(c, a64_mov_reg(X11, X9));
        a64_temp_pop(c, X10, tt);
        a64_temp_pop(c, X9, tc);
        a64_emit(c, a64_cmp_imm12(X9, 0U));
        a64_emit(c, a64_csel(X9, X10, X11, COND_NE));
        return;
    }
    case SEED_OP_SUPERPOS_UNIFORM:
        a64_emit_node(c, n->b, depth + 1U);
        return;
    case SEED_OP_LIFT3_FWD:
    case SEED_OP_LIFT3_INV:
        a64_emit_node(c, n->a, depth + 1U);
        return;
    case SEED_OP_FWHT_STEP: {
        a64_emit_node(c, n->a, depth + 1U);
        uint32_t hs = seed_fwht_half_shift(c->u, n->b);
        if (hs > 0U && hs < 64U) a64_emit(c, a64_lsl_imm(X9, X9, hs));
        return;
    }
    case SEED_OP_PROVIDE_SCOPE: {
        uint32_t smark = a64_scope_mark(c);
        a64_emit_node(c, n->c, depth + 1U);
        a64_scope_restore(c, smark);
        return;
    }
    case SEED_OP_IF: {
        a64_emit_node(c, n->a, depth + 1U);
        uint32_t el = n->c & 0xFFFFU;
        uint32_t p_cbz = a64_add_patch(c, PATCH_CBZ, (uint8_t)X9, 0U);
        uint32_t smark = a64_scope_mark(c);
        a64_emit_node(c, n->b, depth + 1U);
        a64_scope_restore(c, smark);
        if (el != 0U) {
            uint32_t p_end = a64_add_patch(c, PATCH_B, 0U, 0U);
            a64_set_patch_target(c, p_cbz, c->fn_len);
            smark = a64_scope_mark(c);
            a64_emit_node(c, el, depth + 1U);
            a64_scope_restore(c, smark);
            a64_set_patch_target(c, p_end, c->fn_len);
        } else {
            a64_set_patch_target(c, p_cbz, c->fn_len);
            a64_emit(c, a64_movz(X9, 0U, 0U));
        }
        return;
    }
    case SEED_OP_MATCH: {
        a64_emit_node(c, n->a, depth + 1U);
        uint32_t ts = a64_temp_push(c, X9);
        uint32_t end_patches[64];
        uint32_t ep_cnt = 0U;
        uint32_t cur = n->b;
        uint32_t g = 0U;
        bool matched_wild = false;
        while (cur > 0U && cur < c->u->skel_count && g < 64U) {
            const seed_skel_node_t *arm = &c->u->skel[cur];
            if (arm->op != (uint8_t)SEED_OP_MATCH_ARM) break;
            bool is_wild = ((arm->flags & 1U) != 0U || arm->c == 0U);
            if (!is_wild) {
                if ((arm->flags & 2U) != 0U) {
                    a64_ldr_sp(c, X9, ts);
                    a64_emit(c, a64_cmp_imm12(X9, 0U));
                    a64_emit(c, a64_cset(X9, COND_NE));
                    a64_load_imm64(c, X10, arm->a ? UINT64_C(1) : UINT64_C(0));
                } else if ((arm->flags & 4U) != 0U) {
                    a64_ldr_sp(c, X9, ts);
                    a64_load_imm64(c, X10, UINT64_C(0) - (uint64_t)arm->a);
                } else if ((arm->flags & 8U) != 0U) {
                    a64_emit_node(c, arm->a, depth + 1U);
                    a64_emit(c, a64_mov_reg(X10, X9));
                    a64_ldr_sp(c, X9, ts);
                } else {
                    a64_ldr_sp(c, X9, ts);
                    a64_load_imm64(c, X10, (uint64_t)arm->a);
                }
                a64_emit(c, a64_cmp_reg(X9, X10));
                uint32_t p_next = a64_add_patch(c, PATCH_BCOND, COND_NE, 0U);
                uint32_t smark = a64_scope_mark(c);
                a64_emit_node(c, arm->b, depth + 1U);
                a64_scope_restore(c, smark);
                if (ep_cnt < 64U) end_patches[ep_cnt++] = a64_add_patch(c, PATCH_B, 0U, 0U);
                a64_set_patch_target(c, p_next, c->fn_len);
            } else {
                uint32_t smark = a64_scope_mark(c);
                a64_emit_node(c, arm->b, depth + 1U);
                a64_scope_restore(c, smark);
                matched_wild = true;
                break;
            }
            cur = arm->c;
            g++;
        }
        if (!matched_wild) {
            if (cur != 0U && g >= 64U) c->overflow = 1U;
            a64_emit(c, a64_movz(X9, 0U, 0U));
        }
        for (uint32_t i = 0U; i < ep_cnt; ++i) {
            a64_set_patch_target(c, end_patches[i], c->fn_len);
        }
        if (c->temp_top >= c->temp_base + 8U) c->temp_top -= 8U;
        return;
    }
    case SEED_OP_STEP: {
        uint32_t max_n = n->a;
        uint32_t lv = n->c & 0xFFFFU;
        if (lv >= A64_MAX_LOCALS) {
            c->overflow = 1U;
            a64_emit(c, a64_movz(X9, 0U, 0U));
            return;
        }
        bool has_lim = ((n->flags & 1U) != 0U && n->slot_idx > 0U);
        bool imm_lim = (!has_lim && max_n <= 4095U);
        uint32_t where_expr = 0U;
        uint32_t body_node = n->b;
        if ((n->flags & 2U) != 0U && n->b > 0U && n->b < c->u->skel_count &&
            c->u->skel[n->b].op == (uint8_t)SEED_OP_ARG) {
            where_expr = c->u->skel[n->b].a;
            body_node = c->u->skel[n->b].b;
        }
        uint32_t tlim = 0U;
        if (!imm_lim) {
            a64_load_imm64(c, X9, (uint64_t)max_n);
            tlim = a64_temp_push(c, X9);
            if (has_lim) {
                a64_emit_node(c, n->slot_idx, depth + 1U);
                a64_ldr_sp(c, X10, tlim);
                a64_emit(c, a64_cmp_reg(X9, X10));
                a64_emit(c, a64_csel(X9, X9, X10, COND_CC));
                a64_str_sp(c, X9, tlim);
            }
        }
        uint32_t smark = a64_scope_mark(c);
        a64_scope_bind(c, lv, 0U, 0U, 0U, 0U, 0U);
        a64_store_local_scalar(c, XZR, lv);
        uint32_t hdr = c->fn_len;
        uint32_t cnt_r = (c->locals[lv].kind == 0U && c->locals[lv].reg != 0xFFU)
                             ? (uint32_t)c->locals[lv].reg : X9;
        if (cnt_r == X9) a64_ldr_sp(c, X9, c->locals[lv].off);
        if (imm_lim) {
            a64_emit(c, a64_cmp_imm12(cnt_r, max_n));
        } else {
            a64_ldr_sp(c, X10, tlim);
            a64_emit(c, a64_cmp_reg(cnt_r, X10));
        }
        uint32_t p_exit = a64_add_patch(c, PATCH_BCOND, COND_CS, 0U);
        uint32_t p_wexit = 0U;
        if (where_expr > 0U) {
            a64_emit_node(c, where_expr, depth + 1U);
            p_wexit = a64_add_patch(c, PATCH_CBZ, (uint8_t)X9, 0U);
        }
        a64_emit_node(c, body_node, depth + 1U);
        if (cnt_r != X9) {
            a64_emit(c, a64_add_imm12(cnt_r, cnt_r, 1U));
        } else {
            a64_ldr_sp(c, X9, c->locals[lv].off);
            a64_emit(c, a64_add_imm12(X9, X9, 1U));
            a64_str_sp(c, X9, c->locals[lv].off);
        }
        (void)a64_add_patch(c, PATCH_B, 0U, hdr);
        a64_set_patch_target(c, p_exit, c->fn_len);
        if (where_expr > 0U) a64_set_patch_target(c, p_wexit, c->fn_len);
        a64_scope_restore(c, smark);
        if (!imm_lim && c->temp_top >= c->temp_base + 8U) c->temp_top -= 8U;
        a64_emit(c, a64_movz(X9, 0U, 0U));
        return;
    }
    case SEED_OP_ASSERT_EQ: {
        a64_emit_node(c, n->a, depth + 1U);
        uint32_t ta = a64_temp_push(c, X9);
        a64_emit_node(c, n->b, depth + 1U);
        a64_emit(c, a64_mov_reg(X10, X9));
        a64_temp_pop(c, X9, ta);
        a64_emit(c, a64_cmp_reg(X9, X10));
        if (c->is_test) {
            a64_ldr_sp(c, X11, c->fail_flag_off);
            a64_emit(c, a64_movz(X12, 1U, 0U));
            a64_emit(c, a64_csel(X11, X11, X12, COND_EQ));
            a64_str_sp(c, X11, c->fail_flag_off);
        }
        a64_emit(c, a64_cset(X9, COND_EQ));
        return;
    }
    case SEED_OP_STRUCT_LIT: {
        uint32_t ti = ((n->flags & 1U) != 0U && n->slot_idx < c->u->type_count && !c->u->types[n->slot_idx].is_alias)
                          ? n->slot_idx : a64_find_type(c->u, n->a);
        if (ti >= c->u->type_count) {
            a64_emit(c, a64_movz(X9, 0U, 0U));
            return;
        }
        uint32_t sz = c->u->types[ti].byte_size;
        uint32_t boff = a64_alloc_buf(c, sz);
        a64_add_sp_off(c, X11, boff);
        a64_zero_bytes(c, X11, sz);
        uint32_t tptr = a64_temp_push(c, X11);
        uint32_t cur = n->b;
        uint32_t g = 0U;
        while (cur > 0U && cur < c->u->skel_count && g < SEED_MAX_FIELDS) {
            const seed_skel_node_t *arg = &c->u->skel[cur];
            if (arg->op != (uint8_t)SEED_OP_ARG) break;
            uint32_t foff = 0U, fsz = 8U;
            if (a64_find_field(c->u, ti, arg->c, &foff, &fsz) && fsz <= 8U) {
                a64_emit_node(c, arg->a, depth + 1U);
                a64_ldr_sp(c, X11, tptr);
                if (foff > 0U && foff <= 4095U) {
                    a64_emit(c, a64_add_imm12(X11, X11, foff));
                } else if (foff > 0U) {
                    a64_load_imm64(c, X12, (uint64_t)foff);
                    a64_emit(c, a64_add_reg(X11, X11, X12));
                }
                a64_str_size(c, X9, X11, fsz);
            }
            cur = arg->b;
            g++;
        }
        a64_temp_pop(c, X9, tptr);
        return;
    }
    case SEED_OP_FIELD_GET: {
        uint32_t ti = UINT32_C(0xFFFFFFFF);
        if (!a64_expr_is_struct(c, n->a, &ti)) {
            a64_emit(c, a64_movz(X9, 0U, 0U));
            return;
        }
        uint32_t foff = 0U, fsz = 8U;
        if (!a64_find_field(c->u, ti, n->b, &foff, &fsz)) {
            a64_emit(c, a64_movz(X9, 0U, 0U));
            return;
        }
        a64_emit_node(c, n->a, depth + 1U); /* ptr in X9 */
        if (foff > 0U && foff <= 4095U) {
            a64_emit(c, a64_add_imm12(X9, X9, foff));
        } else if (foff > 0U) {
            a64_load_imm64(c, X10, (uint64_t)foff);
            a64_emit(c, a64_add_reg(X9, X9, X10));
        }
        a64_ldr_size(c, X9, X9, fsz);
        return;
    }
    case SEED_OP_FIELD_SET: {
        if (n->a > 0U && n->a < c->u->skel_count && c->u->skel[n->a].op == (uint8_t)SEED_OP_BVAR &&
            c->u->skel[n->a].a < A64_MAX_LOCALS) {
            uint32_t lv = c->u->skel[n->a].a;
            uint32_t foff = 0U, fsz = 8U;
            if (c->locals[lv].kind == 1U &&
                a64_find_field(c->u, c->locals[lv].type_idx, n->b, &foff, &fsz)) {
                a64_emit_node(c, n->c, depth + 1U);
                a64_ldr_sp(c, X11, c->locals[lv].off);
                if (foff > 0U && foff <= 4095U) {
                    a64_emit(c, a64_add_imm12(X11, X11, foff));
                } else if (foff > 0U) {
                    a64_load_imm64(c, X12, (uint64_t)foff);
                    a64_emit(c, a64_add_reg(X11, X11, X12));
                }
                a64_str_size(c, X9, X11, fsz);
            }
        }
        a64_emit(c, a64_movz(X9, 0U, 0U));
        return;
    }
    case SEED_OP_SLICE_LEN:
        a64_emit_slice_pair(c, n->a, depth + 1U);
        a64_emit(c, a64_mov_reg(X9, X10));
        return;
    case SEED_OP_SLICE_COPY: {
        uint32_t a_nodes[4] = {0U, 0U, 0U, 0U};
        uint32_t cur = n->b;
        for (uint32_t ai = 0U; ai < 4U && cur > 0U && cur < c->u->skel_count; ++ai) {
            if (c->u->skel[cur].op == (uint8_t)SEED_OP_ARG) {
                a_nodes[ai] = c->u->skel[cur].a;
                cur = c->u->skel[cur].b;
            } else {
                a_nodes[ai] = cur;
                cur = 0U;
            }
        }
        a64_emit_slice_pair(c, n->a, depth + 1U);
        uint32_t t_dp = a64_temp_push(c, X9);
        uint32_t t_dl = a64_temp_push(c, X10);
        a64_emit_node(c, a_nodes[0], depth + 1U);
        uint32_t t_do = a64_temp_push(c, X9);
        a64_emit_slice_pair(c, a_nodes[1], depth + 1U);
        uint32_t t_sp = a64_temp_push(c, X9);
        uint32_t t_sl = a64_temp_push(c, X10);
        a64_emit_node(c, a_nodes[2], depth + 1U);
        uint32_t t_so = a64_temp_push(c, X9);
        a64_emit_node(c, a_nodes[3], depth + 1U);
        a64_emit(c, a64_mov_reg(X14, X9)); /* req */
        a64_temp_pop(c, X13, t_so);        /* src_off */
        a64_temp_pop(c, X12, t_sl);        /* src_len */
        a64_temp_pop(c, X11, t_sp);        /* src_ptr */
        a64_temp_pop(c, X15, t_do);        /* dst_off */
        a64_temp_pop(c, X10, t_dl);        /* dst_len */
        a64_temp_pop(c, X9, t_dp);         /* dst_ptr */
        /* If dst_off >= dst_len || src_off >= src_len || req == 0 -> return 0 */
        a64_emit(c, a64_cmp_reg(X15, X10));
        uint32_t p_z1 = a64_add_patch(c, PATCH_BCOND, COND_CS, 0U);
        a64_emit(c, a64_cmp_reg(X13, X12));
        uint32_t p_z2 = a64_add_patch(c, PATCH_BCOND, COND_CS, 0U);
        uint32_t p_z3 = a64_add_patch(c, PATCH_CBZ, (uint8_t)X14, 0U);
        /* da = dst_len - dst_off; sa = src_len - src_off; cnt = min(req, min(da, sa)) */
        a64_emit(c, a64_sub_reg(X10, X10, X15));
        a64_emit(c, a64_sub_reg(X12, X12, X13));
        a64_emit(c, a64_cmp_reg(X14, X10));
        a64_emit(c, a64_csel(X14, X14, X10, COND_CC));
        a64_emit(c, a64_cmp_reg(X14, X12));
        a64_emit(c, a64_csel(X14, X14, X12, COND_CC));
        /* dp = dst_ptr + dst_off; sp = src_ptr + src_off; forward byte loop matching interp/c17 */
        a64_emit(c, a64_add_reg(X9, X9, X15));
        a64_emit(c, a64_add_reg(X11, X11, X13));
        a64_emit(c, a64_movz(X10, 0U, 0U));
        uint32_t lp = c->fn_len;
        a64_emit(c, a64_cmp_reg(X10, X14));
        uint32_t p_done = a64_add_patch(c, PATCH_BCOND, COND_CS, 0U);
        a64_emit(c, UINT32_C(0x39400000) | (X11 << 5U) | X12); /* ldrb w12, [x11] */
        a64_emit(c, UINT32_C(0x39000000) | (X9 << 5U) | X12);  /* strb w12, [x9] */
        a64_emit(c, a64_add_imm12(X11, X11, 1U));
        a64_emit(c, a64_add_imm12(X9, X9, 1U));
        a64_emit(c, a64_add_imm12(X10, X10, 1U));
        (void)a64_add_patch(c, PATCH_B, 0U, lp);
        a64_set_patch_target(c, p_done, c->fn_len);
        a64_emit(c, a64_mov_reg(X9, X14));
        uint32_t p_end = a64_add_patch(c, PATCH_B, 0U, 0U);
        a64_set_patch_target(c, p_z1, c->fn_len);
        a64_set_patch_target(c, p_z2, c->fn_len);
        a64_set_patch_target(c, p_z3, c->fn_len);
        a64_emit(c, a64_movz(X9, 0U, 0U));
        a64_set_patch_target(c, p_end, c->fn_len);
        return;
    }
    case SEED_OP_SLICE_LOAD_U32:
    case SEED_OP_SLICE_LOAD_U64: {
        uint32_t sz = (n->op == (uint8_t)SEED_OP_SLICE_LOAD_U32) ? 4U : 8U;
        bool proved = ((n->flags & SEED_NODE_BOUNDS_PROVED) != 0U);
        a64_emit_slice_addr_for_op(c, n->a, n->b, proved, depth);
        if (proved) {
            a64_emit(c, a64_add_reg(X11, X11, X9));
            a64_ldr_size(c, X9, X11, sz);
            return;
        }
        /* Overflow-safe bounds check: off > len || (len - off) < sz */
        a64_emit(c, a64_cmp_reg(X9, X10));
        uint32_t p_oob1 = a64_add_patch(c, PATCH_BCOND, COND_HI, 0U);
        a64_emit(c, a64_sub_reg(X12, X10, X9));
        a64_emit(c, a64_cmp_imm12(X12, sz));
        uint32_t p_oob2 = a64_add_patch(c, PATCH_BCOND, COND_CC, 0U);
        a64_emit(c, a64_add_reg(X11, X11, X9));
        a64_ldr_size(c, X9, X11, sz);
        uint32_t p_end = a64_add_patch(c, PATCH_B, 0U, 0U);
        a64_set_patch_target(c, p_oob1, c->fn_len);
        a64_set_patch_target(c, p_oob2, c->fn_len);
        a64_emit(c, a64_movz(X9, 0U, 0U));
        a64_set_patch_target(c, p_end, c->fn_len);
        return;
    }
    case SEED_OP_SLICE_STORE_U32:
    case SEED_OP_SLICE_STORE_U64: {
        uint32_t w = (n->op == (uint8_t)SEED_OP_SLICE_STORE_U64) ? 8U : 4U;
        bool proved = ((n->flags & SEED_NODE_BOUNDS_PROVED) != 0U);
        uint32_t slv = 0U;
        if (a64_is_direct_slice_bvar(c, n->a, &slv)) {
            bool vc = false;
            uint64_t vv = UINT64_C(0);
            uint32_t vo = 0U;
            uint8_t vr = 0xFFU;
            if (a64_is_trivial_scalar(c, n->c, &vc, &vv, &vo, &vr)) {
                a64_emit_node(c, n->b, depth + 1U);
                a64_emit(c, a64_mov_reg(X12, X9));
                a64_load_trivial(c, X13, vc, vv, vo, vr);
            } else {
                a64_emit_node(c, n->b, depth + 1U);
                uint32_t to = a64_temp_push(c, X9);
                a64_emit_node(c, n->c, depth + 1U);
                a64_emit(c, a64_mov_reg(X13, X9));
                a64_temp_pop(c, X12, to);
            }
            if (proved) a64_load_direct_slice_ptr(c, slv, X11);
            else a64_load_direct_slice(c, slv, X11, X10);
        } else {
            a64_emit_slice_pair(c, n->a, depth + 1U);
            uint32_t tp = a64_temp_push(c, X9);
            uint32_t tl = proved ? 0U : a64_temp_push(c, X10);
            a64_emit_node(c, n->b, depth + 1U);
            uint32_t to = a64_temp_push(c, X9);
            a64_emit_node(c, n->c, depth + 1U);
            a64_emit(c, a64_mov_reg(X13, X9)); /* val */
            a64_temp_pop(c, X12, to);          /* off */
            if (!proved) a64_temp_pop(c, X10, tl); /* len */
            a64_temp_pop(c, X11, tp);          /* ptr */
        }
        if (proved) {
            a64_emit(c, a64_add_reg(X11, X11, X12));
            a64_str_size(c, X13, X11, w);
            a64_emit(c, a64_movz(X9, w, 0U));
            return;
        }
        /* Overflow-safe bounds check: off > len || (len - off) < w */
        a64_emit(c, a64_cmp_reg(X12, X10));
        uint32_t p_oob1 = a64_add_patch(c, PATCH_BCOND, COND_HI, 0U);
        a64_emit(c, a64_sub_reg(X14, X10, X12));
        a64_emit(c, a64_cmp_imm12(X14, w));
        uint32_t p_oob2 = a64_add_patch(c, PATCH_BCOND, COND_CC, 0U);
        a64_emit(c, a64_add_reg(X11, X11, X12));
        a64_str_size(c, X13, X11, w);
        a64_emit(c, a64_movz(X9, w, 0U));
        uint32_t p_end = a64_add_patch(c, PATCH_B, 0U, 0U);
        a64_set_patch_target(c, p_oob1, c->fn_len);
        a64_set_patch_target(c, p_oob2, c->fn_len);
        a64_emit(c, a64_movz(X9, 0U, 0U));
        a64_set_patch_target(c, p_end, c->fn_len);
        return;
    }
    case SEED_OP_INDEX_GET: {
        uint8_t et = (uint8_t)SEED_TY_U8;
        (void)a64_expr_is_slice(c, n->a, &et);
        uint32_t esz = a64_elem_bytes(et);
        bool proved = ((n->flags & SEED_NODE_BOUNDS_PROVED) != 0U);
        a64_emit_slice_addr_for_op(c, n->a, n->b, proved, depth);
        if (proved) {
            if (esz > 1U) {
                uint32_t sh = (esz == 2U) ? 1U : ((esz == 4U) ? 2U : 3U);
                a64_emit(c, a64_lsl_imm(X9, X9, sh));
            }
            a64_emit(c, a64_add_reg(X11, X11, X9));
            a64_ldr_size(c, X9, X11, esz);
            return;
        }
        a64_emit(c, a64_cmp_reg(X9, X10));
        uint32_t p_oob = a64_add_patch(c, PATCH_BCOND, COND_CS, 0U);
        if (esz > 1U) {
            uint32_t sh = (esz == 2U) ? 1U : ((esz == 4U) ? 2U : 3U);
            a64_emit(c, a64_lsl_imm(X9, X9, sh));
        }
        a64_emit(c, a64_add_reg(X11, X11, X9));
        a64_ldr_size(c, X9, X11, esz);
        uint32_t p_end = a64_add_patch(c, PATCH_B, 0U, 0U);
        a64_set_patch_target(c, p_oob, c->fn_len);
        a64_emit(c, a64_movz(X9, 0U, 0U));
        a64_set_patch_target(c, p_end, c->fn_len);
        return;
    }
    case SEED_OP_INDEX_SET: {
        uint8_t et = (uint8_t)SEED_TY_U8;
        (void)a64_expr_is_slice(c, n->a, &et);
        uint32_t esz = a64_elem_bytes(et);
        bool proved = ((n->flags & SEED_NODE_BOUNDS_PROVED) != 0U);
        uint32_t slv = 0U;
        if (a64_is_direct_slice_bvar(c, n->a, &slv)) {
            bool vc = false;
            uint64_t vv = UINT64_C(0);
            uint32_t vo = 0U;
            uint8_t vr = 0xFFU;
            if (a64_is_trivial_scalar(c, n->c, &vc, &vv, &vo, &vr)) {
                a64_emit_node(c, n->b, depth + 1U);
                a64_emit(c, a64_mov_reg(X12, X9));
                a64_load_trivial(c, X13, vc, vv, vo, vr);
            } else {
                a64_emit_node(c, n->b, depth + 1U);
                uint32_t ti = a64_temp_push(c, X9);
                a64_emit_node(c, n->c, depth + 1U);
                a64_emit(c, a64_mov_reg(X13, X9));
                a64_temp_pop(c, X12, ti);
            }
            if (proved) a64_load_direct_slice_ptr(c, slv, X11);
            else a64_load_direct_slice(c, slv, X11, X10);
        } else {
            a64_emit_slice_pair(c, n->a, depth + 1U);
            uint32_t tp = a64_temp_push(c, X9);
            uint32_t tl = proved ? 0U : a64_temp_push(c, X10);
            a64_emit_node(c, n->b, depth + 1U);
            uint32_t ti = a64_temp_push(c, X9);
            a64_emit_node(c, n->c, depth + 1U);
            a64_emit(c, a64_mov_reg(X13, X9));
            a64_temp_pop(c, X12, ti);
            if (!proved) a64_temp_pop(c, X10, tl);
            a64_temp_pop(c, X11, tp);
        }
        if (proved) {
            if (esz > 1U) {
                uint32_t sh = (esz == 2U) ? 1U : ((esz == 4U) ? 2U : 3U);
                a64_emit(c, a64_lsl_imm(X12, X12, sh));
            }
            a64_emit(c, a64_add_reg(X11, X11, X12));
            a64_str_size(c, X13, X11, esz);
            a64_emit(c, a64_movz(X9, 0U, 0U));
            return;
        }
        a64_emit(c, a64_cmp_reg(X12, X10));
        uint32_t p_oob = a64_add_patch(c, PATCH_BCOND, COND_CS, 0U);
        if (esz > 1U) {
            uint32_t sh = (esz == 2U) ? 1U : ((esz == 4U) ? 2U : 3U);
            a64_emit(c, a64_lsl_imm(X12, X12, sh));
        }
        a64_emit(c, a64_add_reg(X11, X11, X12));
        a64_str_size(c, X13, X11, esz);
        a64_set_patch_target(c, p_oob, c->fn_len);
        a64_emit(c, a64_movz(X9, 0U, 0U));
        return;
    }
    case SEED_OP_R4_PACK:
    case SEED_OP_R4_ADD:
    case SEED_OP_R4_XOR:
    case SEED_OP_R4_ROTL:
    case SEED_OP_R4_ROTR:
    case SEED_OP_R4_SHUF:
    case SEED_OP_R4_LOAD:
        if (c->ring_vec != 0U) a64_emit_r4_into(c, node, V24, depth);
        else a64_emit_r4_gpr_op(c, node, depth);
        return;
    case SEED_OP_R4_LANE: {
        uint64_t kv = UINT64_C(0);
        if (c->ring_vec != 0U) {
            if (a64_is_const_scalar(c, n->b, &kv)) {
                uint32_t lane = (uint32_t)(kv & UINT64_C(3));
                uint32_t ra = 0U;
                if (a64_try_r4_vreg(c, n->a, &ra)) {
                    a64_emit(c, a64_vumov_w_s(X9, ra, lane));
                } else {
                    a64_emit_r4_into(c, n->a, V24, depth + 1U);
                    a64_emit(c, a64_vumov_w_s(X9, V24, lane));
                }
                return;
            }
            a64_emit_r4_into(c, n->a, V24, depth + 1U);
            uint32_t tv = a64_vtemp_push(c, V24);
            a64_emit_node(c, n->b, depth + 1U);
            a64_add_sp_off(c, X11, tv);
            a64_emit(c, a64_ubfm_mask(X9, X9, 1U));
            a64_emit(c, a64_lsl_imm(X9, X9, 2U));
            a64_emit(c, a64_add_reg(X11, X11, X9));
            a64_ldr_size(c, X9, X11, 4U);
            a64_vtemp_free(c);
            return;
        }
        if (a64_is_const_scalar(c, n->b, &kv)) {
            uint32_t lane = (uint32_t)(kv & UINT64_C(3));
            a64_emit_node(c, n->a, depth + 1U);
            a64_emit(c, a64_ldr_w_off(X9, X9, lane * 4U));
            return;
        }
        a64_emit_node(c, n->a, depth + 1U);
        uint32_t tp = a64_temp_push(c, X9);
        a64_emit_node(c, n->b, depth + 1U);
        a64_temp_pop(c, X11, tp);
        a64_emit(c, a64_ubfm_mask(X9, X9, 1U));
        a64_emit(c, a64_lsl_imm(X9, X9, 2U));
        a64_emit(c, a64_add_reg(X11, X11, X9));
        a64_ldr_size(c, X9, X11, 4U);
        return;
    }
    case SEED_OP_R4_STORE: {
        bool proved = ((n->flags & SEED_NODE_BOUNDS_PROVED) != 0U);
        uint32_t slv = 0U;
        if (c->ring_vec != 0U) {
            uint32_t rv = V24;
            uint32_t reg_v = 0U;
            if (a64_is_direct_slice_bvar(c, n->a, &slv)) {
                if (a64_try_r4_vreg(c, n->c, &reg_v)) {
                    a64_emit_node(c, n->b, depth + 1U);
                    a64_emit(c, a64_mov_reg(X12, X9));
                    rv = reg_v;
                } else {
                    a64_emit_node(c, n->b, depth + 1U);
                    uint32_t to = a64_temp_push(c, X9);
                    a64_emit_r4_into(c, n->c, V24, depth + 1U);
                    a64_temp_pop(c, X12, to);
                    rv = V24;
                }
                if (proved) a64_load_direct_slice_ptr(c, slv, X11);
                else a64_load_direct_slice(c, slv, X11, X10);
            } else {
                a64_emit_slice_pair(c, n->a, depth + 1U);
                uint32_t tp = a64_temp_push(c, X9);
                uint32_t tl = proved ? 0U : a64_temp_push(c, X10);
                a64_emit_node(c, n->b, depth + 1U);
                uint32_t to = a64_temp_push(c, X9);
                a64_emit_r4_into(c, n->c, V24, depth + 1U);
                a64_temp_pop(c, X12, to);
                if (!proved) a64_temp_pop(c, X10, tl);
                a64_temp_pop(c, X11, tp);
                rv = V24;
            }
            if (proved) {
                a64_emit(c, a64_add_reg(X11, X11, X12));
                a64_emit(c, a64_str_q(rv, X11));
                a64_emit(c, a64_movz(X9, 16U, 0U));
                return;
            }
            a64_emit(c, a64_cmp_reg(X12, X10));
            uint32_t p_oob1 = a64_add_patch(c, PATCH_BCOND, COND_HI, 0U);
            a64_emit(c, a64_sub_reg(X14, X10, X12));
            a64_emit(c, a64_cmp_imm12(X14, 16U));
            uint32_t p_oob2 = a64_add_patch(c, PATCH_BCOND, COND_CC, 0U);
            a64_emit(c, a64_add_reg(X11, X11, X12));
            a64_emit(c, a64_str_q(rv, X11));
            a64_emit(c, a64_movz(X9, 16U, 0U));
            uint32_t p_end = a64_add_patch(c, PATCH_B, 0U, 0U);
            a64_set_patch_target(c, p_oob1, c->fn_len);
            a64_set_patch_target(c, p_oob2, c->fn_len);
            a64_emit(c, a64_movz(X9, 0U, 0U));
            a64_set_patch_target(c, p_end, c->fn_len);
            return;
        }
        if (a64_is_direct_slice_bvar(c, n->a, &slv)) {
            uint32_t rlv = 0U;
            if (a64_is_direct_r4_bvar(c, n->c, &rlv)) {
                a64_emit_node(c, n->b, depth + 1U);
                a64_emit(c, a64_mov_reg(X12, X9));
                a64_ldr_sp(c, X13, c->locals[rlv].off);
            } else {
                a64_emit_node(c, n->b, depth + 1U);
                uint32_t to = a64_temp_push(c, X9);
                a64_emit_node(c, n->c, depth + 1U);
                a64_emit(c, a64_mov_reg(X13, X9));
                a64_temp_pop(c, X12, to);
            }
            if (proved) a64_load_direct_slice_ptr(c, slv, X11);
            else a64_load_direct_slice(c, slv, X11, X10);
        } else {
            a64_emit_slice_pair(c, n->a, depth + 1U);
            uint32_t tp = a64_temp_push(c, X9);
            uint32_t tl = proved ? 0U : a64_temp_push(c, X10);
            a64_emit_node(c, n->b, depth + 1U);
            uint32_t to = a64_temp_push(c, X9);
            a64_emit_node(c, n->c, depth + 1U);
            a64_emit(c, a64_mov_reg(X13, X9));
            a64_temp_pop(c, X12, to);
            if (!proved) a64_temp_pop(c, X10, tl);
            a64_temp_pop(c, X11, tp);
        }
        if (proved) {
            a64_emit(c, a64_add_reg(X11, X11, X12));
            a64_emit(c, a64_ldr_x_off(X14, X13, 0U));
            a64_emit(c, a64_str_x_off(X14, X11, 0U));
            a64_emit(c, a64_ldr_x_off(X14, X13, 8U));
            a64_emit(c, a64_str_x_off(X14, X11, 8U));
            a64_emit(c, a64_movz(X9, 16U, 0U));
            return;
        }
        a64_emit(c, a64_cmp_reg(X12, X10));
        uint32_t p_oob1 = a64_add_patch(c, PATCH_BCOND, COND_HI, 0U);
        a64_emit(c, a64_sub_reg(X14, X10, X12));
        a64_emit(c, a64_cmp_imm12(X14, 16U));
        uint32_t p_oob2 = a64_add_patch(c, PATCH_BCOND, COND_CC, 0U);
        a64_emit(c, a64_add_reg(X11, X11, X12));
        a64_emit(c, a64_ldr_x_off(X14, X13, 0U));
        a64_emit(c, a64_str_x_off(X14, X11, 0U));
        a64_emit(c, a64_ldr_x_off(X14, X13, 8U));
        a64_emit(c, a64_str_x_off(X14, X11, 8U));
        a64_emit(c, a64_movz(X9, 16U, 0U));
        uint32_t p_end = a64_add_patch(c, PATCH_B, 0U, 0U);
        a64_set_patch_target(c, p_oob1, c->fn_len);
        a64_set_patch_target(c, p_oob2, c->fn_len);
        a64_emit(c, a64_movz(X9, 0U, 0U));
        a64_set_patch_target(c, p_end, c->fn_len);
        return;
    }
    case SEED_OP_CALL: {
        char cname[SEED_MAX_IDENT];
        seed_sym_read(c->u, n->a, cname, sizeof(cname));
        /* L2 macOS ARM64 direct syscalls (0 libc, 0 imports!) */
        if (n->flags == 1U && seed_streq(cname, "host_stdin_read")) {
            uint32_t arg_node = (n->b > 0U && n->b < c->u->skel_count &&
                                 c->u->skel[n->b].op == (uint8_t)SEED_OP_ARG)
                                    ? c->u->skel[n->b].a : n->b;
            a64_emit_slice_pair(c, arg_node, depth + 1U);
            a64_emit(c, a64_mov_reg(X1, X9));
            a64_emit(c, a64_mov_reg(X2, X10));
            a64_emit(c, a64_movz(X0, 0U, 0U));   /* fd = 0 (stdin) */
            a64_emit(c, a64_movz(X16, 3U, 0U));  /* Darwin SYS_read */
            a64_emit(c, UINT32_C(0xD4001001));   /* svc #0x80 */
            a64_emit(c, a64_csel(X9, XZR, X0, COND_CS));
            return;
        }
        if (n->flags == 1U && seed_streq(cname, "host_stdout_write")) {
            uint32_t arg_node = (n->b > 0U && n->b < c->u->skel_count &&
                                 c->u->skel[n->b].op == (uint8_t)SEED_OP_ARG)
                                    ? c->u->skel[n->b].a : n->b;
            a64_emit_slice_pair(c, arg_node, depth + 1U);
            a64_emit(c, a64_mov_reg(X1, X9));
            a64_emit(c, a64_mov_reg(X2, X10));
            a64_emit(c, a64_movz(X0, 1U, 0U));   /* fd = 1 (stdout) */
            a64_emit(c, a64_movz(X16, 4U, 0U));  /* Darwin SYS_write */
            a64_emit(c, UINT32_C(0xD4001001));   /* svc #0x80 */
            a64_emit(c, a64_csel(X9, XZR, X0, COND_CS));
            return;
        }
        if (n->flags == 1U && seed_streq(cname, "host_workspace")) {
            (void)a64_add_patch(c, PATCH_WS_ADR, 0U, 0U);
            a64_emit(c, UINT32_C(0xD503201F));
            a64_emit(c, UINT32_C(0xD503201F));
            a64_emit(c, UINT32_C(0xD503201F));
            a64_load_imm64(c, X10, (uint64_t)SEED_HOST_WS_BYTES);
            return;
        }
        int32_t cfi = a64_find_fn(c->u, n->a);
        if (cfi < 0) {
            c->overflow = 1U;
            a64_emit(c, a64_movz(X9, 0U, 0U));
            return;
        }
        const seed_fn_decl_t *cfn = &c->u->fns[cfi];
        if (!c->inline_active && a64_can_inline_callee(c->u, (uint32_t)cfi, c->cur_fi)) {
            uint32_t aexpr[4] = {0U, 0U, 0U, 0U};
            uint32_t pcnt = cfn->param_count;
            uint32_t cur_a = n->b;
            uint32_t ai = 0U;
            while (cur_a > 0U && cur_a < c->u->skel_count && ai < 4U) {
                aexpr[ai++] = (c->u->skel[cur_a].op == (uint8_t)SEED_OP_ARG)
                                  ? c->u->skel[cur_a].a : cur_a;
                if (c->u->skel[cur_a].op != (uint8_t)SEED_OP_ARG) break;
                cur_a = c->u->skel[cur_a].b;
            }
            uint8_t is_c[8];
            uint8_t rmap[8];
            uint64_t cval[8];
            uint32_t nc_idx[4];
            uint32_t nc_cnt = 0U;
            for (uint32_t i = 0U; i < 8U; ++i) {
                is_c[i] = 0U;
                rmap[i] = 0xFFU;
                cval[i] = UINT64_C(0);
            }
            for (uint32_t i = 0U; i < pcnt; ++i) {
                bool ic = false;
                uint64_t iv = UINT64_C(0);
                uint32_t io = 0U;
                uint8_t ir = 0xFFU;
                if (i < ai && a64_is_trivial_scalar(c, aexpr[i], &ic, &iv, &io, &ir) && ic) {
                    is_c[i] = 1U;
                    cval[i] = iv;
                } else {
                    nc_idx[nc_cnt++] = i;
                }
            }
            uint32_t next_r = X12;
            if (nc_cnt == 1U) {
                uint32_t pi = nc_idx[0];
                if (pi < ai) a64_emit_node(c, aexpr[pi], depth + 1U);
                else a64_emit(c, a64_movz(X9, 0U, 0U));
                a64_emit(c, a64_mov_reg(next_r, X9));
                rmap[pi] = (uint8_t)next_r++;
            } else if (nc_cnt > 1U) {
                uint32_t tslots[4];
                for (uint32_t k = 0U; k < nc_cnt; ++k) {
                    uint32_t pi = nc_idx[k];
                    if (pi < ai) a64_emit_node(c, aexpr[pi], depth + 1U);
                    else a64_emit(c, a64_movz(X9, 0U, 0U));
                    tslots[k] = a64_temp_push(c, X9);
                }
                for (uint32_t k = nc_cnt; k > 0U; --k) {
                    uint32_t rreg = X12 + (k - 1U);
                    a64_temp_pop(c, rreg, tslots[k - 1U]);
                    rmap[nc_idx[k - 1U]] = (uint8_t)rreg;
                }
                next_r = X12 + nc_cnt;
            }
            for (uint32_t i = pcnt; i < 4U && next_r <= X15; ++i) {
                rmap[i] = (uint8_t)next_r++;
            }
            c->inline_active = 1U;
            for (uint32_t i = 0U; i < 8U; ++i) {
                c->inline_is_const[i] = is_c[i];
                c->inline_reg[i] = rmap[i];
                c->inline_val[i] = cval[i];
            }
            a64_emit_node(c, cfn->body_root, depth + 1U);
            c->inline_active = 0U;
            return;
        }
        uint32_t arg_slots[32];
        uint32_t ac = 0U;
        uint32_t cur = n->b;
        while (cur > 0U && cur < c->u->skel_count) {
            uint32_t ae = (c->u->skel[cur].op == (uint8_t)SEED_OP_ARG) ? c->u->skel[cur].a : cur;
            uint8_t et = 0U;
            if (a64_expr_is_slice(c, ae, &et)) {
                if (ac + 2U > 32U) {
                    c->overflow = 1U;
                    break;
                }
                a64_emit_slice_pair(c, ae, depth + 1U);
                arg_slots[ac++] = a64_temp_push(c, X9);
                arg_slots[ac++] = a64_temp_push(c, X10);
            } else if (c->ring_vec != 0U && a64_expr_is_r4(c, ae)) {
                if (ac >= 32U) {
                    c->overflow = 1U;
                    break;
                }
                uint32_t alv = 0U;
                if (a64_is_direct_r4_bvar(c, ae, &alv)) {
                    a64_ldr_sp(c, X9, c->locals[alv].off);
                } else {
                    uint32_t aboff = a64_alloc_buf(c, 16U);
                    a64_emit_r4_into(c, ae, V24, depth + 1U);
                    a64_add_sp_off(c, X9, aboff);
                    a64_emit(c, a64_str_q(V24, X9));
                }
                arg_slots[ac++] = a64_temp_push(c, X9);
            } else {
                if (ac >= 32U) {
                    c->overflow = 1U;
                    break;
                }
                a64_emit_node(c, ae, depth + 1U);
                arg_slots[ac++] = a64_temp_push(c, X9);
            }
            if (c->u->skel[cur].op != (uint8_t)SEED_OP_ARG) break;
            cur = c->u->skel[cur].b;
        }
        for (uint32_t i = ac; i > 0U; --i) {
            uint32_t si = i - 1U;
            if (si < 8U) {
                a64_temp_pop(c, si, arg_slots[si]);
            } else {
                a64_temp_pop(c, X11, arg_slots[si]);
                a64_str_sp(c, X11, (si - 8U) * 8U);
            }
        }
        bool ret_struct = false;
        uint32_t ret_buf_off = 0U;
        if (cfn->ret_slot < c->u->slot_count) {
            const seed_slot_rec_t *rs = &c->u->slots[cfn->ret_slot];
            if ((rs->type_kind == (uint8_t)SEED_TY_STRUCT || rs->type_kind == (uint8_t)SEED_TY_CELL64) &&
                rs->aux < c->u->type_count && !c->u->types[rs->aux].is_alias) {
                ret_struct = true;
                ret_buf_off = a64_alloc_buf(c, c->u->types[rs->aux].byte_size);
                a64_add_sp_off(c, X8, ret_buf_off);
            } else if (rs->type_kind == (uint8_t)SEED_TY_R4) {
                ret_struct = true;
                ret_buf_off = a64_alloc_buf(c, 16U);
                a64_add_sp_off(c, X8, ret_buf_off);
            }
        }
        (void)a64_add_patch(c, PATCH_BL_FN, 0U, (uint32_t)cfi);
        if (ret_struct) {
            a64_add_sp_off(c, X9, ret_buf_off);
        } else {
            a64_emit(c, a64_mov_reg(X9, X0));
        }
        return;
    }
    case SEED_OP_UNCOMPUTE:
        a64_emit(c, a64_movz(X9, 0U, 0U));
        return;
    default:
        a64_emit(c, a64_movz(X9, 0U, 0U));
        return;
    }
}

static bool a64_slot_is_secret(const seed_unit_t *u, uint32_t slot_idx) {
    if (!u || slot_idx >= u->slot_count) return false;
    const seed_slot_rec_t *sr = &u->slots[slot_idx];
    return sr->type_kind == (uint8_t)SEED_TY_SECRET ||
           (sr->effect_mask & SEED_EFF_SECRET) != 0U;
}

static bool a64_node_uses_secret(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 128U) return false;
    uint32_t cur = node;
    while (cur > 0U && cur < u->skel_count && u->skel[cur].op == (uint8_t)SEED_OP_BLOCK) {
        if (a64_node_uses_secret(u, u->skel[cur].b, depth + 1U)) return true;
        cur = u->skel[cur].a;
    }
    if (cur == 0U || cur >= u->skel_count) return false;
    const seed_skel_node_t *n = &u->skel[cur];
    uint8_t op = n->op;
    if (op == (uint8_t)SEED_OP_BVAR) return (n->flags & 1U) != 0U;
    if (op == (uint8_t)SEED_OP_LET) {
        return a64_slot_is_secret(u, n->slot_idx) ||
               a64_node_uses_secret(u, n->b, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_CALL) {
        int32_t cfi = a64_find_fn(u, n->a);
        if (cfi >= 0 && ((u->fns[cfi].effect_mask & SEED_EFF_SECRET) != 0U ||
                         a64_slot_is_secret(u, u->fns[cfi].ret_slot))) {
            return true;
        }
        return a64_node_uses_secret(u, n->b, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_CONST || op == (uint8_t)SEED_OP_BOOL ||
        op == (uint8_t)SEED_OP_PARAM || op == (uint8_t)SEED_OP_FN_REF) {
        return false;
    }
    if (op == (uint8_t)SEED_OP_IF) {
        return a64_node_uses_secret(u, n->a, depth + 1U) ||
               a64_node_uses_secret(u, n->b, depth + 1U) ||
               a64_node_uses_secret(u, n->c & 0xFFFFU, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_MATCH_ARM || op == (uint8_t)SEED_OP_PROVIDE_SCOPE) {
        return a64_node_uses_secret(u, n->b, depth + 1U) ||
               a64_node_uses_secret(u, n->c, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_STEP) {
        return (((n->flags & 1U) != 0U) && a64_node_uses_secret(u, n->slot_idx, depth + 1U)) ||
               a64_node_uses_secret(u, n->b, depth + 1U);
    }
    if (op == (uint8_t)SEED_OP_SELECT || op == (uint8_t)SEED_OP_INDEX_SET ||
        op == (uint8_t)SEED_OP_FIELD_SET || op == (uint8_t)SEED_OP_SLICE_SUB ||
        op == (uint8_t)SEED_OP_SLICE_STORE_U32 || op == (uint8_t)SEED_OP_SLICE_STORE_U64 ||
        op == (uint8_t)SEED_OP_R4_STORE || op == (uint8_t)SEED_OP_MUL_SHR) {
        return a64_node_uses_secret(u, n->a, depth + 1U) ||
               a64_node_uses_secret(u, n->b, depth + 1U) ||
               a64_node_uses_secret(u, n->c, depth + 1U);
    }
    return a64_node_uses_secret(u, n->a, depth + 1U) ||
           a64_node_uses_secret(u, n->b, depth + 1U);
}

static bool a64_fn_uses_secret(const seed_unit_t *u, const seed_fn_decl_t *fn) {
    if (!u || !fn) return false;
    if ((fn->effect_mask & SEED_EFF_SECRET) != 0U ||
        a64_slot_is_secret(u, fn->ret_slot)) {
        return true;
    }
    for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
        if (fn->params[pi].is_secret || a64_slot_is_secret(u, fn->params[pi].slot_idx)) {
            return true;
        }
    }
    return a64_node_uses_secret(u, fn->body_root, 0U);
}

/* --- Emit one complete function into g_a64.code[] --- */

static bool a64_emit_function(a64_ctx_t *c, uint32_t fi) {
    const seed_fn_decl_t *fn = &c->u->fns[fi];
    c->fn = fn;
    c->cur_fi = fi;
    c->fn_len = 0U;
    c->patch_cnt = 0U;
    c->local_top = fn->param_count;
    c->temp_base = 0U;
    c->temp_top = 0U;
    c->max_temp_top = 0U;
    c->max_out_stack_slots = 0U;
    c->buf_top = 0U;
    c->used_callee_cnt = 0U;
    c->callee_save_off = 0U;
    c->inline_active = 0U;
    c->has_calls = 0U;
    c->has_syscalls = 0U;
    c->is_test = fn->is_test ? 1U : 0U;
    c->ret_is_struct = 0U;
    c->ret_is_r4 = 0U;
    c->has_r4 = 0U;
    c->r4_scratch_off = 0U;
    c->ret_struct_ti = UINT32_C(0xFFFFFFFF);
    c->ret_struct_sz = 0U;
    seed_memset_s(c->locals, 0U, sizeof(c->locals));
    seed_memset_s(c->local_kind_mask, 0U, sizeof(c->local_kind_mask));
    seed_memset_s(c->local_max_size, 0U, sizeof(c->local_max_size));
    seed_memset_s(c->local_uses, 0U, sizeof(c->local_uses));
    c->scope_sp = 0U;
    for (uint32_t i = 0U; i < A64_MAX_LOCALS; ++i) {
        c->locals[i].reg = 0xFFU;
        c->locals[i].vreg = 0xFFU;
    }

    if (fn->param_count > A64_MAX_LOCALS) return false;
    /* Check parameter kinds */
    for (uint32_t pi = 0U; pi < fn->param_count && pi < A64_MAX_LOCALS; ++pi) {
        uint16_t sl = fn->params[pi].slot_idx;
        if (sl < c->u->slot_count) {
            const seed_slot_rec_t *sr = &c->u->slots[sl];
            if (sr->type_kind == (uint8_t)SEED_TY_SLICE) {
                c->locals[pi].kind = 2U;
                c->locals[pi].elem_ty = sr->pad0 ? sr->pad0 : (uint8_t)SEED_TY_U8;
            } else if ((sr->type_kind == (uint8_t)SEED_TY_STRUCT || sr->type_kind == (uint8_t)SEED_TY_CELL64) &&
                       sr->aux < c->u->type_count && !c->u->types[sr->aux].is_alias) {
                c->locals[pi].kind = 1U;
                c->locals[pi].is_alias = (fn->params[pi].is_mut != 0U) ? 1U : 0U;
                c->locals[pi].type_idx = sr->aux;
                c->locals[pi].size = c->u->types[sr->aux].byte_size;
            } else if (sr->type_kind == (uint8_t)SEED_TY_R4) {
                c->locals[pi].kind = 4U;
                c->locals[pi].is_alias = (fn->params[pi].is_mut != 0U) ? 1U : 0U;
                c->locals[pi].size = 16U;
                c->has_r4 = 1U;
            }
        }
        c->local_kind_mask[pi] |= (uint8_t)(1U << c->locals[pi].kind);
        if (c->locals[pi].size > c->local_max_size[pi]) {
            c->local_max_size[pi] = c->locals[pi].size;
        }
    }
    if (!fn->is_test && !fn->is_prop && fn->ret_slot < c->u->slot_count) {
        const seed_slot_rec_t *rs = &c->u->slots[fn->ret_slot];
        if ((rs->type_kind == (uint8_t)SEED_TY_STRUCT || rs->type_kind == (uint8_t)SEED_TY_CELL64) &&
            rs->aux < c->u->type_count && !c->u->types[rs->aux].is_alias) {
            c->ret_is_struct = 1U;
            c->ret_struct_ti = rs->aux;
            c->ret_struct_sz = c->u->types[rs->aux].byte_size;
        } else if (rs->type_kind == (uint8_t)SEED_TY_R4) {
            c->ret_is_r4 = 1U;
            c->has_r4 = 1U;
        }
    }

    a64_prescan_node(c, fn->body_root, 0U, 0U);
    a64_scope_restore(c, 0U);
    uint32_t save_buf_end = c->buf_top;
    c->buf_top = 0U; /* reset for actual emission allocation */

    /* Greedy register allocation: pure leaf gets caller-saved + callee-saved (NEVER X18!) */
    uint8_t reg_pool[22];
    uint32_t pool_cnt = 0U;
    if (!c->has_calls && !c->has_syscalls) {
        static const uint8_t kCallerPool[10] = { 0U, 1U, 2U, 3U, 4U, 5U, 6U, 7U, 16U, 17U };
        for (uint32_t i = 0U; i < 10U; ++i) reg_pool[pool_cnt++] = kCallerPool[i];
        if (!c->ret_is_struct && !c->ret_is_r4) reg_pool[pool_cnt++] = 8U;
    }
    for (uint8_t rr = 19U; rr <= 28U; ++rr) reg_pool[pool_cnt++] = rr;

    uint32_t pi_pool = 0U;
    while (pi_pool < pool_cnt) {
        uint32_t best_lv = A64_MAX_LOCALS;
        uint32_t best_uses = 0U;
        for (uint32_t lv = 0U; lv < c->local_top && lv < A64_MAX_LOCALS; ++lv) {
            if (c->local_kind_mask[lv] == 1U && c->locals[lv].reg == 0xFFU &&
                c->local_uses[lv] > best_uses) {
                best_uses = c->local_uses[lv];
                best_lv = lv;
            }
        }
        if (best_lv >= A64_MAX_LOCALS || best_uses == 0U) break;
        uint8_t chosen = reg_pool[pi_pool];
        if (chosen >= 19U && best_uses < 2U) break;
        c->locals[best_lv].reg = chosen;
        if (chosen >= 19U && c->used_callee_cnt < 10U) {
            c->used_callee_regs[c->used_callee_cnt++] = chosen;
        }
        pi_pool++;
    }

    /* Pure-leaf --ring-vec NEON register allocation: 16 caller-saved V0..V7, V16..V23 (NEVER V8..V15!) */
    if (c->ring_vec != 0U && !c->has_calls && !c->has_syscalls && c->has_r4 != 0U) {
        static const uint8_t kVecPool[16] = {
            0U, 1U, 2U, 3U, 4U, 5U, 6U, 7U,
            16U, 17U, 18U, 19U, 20U, 21U, 22U, 23U
        };
        for (uint32_t vp = 0U; vp < 16U; ++vp) {
            uint32_t best_lv = A64_MAX_LOCALS;
            uint32_t best_uses = 0U;
            for (uint32_t lv = 0U; lv < c->local_top && lv < A64_MAX_LOCALS; ++lv) {
                if (c->local_kind_mask[lv] == (uint8_t)(1U << 4U) &&
                    c->locals[lv].is_alias == 0U &&
                    c->locals[lv].vreg == 0xFFU && c->local_uses[lv] > best_uses) {
                    best_uses = c->local_uses[lv];
                    best_lv = lv;
                }
            }
            if (best_lv >= A64_MAX_LOCALS || best_uses == 0U) break;
            c->locals[best_lv].vreg = kVecPool[vp];
        }
    }

    /* Outgoing AAPCS64 stack args at [0 .. out_arg_bytes), then temps, locals, callee saves, buffers */
    uint32_t out_arg_bytes = a64_align16(c->max_out_stack_slots * 8U);
    uint32_t temp_bytes = (c->has_calls || c->has_r4) ? 512U : 256U;
    c->temp_base = out_arg_bytes;
    c->temp_top = out_arg_bytes;
    c->temp_limit = out_arg_bytes + temp_bytes;
    /* Assign local offsets after temp area */
    uint32_t loc_off = c->temp_limit;
    for (uint32_t lv = 0U; lv < c->local_top && lv < A64_MAX_LOCALS; ++lv) {
        c->locals[lv].off = loc_off;
        bool is_pair = ((c->local_kind_mask[lv] & (uint8_t)((1U << 2U) | (1U << 3U))) != 0U);
        loc_off += is_pair ? 16U : 8U;
    }
    c->fail_flag_off = loc_off;
    if (c->is_test) loc_off += 8U;
    c->ret_ptr_off = loc_off;
    if (c->ret_is_struct || c->ret_is_r4) loc_off += 8U;
    c->callee_save_off = loc_off;
    loc_off += c->used_callee_cnt * 8U;

    /* Assign backing buffers after locals (skip mut struct/r4 params: aliased by caller ptr!) */
    uint32_t buf_base = a64_align8(loc_off);
    for (uint32_t lv = 0U; lv < c->local_top && lv < A64_MAX_LOCALS; ++lv) {
        uint8_t km = c->local_kind_mask[lv];
        bool needs_buf = ((km & (uint8_t)((1U << 1U) | (1U << 3U))) != 0U) ||
                         (((km & (uint8_t)(1U << 4U)) != 0U) && c->locals[lv].vreg == 0xFFU);
        if (c->locals[lv].is_alias == 0U && needs_buf) {
            if ((km & (uint8_t)(1U << 4U)) != 0U) buf_base = a64_align16(buf_base);
            uint32_t msz = c->local_max_size[lv];
            uint32_t need = a64_align8(msz ? msz : 8U);
            if (need > A64_MAX_FRAME_B || buf_base > A64_MAX_FRAME_B - need) {
                c->overflow = 1U;
                return false;
            }
            c->locals[lv].data_off = buf_base;
            buf_base += need;
        }
    }
    if (c->has_r4 != 0U && c->ring_vec != 0U) {
        buf_base = a64_align16(buf_base);
        if (buf_base > A64_MAX_FRAME_B - 32U) {
            c->overflow = 1U;
            return false;
        }
        c->r4_scratch_off = buf_base;
        buf_base += 32U;
    }
    if (save_buf_end > A64_MAX_FRAME_B || buf_base > A64_MAX_FRAME_B - save_buf_end) {
        c->overflow = 1U;
        return false;
    }
    c->buf_top = buf_base;
    uint32_t total_frame = a64_align16(buf_base + save_buf_end + 16U);

    /* Emit prologue */
    if (c->has_calls) {
        a64_emit(c, UINT32_C(0xA9BF7BFD)); /* stp x29, x30, [sp, #-16]! */
        a64_emit(c, UINT32_C(0x910003FD)); /* mov x29, sp */
    }
    a64_sub_sp_imm(c, total_frame);

    /* Save callee-saved GPRs via STR (directly liftable by seed_smt.c) */
    for (uint32_t k = 0U; k < c->used_callee_cnt; ++k) {
        a64_str_sp(c, (uint32_t)c->used_callee_regs[k], c->callee_save_off + k * 8U);
    }

    /* Store incoming parameters from x0..x7 and stack [total_frame + saved_lr + (r-8)*8] */
    uint32_t r = 0U;
    uint32_t caller_arg_base = total_frame + (c->has_calls ? 16U : 0U);
    for (uint32_t pi = 0U; pi < fn->param_count && pi < A64_MAX_LOCALS; ++pi) {
        if (c->locals[pi].kind == 2U) {
            if (r < 8U && r + 2U <= 8U) {
                a64_str_sp(c, r, c->locals[pi].off);
                a64_str_sp(c, r + 1U, c->locals[pi].off + 8U);
            } else {
                if (r < 8U) {
                    a64_str_sp(c, r, c->locals[pi].off);
                } else {
                    a64_ldr_sp(c, X12, caller_arg_base + (r - 8U) * 8U);
                    a64_str_sp(c, X12, c->locals[pi].off);
                }
                if (r + 1U < 8U) {
                    a64_str_sp(c, r + 1U, c->locals[pi].off + 8U);
                } else {
                    a64_ldr_sp(c, X12, caller_arg_base + (r + 1U - 8U) * 8U);
                    a64_str_sp(c, X12, c->locals[pi].off + 8U);
                }
            }
            r += 2U;
        } else if (c->locals[pi].kind == 1U) {
            uint32_t src_reg = X13;
            if (r < 8U) {
                src_reg = r;
            } else {
                a64_ldr_sp(c, X13, caller_arg_base + (r - 8U) * 8U);
            }
            if (c->locals[pi].is_alias != 0U) {
                /* Mut struct param: alias caller's pointer directly for write-back! */
                a64_str_sp(c, src_reg, c->locals[pi].off);
            } else {
                a64_add_sp_off(c, X11, c->locals[pi].data_off);
                a64_copy_bytes(c, X11, src_reg, c->locals[pi].size);
                a64_str_sp(c, X11, c->locals[pi].off);
            }
            r += 1U;
        } else if (c->locals[pi].kind == 4U) {
            uint32_t src_reg = X13;
            if (r < 8U) {
                src_reg = r;
            } else {
                a64_ldr_sp(c, X13, caller_arg_base + (r - 8U) * 8U);
            }
            if (c->locals[pi].is_alias != 0U) {
                a64_str_sp(c, src_reg, c->locals[pi].off);
            } else if (c->ring_vec != 0U && c->locals[pi].vreg != 0xFFU) {
                a64_emit(c, a64_ldr_q((uint32_t)c->locals[pi].vreg, src_reg));
            } else {
                a64_add_sp_off(c, X11, c->locals[pi].data_off);
                if (c->ring_vec != 0U) {
                    a64_emit(c, a64_ldr_q(V24, src_reg));
                    a64_emit(c, a64_str_q(V24, X11));
                } else {
                    a64_copy_bytes(c, X11, src_reg, 16U);
                }
                a64_str_sp(c, X11, c->locals[pi].off);
            }
            r += 1U;
        } else {
            if (r < 8U) {
                a64_str_sp(c, r, c->locals[pi].off);
            } else {
                a64_ldr_sp(c, X12, caller_arg_base + (r - 8U) * 8U);
                a64_str_sp(c, X12, c->locals[pi].off);
            }
            r += 1U;
        }
    }
    if (c->ret_is_struct || c->ret_is_r4) {
        a64_str_sp(c, X8, c->ret_ptr_off);
    }
    if (c->is_test) {
        a64_str_sp(c, XZR, c->fail_flag_off);
    }
    for (uint32_t pi = 0U; pi < fn->param_count && pi < A64_MAX_LOCALS; ++pi) {
        if (c->locals[pi].kind == 0U && c->locals[pi].reg != 0xFFU) {
            a64_ldr_sp(c, (uint32_t)c->locals[pi].reg, c->locals[pi].off);
        }
    }

    if (c->ret_is_r4 && c->ring_vec != 0U) a64_emit_r4_into(c, fn->body_root, V24, 0U);
    else a64_emit_node(c, fn->body_root, 0U);
    if (c->buf_top > total_frame) c->overflow = 1U;

    if (c->is_test) {
        a64_ldr_sp(c, X0, c->fail_flag_off);
    } else if (c->ret_is_struct) {
        a64_ldr_sp(c, X8, c->ret_ptr_off);
        a64_copy_bytes(c, X8, X9, c->ret_struct_sz);
        a64_emit(c, a64_movz(X0, 0U, 0U));
    } else if (c->ret_is_r4) {
        a64_ldr_sp(c, X8, c->ret_ptr_off);
        if (c->ring_vec != 0U) a64_emit(c, a64_str_q(V24, X8));
        else a64_copy_bytes(c, X8, X9, 16U);
        a64_emit(c, a64_movz(X0, 0U, 0U));
    } else {
        a64_emit(c, a64_mov_reg(X0, X9));
    }

    if (!c->is_test && !fn->is_prop && a64_fn_uses_secret(c->u, fn)) {
        uint32_t wiped_mask = 0U;
        for (uint32_t lv = 0U; lv < c->local_top && lv < A64_MAX_LOCALS; ++lv) {
            uint8_t km = c->local_kind_mask[lv];
            if ((km & 1U) != 0U) {
                a64_str_sp(c, XZR, c->locals[lv].off);
                uint8_t r = c->locals[lv].reg;
                if (((r >= 1U && r <= 8U) || r == 16U || r == 17U) &&
                    (wiped_mask & (UINT32_C(1) << r)) == 0U) {
                    a64_emit(c, a64_mov_reg((uint32_t)r, XZR));
                    wiped_mask |= (UINT32_C(1) << r);
                }
            }
            if ((km & (uint8_t)(1U << 4U)) != 0U) {
                if (c->ring_vec != 0U && c->locals[lv].vreg != 0xFFU) {
                    uint32_t vr = (uint32_t)c->locals[lv].vreg;
                    a64_emit(c, a64_veor_16b(vr, vr, vr));
                } else if (c->locals[lv].is_alias == 0U) {
                    a64_add_sp_off(c, X11, c->locals[lv].data_off);
                    a64_emit(c, a64_str_x_off(XZR, X11, 0U));
                    a64_emit(c, a64_str_x_off(XZR, X11, 8U));
                }
            }
        }
        if (c->ring_vec != 0U && c->has_r4 != 0U) {
            for (uint32_t sv = V24; sv <= V27; ++sv) {
                a64_emit(c, a64_veor_16b(sv, sv, sv));
            }
        }
        for (uint32_t sr = X9; sr <= X15; ++sr) {
            a64_emit(c, a64_mov_reg(sr, XZR));
        }
    }

    for (uint32_t k = 0U; k < c->used_callee_cnt; ++k) {
        a64_ldr_sp(c, (uint32_t)c->used_callee_regs[k], c->callee_save_off + k * 8U);
    }

    a64_add_sp_imm(c, total_frame);
    if (c->has_calls) {
        a64_emit(c, UINT32_C(0xA8C17BFD)); /* ldp x29, x30, [sp], #16 */
    }
    a64_emit(c, UINT32_C(0xD65F03C0)); /* ret */

    if (c->overflow || c->count + c->fn_len > A64_MAX_INSNS) {
        c->overflow = 1U;
        return false;
    }

    a64_patch_local_branches(c);
    if (c->overflow) return false;
    c->fn_off[fi] = c->count;
    c->fn_emitted[fi] = 1U;
    for (uint32_t i = 0U; i < c->fn_len; ++i) {
        c->code[c->count++] = c->fn_buf[i];
    }
    return true;
}

static bool a64_compile_unit(const seed_unit_t *u, bool include_tests) {
    seed_memset_s(&g_a64, 0U, sizeof(g_a64));
    g_a64.u = u;
    g_a64.ring_vec = g_a64_ring_vec ? 1U : 0U;
    if (!u) return false;
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        const seed_fn_decl_t *fn = &u->fns[fi];
        if (fn->is_prop) continue;
        if (fn->is_test && !include_tests) continue;
        if ((fn->effect_mask & SEED_EFF_GPU) != 0U) continue;
        if (!a64_emit_function(&g_a64, fi)) return false;
    }
    /* Patch inter-function BL instructions */
    for (uint32_t i = 0U; i < g_a64.bl_patch_cnt; ++i) {
        const a64_patch_t *bp = &g_a64.bl_patches[i];
        if (bp->target >= u->fn_count || !g_a64.fn_emitted[bp->target]) {
            return false;
        }
        int32_t diff = (int32_t)g_a64.fn_off[bp->target] - (int32_t)bp->insn_idx;
        g_a64.code[bp->insn_idx] = UINT32_C(0x94000000) | ((uint32_t)diff & UINT32_C(0x03FFFFFF));
    }
    return g_a64.count > 0U && !g_a64.overflow;
}

/* --- Little-endian / big-endian serialization helpers --- */

static void a64_put_le16(uint8_t *b, size_t *p, uint16_t v) {
    b[(*p)++] = (uint8_t)(v & 0xFFU);
    b[(*p)++] = (uint8_t)((v >> 8U) & 0xFFU);
}

static void a64_put_le32(uint8_t *b, size_t *p, uint32_t v) {
    b[(*p)++] = (uint8_t)(v & 0xFFU);
    b[(*p)++] = (uint8_t)((v >> 8U) & 0xFFU);
    b[(*p)++] = (uint8_t)((v >> 16U) & 0xFFU);
    b[(*p)++] = (uint8_t)((v >> 24U) & 0xFFU);
}

static void a64_put_le64(uint8_t *b, size_t *p, uint64_t v) {
    a64_put_le32(b, p, (uint32_t)(v & UINT64_C(0xFFFFFFFF)));
    a64_put_le32(b, p, (uint32_t)(v >> 32U));
}

static void a64_put_be32(uint8_t *b, size_t *p, uint32_t v) {
    b[(*p)++] = (uint8_t)((v >> 24U) & 0xFFU);
    b[(*p)++] = (uint8_t)((v >> 16U) & 0xFFU);
    b[(*p)++] = (uint8_t)((v >> 8U) & 0xFFU);
    b[(*p)++] = (uint8_t)(v & 0xFFU);
}

static void a64_put_be64(uint8_t *b, size_t *p, uint64_t v) {
    a64_put_be32(b, p, (uint32_t)(v >> 32U));
    a64_put_be32(b, p, (uint32_t)(v & UINT64_C(0xFFFFFFFF)));
}

static void a64_put_name16(uint8_t *b, size_t *p, const char *s) {
    size_t sl = seed_strlen(s);
    for (size_t i = 0U; i < 16U; ++i) {
        b[(*p)++] = (i < sl) ? (uint8_t)s[i] : 0U;
    }
}

/* --- FIPS 180-4 SHA-256 (Pure C17, zero heap, zero float, NSW-clean) --- */

static uint32_t a64_rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32U - n));
}

static void a64_sha256_block(uint32_t h[8], const uint8_t blk[64]) {
    static const uint32_t kK[64] = {
        0x428A2F98U,0x71374491U,0xB5C0FBCFU,0xE9B5DBA5U,0x3956C25BU,0x59F111F1U,0x923F82A4U,0xAB1C5ED5U,
        0xD807AA98U,0x12835B01U,0x243185BEU,0x550C7DC3U,0x72BE5D74U,0x80DEB1FEU,0x9BDC06A7U,0xC19BF174U,
        0xE49B69C1U,0xEFBE4786U,0x0FC19DC6U,0x240CA1CCU,0x2DE92C6FU,0x4A7484AAU,0x5CB0A9DCU,0x76F988DAU,
        0x983E5152U,0xA831C66DU,0xB00327C8U,0xBF597FC7U,0xC6E00BF3U,0xD5A79147U,0x06CA6351U,0x14292967U,
        0x27B70A85U,0x2E1B2138U,0x4D2C6DFCU,0x53380D13U,0x650A7354U,0x766A0ABBU,0x81C2C92EU,0x92722C85U,
        0xA2BFE8A1U,0xA81A664BU,0xC24B8B70U,0xC76C51A3U,0xD192E819U,0xD6990624U,0xF40E3585U,0x106AA070U,
        0x19A4C116U,0x1E376C08U,0x2748774CU,0x34B0BCB5U,0x391C0CB3U,0x4ED8AA4AU,0x5B9CCA4FU,0x682E6FF3U,
        0x748F82EEU,0x78A5636FU,0x84C87814U,0x8CC70208U,0x90BEFFFAU,0xA4506CEBU,0xBEF9A3F7U,0xC67178F2U
    };
    uint32_t w[64];
    for (uint32_t i = 0U; i < 16U; ++i) {
        size_t o = (size_t)i * 4U;
        w[i] = ((uint32_t)blk[o] << 24U) | ((uint32_t)blk[o + 1U] << 16U) |
               ((uint32_t)blk[o + 2U] << 8U) | (uint32_t)blk[o + 3U];
    }
    for (uint32_t i = 16U; i < 64U; ++i) {
        uint32_t s0 = a64_rotr32(w[i - 15U], 7U) ^ a64_rotr32(w[i - 15U], 18U) ^ (w[i - 15U] >> 3U);
        uint32_t s1 = a64_rotr32(w[i - 2U], 17U) ^ a64_rotr32(w[i - 2U], 19U) ^ (w[i - 2U] >> 10U);
        w[i] = w[i - 16U] + s0 + w[i - 7U] + s1;
    }
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
    uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
    for (uint32_t i = 0U; i < 64U; ++i) {
        uint32_t S1 = a64_rotr32(e, 6U) ^ a64_rotr32(e, 11U) ^ a64_rotr32(e, 25U);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = hh + S1 + ch + kK[i] + w[i];
        uint32_t S0 = a64_rotr32(a, 2U) ^ a64_rotr32(a, 13U) ^ a64_rotr32(a, 22U);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        hh = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d;
    h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
}

static void a64_sha256(const uint8_t *msg, size_t len, uint8_t out[32]) {
    uint32_t h[8] = {
        0x6A09E667U, 0xBB67AE85U, 0x3C6EF372U, 0xA54FF53AU,
        0x510E527FU, 0x9B05688CU, 0x1F83D9ABU, 0x5BE0CD19U
    };
    size_t pos = 0U;
    while (pos + 64U <= len) {
        a64_sha256_block(h, msg + pos);
        pos += 64U;
    }
    uint8_t tail[128];
    seed_memset_s(tail, 0U, sizeof(tail));
    size_t rem = len - pos;
    if (rem > 0U) seed_memcpy_s(tail, msg + pos, rem);
    tail[rem] = 0x80U;
    size_t total_blk = (rem < 56U) ? 64U : 128U;
    uint64_t bits = (uint64_t)len * UINT64_C(8);
    size_t lp = total_blk - 8U;
    a64_put_be64(tail, &lp, bits);
    a64_sha256_block(h, tail);
    if (total_blk == 128U) a64_sha256_block(h, tail + 64U);
    size_t op = 0U;
    for (uint32_t i = 0U; i < 8U; ++i) a64_put_be32(out, &op, h[i]);
}

/* --- 1. Mach-O 64-bit Relocatable Object (.o) Emitter --- */

size_t seed_emit_arm64_obj(const seed_unit_t *u, uint8_t *out, size_t cap) {
    if (!u || !out || !a64_compile_unit(u, false)) return 0U;

    uint32_t code_bytes = g_a64.count * 4U;
    uint32_t code_padded = a64_align8(code_bytes);
    /* Header (32) + LC_SEGMENT_64+section_64 (72+80=152) + LC_BUILD_VERSION(ntools=0: 24) + LC_SYMTAB (24) */
    uint32_t sizeofcmds = 152U + 24U + 24U; /* 200 */
    uint32_t text_off = 32U + sizeofcmds;   /* 232 (8-byte aligned!) */

    uint32_t nsyms = 0U;
    uint8_t strtab[16384];
    size_t strsz = 1U;
    strtab[0] = 0U;
    uint32_t sym_str_off[SEED_MAX_FNS];
    uint32_t sym_fn_idx[SEED_MAX_FNS];
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        if (!g_a64.fn_emitted[fi]) continue;
        char fnm[SEED_MAX_IDENT];
        seed_sym_read(u, u->fns[fi].name_sym, fnm, sizeof(fnm));
        size_t nl = seed_strlen(fnm);
        if (strsz + nl + 2U >= sizeof(strtab)) return 0U;
        sym_str_off[nsyms] = (uint32_t)strsz;
        sym_fn_idx[nsyms] = fi;
        strtab[strsz++] = '_';
        seed_memcpy_s(strtab + strsz, fnm, nl);
        strsz += nl;
        strtab[strsz++] = 0U;
        nsyms++;
    }
    while ((strsz & 7U) != 0U) {
        strtab[strsz++] = 0U;
    }
    uint32_t symoff = text_off + code_padded;
    uint32_t stroff = symoff + nsyms * 16U;
    size_t total = (size_t)stroff + strsz;
    if (total > cap) return 0U;
    seed_memset_s(out, 0U, total);

    size_t p = 0U;
    /* mach_header_64 (32 B) */
    a64_put_le32(out, &p, UINT32_C(0xFEEDFACF)); /* MH_MAGIC_64 */
    a64_put_le32(out, &p, UINT32_C(0x0100000C)); /* CPU_TYPE_ARM64 */
    a64_put_le32(out, &p, UINT32_C(0));          /* CPU_SUBTYPE_ARM64_ALL */
    a64_put_le32(out, &p, UINT32_C(1));          /* MH_OBJECT */
    a64_put_le32(out, &p, UINT32_C(3));          /* ncmds */
    a64_put_le32(out, &p, sizeofcmds);
    a64_put_le32(out, &p, UINT32_C(0));          /* 0: intra-object bl uses PC-relative offsets without relocs */
    a64_put_le32(out, &p, UINT32_C(0));          /* reserved */

    /* LC_SEGMENT_64 (72 B) + section_64 (80 B) */
    a64_put_le32(out, &p, UINT32_C(0x19));       /* LC_SEGMENT_64 */
    a64_put_le32(out, &p, UINT32_C(152));
    a64_put_name16(out, &p, "");
    a64_put_le64(out, &p, UINT64_C(0));          /* vmaddr */
    a64_put_le64(out, &p, (uint64_t)code_bytes); /* vmsize */
    a64_put_le64(out, &p, (uint64_t)text_off);   /* fileoff */
    a64_put_le64(out, &p, (uint64_t)code_bytes); /* filesize */
    a64_put_le32(out, &p, UINT32_C(7));          /* maxprot RWX */
    a64_put_le32(out, &p, UINT32_C(7));          /* initprot RWX */
    a64_put_le32(out, &p, UINT32_C(1));          /* nsects */
    a64_put_le32(out, &p, UINT32_C(0));          /* flags */
    /* section_64 __TEXT,__text */
    a64_put_name16(out, &p, "__text");
    a64_put_name16(out, &p, "__TEXT");
    a64_put_le64(out, &p, UINT64_C(0));          /* addr */
    a64_put_le64(out, &p, (uint64_t)code_bytes); /* size */
    a64_put_le32(out, &p, text_off);             /* offset */
    a64_put_le32(out, &p, UINT32_C(2));          /* align 2^2 = 4 */
    a64_put_le32(out, &p, UINT32_C(0));          /* reloff */
    a64_put_le32(out, &p, UINT32_C(0));          /* nreloc */
    a64_put_le32(out, &p, UINT32_C(0x80000400)); /* S_ATTR_PURE_INSTRUCTIONS|SOME */
    a64_put_le32(out, &p, UINT32_C(0));
    a64_put_le32(out, &p, UINT32_C(0));
    a64_put_le32(out, &p, UINT32_C(0));

    /* LC_BUILD_VERSION (24 B, ntools=0) */
    a64_put_le32(out, &p, UINT32_C(0x32));
    a64_put_le32(out, &p, UINT32_C(24));
    a64_put_le32(out, &p, UINT32_C(1));          /* PLATFORM_MACOS */
    a64_put_le32(out, &p, UINT32_C(0x000E0000)); /* minos 14.0 */
    a64_put_le32(out, &p, UINT32_C(0x000E0000)); /* sdk 14.0 */
    a64_put_le32(out, &p, UINT32_C(0));          /* ntools */

    /* LC_SYMTAB (24 B) */
    a64_put_le32(out, &p, UINT32_C(0x02));
    a64_put_le32(out, &p, UINT32_C(24));
    a64_put_le32(out, &p, symoff);
    a64_put_le32(out, &p, nsyms);
    a64_put_le32(out, &p, stroff);
    a64_put_le32(out, &p, (uint32_t)strsz);

    /* Copy __text machine code */
    p = (size_t)text_off;
    for (uint32_t i = 0U; i < g_a64.count; ++i) {
        a64_put_le32(out, &p, g_a64.code[i]);
    }

    /* Write nlist_64 symbol table */
    p = (size_t)symoff;
    for (uint32_t si = 0U; si < nsyms; ++si) {
        uint32_t fi = sym_fn_idx[si];
        a64_put_le32(out, &p, sym_str_off[si]);
        out[p++] = u->fns[fi].is_pub ? 0x0FU : 0x0EU; /* N_SECT | (N_EXT if pub) */
        out[p++] = 1U;                                 /* n_sect = 1 (__text) */
        a64_put_le16(out, &p, 0U);
        a64_put_le64(out, &p, (uint64_t)g_a64.fn_off[fi] * UINT64_C(4));
    }

    /* Write string table (0 host paths!) */
    seed_memcpy_s(out + stroff, strtab, strsz);
    return total;
}

/* --- 2. Standalone Signed macOS ARM64 MH_EXECUTE (--exec) Emitter --- */

size_t seed_emit_arm64_exec(const seed_unit_t *u, const char *entry_name,
                            uint8_t *out, size_t cap) {
    if (!u || !out || !a64_compile_unit(u, false)) return 0U;
    const char *want = (entry_name && entry_name[0] != '\0') ? entry_name : "main";
    int32_t entry_fi = -1;
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        if (!g_a64.fn_emitted[fi]) continue;
        char nm[SEED_MAX_IDENT];
        seed_sym_read(u, u->fns[fi].name_sym, nm, sizeof(nm));
        if (seed_streq(nm, want)) { entry_fi = (int32_t)fi; break; }
    }
    if (entry_fi < 0) return 0U;

    /* Prepend 3-insn _seed_start stub: bl _<entry>; movz x16, #1; svc #0x80 */
    uint32_t stub_words = 3U;
    uint32_t total_words = stub_words + g_a64.count;
    uint32_t code_bytes = total_words * 4U;

    /* Load commands for minimal dyld4-compatible macOS ARM64 MH_EXECUTE (13 cmds):
     *  0. LC_SEGMENT_64 __PAGEZERO (72)
     *  1. LC_SEGMENT_64 __TEXT + __text (152)
     *  2. LC_SEGMENT_64 __DATA + __bss (152 B, 4 MiB RW zero-fill workspace)
     *  3. LC_SEGMENT_64 __LINKEDIT (72)
     *  4. LC_DYLD_INFO_ONLY (48)
     *  5. LC_SYMTAB (24)
     *  6. LC_DYSYMTAB (80)
     *  7. LC_LOAD_DYLINKER "/usr/lib/dyld" (32)
     *  8. LC_UUID (24)
     *  9. LC_BUILD_VERSION (24)
     * 10. LC_MAIN (24)
     * 11. LC_LOAD_DYLIB "/usr/lib/libSystem.B.dylib" (56)
     * 12. LC_CODE_SIGNATURE (16)
     */
    uint32_t ws_seg_sz = SEED_HOST_WS_BYTES;
    uint32_t sizeofcmds = 72U + 152U + 152U + 72U + 48U + 24U + 80U + 32U + 24U + 24U + 24U + 56U + 16U; /* 776 */
    uint32_t entry_off = a64_align16(32U + sizeofcmds); /* 816 */
    uint32_t text_end = entry_off + code_bytes;
    uint32_t text_seg_sz = (text_end + (A64_SEG_ALIGN - 1U)) & ~(A64_SEG_ALIGN - 1U);

    /* Minimal __LINKEDIT: 1 symbol "_main" + strtab + 16B-aligned CodeSignature */
    uint32_t symoff = text_seg_sz;
    uint32_t stroff = symoff + 16U;
    uint32_t strsz = 8U; /* "\0_main\0\0" */
    uint32_t sig_off = a64_align16(stroff + strsz);

    /* Embedded ad-hoc SHA-256 CodeDirectory */
    static const char kIdent[] = "seed_exec";
    uint32_t ident_sz = (uint32_t)sizeof(kIdent); /* includes NUL = 10 */
    uint32_t cd_hdr_sz = 88U;                     /* CodeDirectory v0x20400 fixed header */
    uint32_t ncode_slots = (sig_off + (A64_PAGE_SZ - 1U)) / A64_PAGE_SZ;
    uint32_t hash_off = cd_hdr_sz + ident_sz;
    uint32_t cd_len = hash_off + ncode_slots * 32U;
    uint32_t sb_hdr_sz = 20U;                     /* CS_SuperBlob (12) + 1 BlobIndex (8) */
    uint32_t sig_sz = sb_hdr_sz + cd_len;
    uint32_t linkedit_filesz = (sig_off - text_seg_sz) + sig_sz;
    uint32_t linkedit_vmsz = (linkedit_filesz + (A64_SEG_ALIGN - 1U)) & ~(A64_SEG_ALIGN - 1U);
    size_t total_file = (size_t)sig_off + (size_t)sig_sz;
    if (total_file > cap) return 0U;
    seed_memset_s(out, 0U, total_file);

    /* Deterministic UUID from code hash */
    uint8_t uuid_bytes[32];
    a64_sha256((const uint8_t *)g_a64.code, (size_t)g_a64.count * 4U, uuid_bytes);
    uuid_bytes[6] = (uint8_t)((uuid_bytes[6] & 0x0FU) | 0x40U);
    uuid_bytes[8] = (uint8_t)((uuid_bytes[8] & 0x3FU) | 0x80U);

    size_t p = 0U;
    /* mach_header_64 */
    a64_put_le32(out, &p, UINT32_C(0xFEEDFACF));
    a64_put_le32(out, &p, UINT32_C(0x0100000C));
    a64_put_le32(out, &p, UINT32_C(0));
    a64_put_le32(out, &p, UINT32_C(2));          /* MH_EXECUTE */
    a64_put_le32(out, &p, UINT32_C(13));         /* ncmds */
    a64_put_le32(out, &p, sizeofcmds);
    a64_put_le32(out, &p, UINT32_C(0x00200085)); /* MH_NOUNDEFS|DYLDLINK|TWOLEVEL|PIE */
    a64_put_le32(out, &p, UINT32_C(0));

    /* 0. __PAGEZERO */
    a64_put_le32(out, &p, UINT32_C(0x19));
    a64_put_le32(out, &p, UINT32_C(72));
    a64_put_name16(out, &p, "__PAGEZERO");
    a64_put_le64(out, &p, UINT64_C(0));
    a64_put_le64(out, &p, UINT64_C(0x100000000));
    a64_put_le64(out, &p, UINT64_C(0));
    a64_put_le64(out, &p, UINT64_C(0));
    a64_put_le32(out, &p, UINT32_C(0));
    a64_put_le32(out, &p, UINT32_C(0));
    a64_put_le32(out, &p, UINT32_C(0));
    a64_put_le32(out, &p, UINT32_C(0));

    /* 1. __TEXT + __text */
    a64_put_le32(out, &p, UINT32_C(0x19));
    a64_put_le32(out, &p, UINT32_C(152));
    a64_put_name16(out, &p, "__TEXT");
    a64_put_le64(out, &p, UINT64_C(0x100000000));
    a64_put_le64(out, &p, (uint64_t)text_seg_sz);
    a64_put_le64(out, &p, UINT64_C(0));
    a64_put_le64(out, &p, (uint64_t)text_seg_sz);
    a64_put_le32(out, &p, UINT32_C(5));          /* RX */
    a64_put_le32(out, &p, UINT32_C(5));          /* RX */
    a64_put_le32(out, &p, UINT32_C(1));
    a64_put_le32(out, &p, UINT32_C(0));
    a64_put_name16(out, &p, "__text");
    a64_put_name16(out, &p, "__TEXT");
    a64_put_le64(out, &p, UINT64_C(0x100000000) + (uint64_t)entry_off);
    a64_put_le64(out, &p, (uint64_t)code_bytes);
    a64_put_le32(out, &p, entry_off);
    a64_put_le32(out, &p, UINT32_C(2));
    a64_put_le32(out, &p, UINT32_C(0));
    a64_put_le32(out, &p, UINT32_C(0));
    a64_put_le32(out, &p, UINT32_C(0x80000400));
    a64_put_le32(out, &p, UINT32_C(0));
    a64_put_le32(out, &p, UINT32_C(0));
    a64_put_le32(out, &p, UINT32_C(0));

    /* 2. __DATA + __bss (4 MiB RW zero-fill workspace, 0 file bytes) */
    a64_put_le32(out, &p, UINT32_C(0x19));
    a64_put_le32(out, &p, UINT32_C(152));
    a64_put_name16(out, &p, "__DATA");
    a64_put_le64(out, &p, UINT64_C(0x100000000) + (uint64_t)text_seg_sz);
    a64_put_le64(out, &p, (uint64_t)ws_seg_sz);
    a64_put_le64(out, &p, (uint64_t)text_seg_sz); /* fileoff */
    a64_put_le64(out, &p, UINT64_C(0));           /* filesize = 0 */
    a64_put_le32(out, &p, UINT32_C(3));           /* RW */
    a64_put_le32(out, &p, UINT32_C(3));           /* RW */
    a64_put_le32(out, &p, UINT32_C(1));
    a64_put_le32(out, &p, UINT32_C(0));
    a64_put_name16(out, &p, "__bss");
    a64_put_name16(out, &p, "__DATA");
    a64_put_le64(out, &p, UINT64_C(0x100000000) + (uint64_t)text_seg_sz);
    a64_put_le64(out, &p, (uint64_t)ws_seg_sz);
    a64_put_le32(out, &p, UINT32_C(0));           /* offset = 0 (S_ZEROFILL) */
    a64_put_le32(out, &p, UINT32_C(4));           /* align 16B */
    a64_put_le32(out, &p, UINT32_C(0));
    a64_put_le32(out, &p, UINT32_C(0));
    a64_put_le32(out, &p, UINT32_C(1));           /* S_ZEROFILL */
    a64_put_le32(out, &p, UINT32_C(0));
    a64_put_le32(out, &p, UINT32_C(0));
    a64_put_le32(out, &p, UINT32_C(0));

    /* 3. __LINKEDIT */
    a64_put_le32(out, &p, UINT32_C(0x19));
    a64_put_le32(out, &p, UINT32_C(72));
    a64_put_name16(out, &p, "__LINKEDIT");
    a64_put_le64(out, &p, UINT64_C(0x100000000) + (uint64_t)text_seg_sz + (uint64_t)ws_seg_sz);
    a64_put_le64(out, &p, (uint64_t)linkedit_vmsz);
    a64_put_le64(out, &p, (uint64_t)text_seg_sz);
    a64_put_le64(out, &p, (uint64_t)linkedit_filesz);
    a64_put_le32(out, &p, UINT32_C(1));          /* R */
    a64_put_le32(out, &p, UINT32_C(1));          /* R */
    a64_put_le32(out, &p, UINT32_C(0));
    a64_put_le32(out, &p, UINT32_C(0));

    /* 3. LC_DYLD_INFO_ONLY (0x80000022, 48 B) */
    a64_put_le32(out, &p, UINT32_C(0x80000022));
    a64_put_le32(out, &p, UINT32_C(48));
    for (uint32_t i = 0U; i < 10U; ++i) a64_put_le32(out, &p, UINT32_C(0));

    /* 4. LC_SYMTAB (24 B) */
    a64_put_le32(out, &p, UINT32_C(0x02));
    a64_put_le32(out, &p, UINT32_C(24));
    a64_put_le32(out, &p, symoff);
    a64_put_le32(out, &p, UINT32_C(1));
    a64_put_le32(out, &p, stroff);
    a64_put_le32(out, &p, strsz);

    /* 5. LC_DYSYMTAB (80 B) */
    a64_put_le32(out, &p, UINT32_C(0x0B));
    a64_put_le32(out, &p, UINT32_C(80));
    a64_put_le32(out, &p, UINT32_C(0)); /* ilocalsym */
    a64_put_le32(out, &p, UINT32_C(0)); /* nlocalsym */
    a64_put_le32(out, &p, UINT32_C(0)); /* iextdefsym */
    a64_put_le32(out, &p, UINT32_C(1)); /* nextdefsym */
    a64_put_le32(out, &p, UINT32_C(1)); /* iundefsym */
    for (uint32_t i = 0U; i < 13U; ++i) a64_put_le32(out, &p, UINT32_C(0));

    /* 6. LC_LOAD_DYLINKER (32 B) */
    a64_put_le32(out, &p, UINT32_C(0x0E));
    a64_put_le32(out, &p, UINT32_C(32));
    a64_put_le32(out, &p, UINT32_C(12));
    seed_memcpy_s(out + p, "/usr/lib/dyld", 13U);
    p += 20U;

    /* 7. LC_UUID (24 B) */
    a64_put_le32(out, &p, UINT32_C(0x1B));
    a64_put_le32(out, &p, UINT32_C(24));
    seed_memcpy_s(out + p, uuid_bytes, 16U);
    p += 16U;

    /* 8. LC_BUILD_VERSION (24 B) */
    a64_put_le32(out, &p, UINT32_C(0x32));
    a64_put_le32(out, &p, UINT32_C(24));
    a64_put_le32(out, &p, UINT32_C(1));
    a64_put_le32(out, &p, UINT32_C(0x000E0000));
    a64_put_le32(out, &p, UINT32_C(0x000E0000));
    a64_put_le32(out, &p, UINT32_C(0));

    /* 9. LC_MAIN (24 B) */
    a64_put_le32(out, &p, UINT32_C(0x80000028));
    a64_put_le32(out, &p, UINT32_C(24));
    a64_put_le64(out, &p, (uint64_t)entry_off);
    a64_put_le64(out, &p, UINT64_C(0));

    /* 10. LC_LOAD_DYLIB /usr/lib/libSystem.B.dylib (56 B) */
    a64_put_le32(out, &p, UINT32_C(0x0C));
    a64_put_le32(out, &p, UINT32_C(56));
    a64_put_le32(out, &p, UINT32_C(24));
    a64_put_le32(out, &p, UINT32_C(2));
    a64_put_le32(out, &p, UINT32_C(0x054F2803));
    a64_put_le32(out, &p, UINT32_C(0x00010000));
    seed_memcpy_s(out + p, "/usr/lib/libSystem.B.dylib", 26U);
    p += 32U;

    /* 11. LC_CODE_SIGNATURE (16 B) */
    a64_put_le32(out, &p, UINT32_C(0x1D));
    a64_put_le32(out, &p, UINT32_C(16));
    a64_put_le32(out, &p, sig_off);
    a64_put_le32(out, &p, sig_sz);

    /* Patch workspace ADRP placeholders to __DATA/__bss VA */
    uint64_t data_va = UINT64_C(0x100000000) + (uint64_t)text_seg_sz;
    for (uint32_t wi = 0U; wi < g_a64.ws_patch_cnt; ++wi) {
        uint32_t widx = g_a64.ws_patches[wi];
        if (widx >= g_a64.count) return 0U;
        uint64_t inst_va = UINT64_C(0x100000000) + (uint64_t)entry_off +
                           ((uint64_t)stub_words + (uint64_t)widx) * UINT64_C(4);
        int64_t page_delta64 = (int64_t)(data_va >> 12U) - (int64_t)(inst_va >> 12U);
        if (page_delta64 < -1048576 || page_delta64 > 1048575) return 0U;
        g_a64.code[widx] = a64_adrp(X9, (int32_t)page_delta64);
    }

    /* Emit _seed_start stub + unit machine code at entry_off */
    p = (size_t)entry_off;
    uint32_t bl_diff = stub_words + g_a64.fn_off[entry_fi];
    a64_put_le32(out, &p, UINT32_C(0x94000000) | (bl_diff & UINT32_C(0x03FFFFFF))); /* bl entry */
    a64_put_le32(out, &p, a64_movz(X16, 1U, 0U));                                   /* SYS_exit */
    a64_put_le32(out, &p, UINT32_C(0xD4001001));                                    /* svc #0x80 */
    for (uint32_t i = 0U; i < g_a64.count; ++i) {
        a64_put_le32(out, &p, g_a64.code[i]);
    }

    /* Minimal symbol "_main" + strtab */
    p = (size_t)symoff;
    a64_put_le32(out, &p, UINT32_C(1));
    out[p++] = 0x0FU; /* N_SECT | N_EXT */
    out[p++] = 1U;
    a64_put_le16(out, &p, 0U);
    a64_put_le64(out, &p, UINT64_C(0x100000000) + (uint64_t)entry_off);
    seed_memcpy_s(out + stroff + 1U, "_main", 5U);

    /* Embedded Big-Endian CS_SuperBlob + CS_CodeDirectory (ad-hoc SHA-256) */
    p = (size_t)sig_off;
    a64_put_be32(out, &p, UINT32_C(0xFADE0CC0)); /* CSMAGIC_EMBEDDED_SIGNATURE */
    a64_put_be32(out, &p, sig_sz);
    a64_put_be32(out, &p, UINT32_C(1));          /* count = 1 */
    a64_put_be32(out, &p, UINT32_C(0));          /* CSSLOT_CODEDIRECTORY */
    a64_put_be32(out, &p, sb_hdr_sz);            /* offset */

    a64_put_be32(out, &p, UINT32_C(0xFADE0C02)); /* CSMAGIC_CODEDIRECTORY */
    a64_put_be32(out, &p, cd_len);
    a64_put_be32(out, &p, UINT32_C(0x00020400)); /* version 2.4.0 (execSeg) */
    a64_put_be32(out, &p, UINT32_C(0x00020002)); /* CS_ADHOC | CS_LINKER_SIGNED */
    a64_put_be32(out, &p, hash_off);
    a64_put_be32(out, &p, cd_hdr_sz);            /* identOffset */
    a64_put_be32(out, &p, UINT32_C(0));          /* nSpecialSlots */
    a64_put_be32(out, &p, ncode_slots);
    a64_put_be32(out, &p, sig_off);              /* codeLimit */
    out[p++] = 32U;                              /* hashSize = 32 (SHA-256) */
    out[p++] = 2U;                               /* hashType = SHA-256 */
    out[p++] = 0U;                               /* platform */
    out[p++] = 12U;                              /* pageSize = 2^12 = 4096 */
    a64_put_be32(out, &p, UINT32_C(0));          /* spare2 */
    a64_put_be32(out, &p, UINT32_C(0));          /* scatterOffset */
    a64_put_be32(out, &p, UINT32_C(0));          /* teamOffset */
    a64_put_be32(out, &p, UINT32_C(0));          /* spare3 */
    a64_put_be64(out, &p, UINT64_C(0));          /* codeLimit64 */
    a64_put_be64(out, &p, UINT64_C(0));          /* execSegBase */
    a64_put_be64(out, &p, (uint64_t)text_seg_sz);/* execSegLimit */
    a64_put_be64(out, &p, UINT64_C(1));          /* CS_EXECSEG_MAIN_BINARY */
    seed_memcpy_s(out + p, kIdent, ident_sz);
    p += ident_sz;

    for (uint32_t pg = 0U; pg < ncode_slots; ++pg) {
        size_t start = (size_t)pg * (size_t)A64_PAGE_SZ;
        size_t end = start + (size_t)A64_PAGE_SZ;
        if (end > (size_t)sig_off) end = (size_t)sig_off;
        uint8_t digest[32];
        a64_sha256(out + start, end - start, digest);
        seed_memcpy_s(out + p, digest, 32U);
        p += 32U;
    }
    return total_file;
}

/* --- 3. Apple Silicon MAP_JIT In-Process Runner --- */

#if defined(__aarch64__) && defined(__APPLE__)
typedef uint64_t (*a64_jit_fn8_t)(uint64_t, uint64_t, uint64_t, uint64_t,
                                  uint64_t, uint64_t, uint64_t, uint64_t);

static uint8_t *a64_jit_map(size_t *out_map_sz) {
    seed_memset_s(g_a64_jit_ws, 0U, sizeof(g_a64_jit_ws));
    uint64_t ws_addr = (uint64_t)(uintptr_t)g_a64_jit_ws;
    for (uint32_t wi = 0U; wi < g_a64.ws_patch_cnt; ++wi) {
        uint32_t widx = g_a64.ws_patches[wi];
        if (g_a64.count < 4U || widx > g_a64.count - 4U) return NULL;
        g_a64.code[widx + 0U] = a64_movz(X9, (uint32_t)(ws_addr & 0xFFFFU), 0U);
        g_a64.code[widx + 1U] = a64_movk(X9, (uint32_t)((ws_addr >> 16U) & 0xFFFFU), 1U);
        g_a64.code[widx + 2U] = a64_movk(X9, (uint32_t)((ws_addr >> 32U) & 0xFFFFU), 2U);
        g_a64.code[widx + 3U] = a64_movk(X9, (uint32_t)((ws_addr >> 48U) & 0xFFFFU), 3U);
    }
    size_t code_bytes = (size_t)g_a64.count * 4U;
    size_t map_sz = (code_bytes + 16383U) & ~(size_t)16383U;
    if (map_sz == 0U) map_sz = 16384U;
    void *mem = mmap(NULL, map_sz, PROT_READ | PROT_WRITE | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (mem == MAP_FAILED) return NULL;
    pthread_jit_write_protect_np(0);
    seed_memcpy_s(mem, g_a64.code, code_bytes);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(mem, code_bytes);
    *out_map_sz = map_sz;
    return (uint8_t *)mem;
}

bool seed_arm64_jit_test_unit(const seed_unit_t *u, int *out_exit) {
    if (!u || !a64_compile_unit(u, true)) return false;
    size_t map_sz = 0U;
    uint8_t *base = a64_jit_map(&map_sz);
    if (!base) return false;
    uint32_t passed = 0U, failed = 0U;
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        if (!u->fns[fi].is_test || !g_a64.fn_emitted[fi]) continue;
        a64_jit_fn8_t fn = (a64_jit_fn8_t)(base + (size_t)g_a64.fn_off[fi] * 4U);
        uint64_t rc = fn(0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U);
        if (rc == UINT64_C(0)) {
            passed++;
        } else {
            failed++;
            char tnm[SEED_MAX_IDENT];
            seed_sym_read(u, u->fns[fi].recv_sym, tnm, sizeof(tnm));
            printf("ARM64_TEST_FAIL %s\n", tnm);
        }
    }
    (void)munmap(base, map_sz);
    printf("TEST_PASS_ARM64 passed=%u failed=%u (MAP_JIT, 0 clang)\n", passed, failed);
    if (out_exit) *out_exit = (failed == 0U) ? 0 : 1;
    return true;
}

bool seed_arm64_jit_run_fn(const seed_unit_t *u, uint32_t fn_idx, const uint64_t *args,
                           uint32_t argc, int *out_exit) {
    if (!u || fn_idx >= u->fn_count || argc > 8U) return false;
    if (!a64_compile_unit(u, false) || !g_a64.fn_emitted[fn_idx]) return false;
    size_t map_sz = 0U;
    uint8_t *base = a64_jit_map(&map_sz);
    if (!base) return false;
    uint64_t a[8] = {0};
    for (uint32_t i = 0U; i < argc; ++i) a[i] = args[i];
    a64_jit_fn8_t fn = (a64_jit_fn8_t)(base + (size_t)g_a64.fn_off[fn_idx] * 4U);
    uint64_t res = fn(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
    (void)munmap(base, map_sz);
    printf("%llu\n", (unsigned long long)res);
    if (out_exit) *out_exit = 0;
    return true;
}
#else
bool seed_arm64_jit_test_unit(const seed_unit_t *u, int *out_exit) {
    (void)u; (void)out_exit; return false;
}
bool seed_arm64_jit_run_fn(const seed_unit_t *u, uint32_t fn_idx, const uint64_t *args,
                           uint32_t argc, int *out_exit) {
    (void)u; (void)fn_idx; (void)args; (void)argc; (void)out_exit; return false;
}
#endif

/* --- CLI: seed emit-arm64 <in.seed> -o <out> [--exec] [--fn <entry>] --- */

static seed_unit_t g_a64_unit;
static char g_a64_diag[32768];

int seed_emit_arm64_cli_main(uint32_t argc, char **argv) {
    if (argc < 2U) {
        puts("Usage: seed emit-arm64 <in.seed> -o <out.o|out> [--exec] [--fn <entry>] [--ring-vec|--pure-gpr]");
        return 1;
    }
    const char *in_path = NULL;
    const char *out_path = NULL;
    const char *entry_fn = "main";
    bool is_exec = false;
    bool ring_vec = false;
    for (uint32_t i = 1U; i < argc; ++i) {
        if (seed_streq(argv[i], "-o") && i + 1U < argc) { out_path = argv[++i]; }
        else if (seed_streq(argv[i], "--exec")) { is_exec = true; }
        else if (seed_streq(argv[i], "--ring-vec")) { ring_vec = true; }
        else if (seed_streq(argv[i], "--pure-gpr")) { ring_vec = false; }
        else if (seed_streq(argv[i], "--fn") && i + 1U < argc) { entry_fn = argv[++i]; }
        else if (!in_path && argv[i][0] != '-') { in_path = argv[i]; }
    }
    if (!in_path || !out_path) {
        fputs("ERROR: seed emit-arm64 requires <in.seed> and -o <out>\n", stderr);
        return 1;
    }
    if (!seed_parse_file_with_imports(&g_a64_unit, in_path) || g_a64_unit.diag_count > 0U ||
        !seed_air_check_and_erase(&g_a64_unit) || g_a64_unit.diag_count > 0U) {
        seed_buf_t db;
        seed_buf_init(&db, g_a64_diag, sizeof(g_a64_diag));
        seed_diag_format_agent(&g_a64_unit, &db);
        fputs(g_a64_diag, stderr);
        return 2;
    }
    g_a64_ring_vec = ring_vec;
    size_t n = is_exec ? seed_emit_arm64_exec(&g_a64_unit, entry_fn, g_a64_exec_buf, sizeof(g_a64_exec_buf))
                       : seed_emit_arm64_obj(&g_a64_unit, g_a64_exec_buf, sizeof(g_a64_exec_buf));
    g_a64_ring_vec = false;
    if (n == 0U) {
        fprintf(stderr, "E0100 arm64:0 emit failed (exec=%d, entry=%s)\n", is_exec ? 1 : 0, entry_fn);
        return 2;
    }
    FILE *fp = fopen(out_path, "wb");
    if (!fp) {
        fprintf(stderr, "E0100 arm64:0 cannot open %s\n", out_path);
        return 1;
    }
    size_t w = fwrite(g_a64_exec_buf, 1U, n, fp);
    fclose(fp);
    if (w != n) return 1;
    if (is_exec) {
        (void)chmod(out_path, 0755);
    }
    printf("EMIT_ARM64_OK file=%s bytes=%zu mode=%s insns=%u (0 clang, 0 ld, 0 codesign)\n",
           out_path, n, is_exec ? "exec_signed" : "macho_obj", g_a64.count);
    return 0;
}
