/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include <stdlib.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#include "seed_common.h"

/* ============================================================================
 * SEED_SMT — Zero-Heap SMT-LIB2 (QF_BV) Universal Prover & Translation
 *            Validation Engine (Seed v2.2)
 * ============================================================================
 * Capabilities:
 *   1. Exact 64-bit QF_BV symbolic encoding of Seed SDAG (incl. sat+/sat-,
 *      ashr, sym_shr, true 128-bit magnitude mul_shr, clz, ctz, popcnt,
 *      rotl/rotr, select/mux, if/match, bounded step(N<=64), struct/cell64).
 *   2. Independent raw WebAssembly 1.0 binary symbolic lifter (decodes the
 *      emitted .wasm bytes directly, including internal helper bodies).
 *   3. `seed prove <in.seed>`: universal ∀ property proofs via Z3 QF_BV.
 *   4. `seed verify-tv <in.seed> [--asm]`: full vertical TV chain:
 *        SDAG == E-Graph Opt == Raw WASM Binary (== ARM64 -O2 ASM via auditor refine).
 *   5. `seed_smt_verify_egraph_equiv`: compiler-internal TV hook for `seed opt --verify-smt`.
 *
 * Strictly zero heap, unsigned counters/indices (NSW findings=0).
 * ============================================================================ */

#define SMT_BUF_CAP       (524288U)
#define SMT_WASM_CAP      (262144U)
#define SMT_MAX_VARS      (96U)
#define SMT_MAX_ASSERTS   (64U)
#define SMT_MAX_STEP_UNR  (64U)
#define SMT_MAX_CALL_DEP  (16U)
#define SMT_MAX_WASM_FNS  (256U)
#define SMT_MAX_WSTACK    (128U)
#define SMT_MAX_WFRAMES   (32U)

typedef struct {
    bool is_struct;
    uint32_t struct_ti;
    uint32_t id;                      /* SMT BV64 node id when scalar */
    uint32_t fields[SEED_MAX_FIELDS]; /* SMT BV64 node ids when struct */
} smt_val_t;

typedef struct {
    uint32_t guard_bool; /* SMT Bool node id */
    uint32_t lhs_id;
    uint32_t rhs_id;
} smt_assert_t;

typedef struct {
    seed_buf_t sb;
    uint32_t next_id;
    uint32_t next_bid;
    uint32_t assert_cnt;
    smt_assert_t asserts[SMT_MAX_ASSERTS];
    bool collect_asserts;
} smt_ctx_t;

static char g_smt_buf[SMT_BUF_CAP];
static char g_smt_aux[SEED_MAX_SRC];
static char g_smt_lean[SEED_MAX_SRC];
static uint8_t g_smt_wasm[SMT_WASM_CAP];
static seed_unit_t g_smt_unit;
static seed_unit_t g_smt_unit2;
static smt_ctx_t g_smt_ctx;

/* --- SMT-LIB2 SSA Builders (linear size, zero expression blowup) --- */

#define SMT_POOL_CAP      (256U)
static smt_val_t g_smt_pool[SMT_POOL_CAP][SMT_MAX_VARS];
static uint32_t g_smt_pool_top = 0U;

static smt_val_t *smt_pool_alloc(void) {
    if (g_smt_pool_top >= SMT_POOL_CAP) return NULL;
    return g_smt_pool[g_smt_pool_top++];
}

static void smt_init(smt_ctx_t *c) {
    seed_buf_init(&c->sb, g_smt_buf, sizeof(g_smt_buf));
    c->next_id = 0U;
    c->next_bid = 0U;
    c->assert_cnt = 0U;
    c->collect_asserts = false;
    g_smt_pool_top = 0U;
    seed_buf_puts(&c->sb,
        "(set-logic QF_BV)\n"
        "(define-fun bv_mask_sh ((k (_ BitVec 64))) (_ BitVec 64) (bvand k #x000000000000003f))\n"
        "(define-fun seed_sat_add ((a (_ BitVec 64)) (b (_ BitVec 64))) (_ BitVec 64)\n"
        "  (let ((s (bvadd a b)) (sg #x8000000000000000))\n"
        "    (let ((ovf (bvand (bvand (bvnot (bvxor a b)) (bvxor a s)) sg)))\n"
        "      (ite (not (= ovf #x0000000000000000))\n"
        "           (ite (not (= (bvand a sg) #x0000000000000000)) sg #x7fffffffffffffff)\n"
        "           s))))\n"
        "(define-fun seed_sat_sub ((a (_ BitVec 64)) (b (_ BitVec 64))) (_ BitVec 64)\n"
        "  (let ((d (bvsub a b)) (sg #x8000000000000000))\n"
        "    (let ((ovf (bvand (bvand (bvxor a b) (bvxor a d)) sg)))\n"
        "      (ite (not (= ovf #x0000000000000000))\n"
        "           (ite (not (= (bvand a sg) #x0000000000000000)) sg #x7fffffffffffffff)\n"
        "           d))))\n"
        "(define-fun seed_ashr ((x (_ BitVec 64)) (k (_ BitVec 64))) (_ BitVec 64)\n"
        "  (bvashr x (bv_mask_sh k)))\n"
        "(define-fun seed_sym_shr ((x (_ BitVec 64)) (k (_ BitVec 64))) (_ BitVec 64)\n"
        "  (let ((s (bv_mask_sh k)) (is_neg (bvlshr x #x000000000000003f)))\n"
        "    (let ((mag (ite (not (= is_neg #x0000000000000000)) (bvneg x) x))\n"
        "          (half (ite (not (= s #x0000000000000000)) (bvshl #x0000000000000001 (bvand (bvsub s #x0000000000000001) #x000000000000003f)) #x0000000000000000)))\n"
        "      (let ((res (bvlshr (bvadd mag half) s)))\n"
        "        (ite (not (= is_neg #x0000000000000000)) (bvneg res) res)))))\n"
        "(define-fun seed_mul_shr ((a (_ BitVec 64)) (b (_ BitVec 64)) (k (_ BitVec 64))) (_ BitVec 64)\n"
        "  (let ((na (bvlshr a #x000000000000003f)) (nb (bvlshr b #x000000000000003f)))\n"
        "    (let ((neg (bvxor na nb))\n"
        "          (ma (ite (not (= na #x0000000000000000)) (bvneg a) a))\n"
        "          (mb (ite (not (= nb #x0000000000000000)) (bvneg b) b))\n"
        "          (s (bvand k #x000000000000007f)))\n"
        "      (let ((prod (bvmul ((_ zero_extend 64) ma) ((_ zero_extend 64) mb))))\n"
        "        (let ((mag ((_ extract 63 0) (bvlshr prod ((_ zero_extend 64) s)))))\n"
        "          (ite (not (= neg #x0000000000000000)) (bvneg mag) mag))))))\n"
        "(define-fun seed_rotl ((x (_ BitVec 64)) (k (_ BitVec 64))) (_ BitVec 64)\n"
        "  (let ((s (bv_mask_sh k)))\n"
        "    (bvor (bvshl x s) (bvlshr x (bvand (bvsub #x0000000000000040 s) #x000000000000003f)))))\n"
        "(define-fun seed_rotr ((x (_ BitVec 64)) (k (_ BitVec 64))) (_ BitVec 64)\n"
        "  (let ((s (bv_mask_sh k)))\n"
        "    (bvor (bvlshr x s) (bvshl x (bvand (bvsub #x0000000000000040 s) #x000000000000003f)))))\n"
        "(define-fun seed_clz ((x (_ BitVec 64))) (_ BitVec 64)\n"
        "  (ite (= x #x0000000000000000) #x0000000000000040\n"
        "    (let ((n0 #x0000000000000000))\n"
        "      (let ((c1 (= (bvand x #xffffffff00000000) #x0000000000000000)))\n"
        "        (let ((x1 (ite c1 (bvshl x #x0000000000000020) x)) (n1 (ite c1 (bvadd n0 #x0000000000000020) n0)))\n"
        "          (let ((c2 (= (bvand x1 #xffff000000000000) #x0000000000000000)))\n"
        "            (let ((x2 (ite c2 (bvshl x1 #x0000000000000010) x1)) (n2 (ite c2 (bvadd n1 #x0000000000000010) n1)))\n"
        "              (let ((c3 (= (bvand x2 #xff00000000000000) #x0000000000000000)))\n"
        "                (let ((x3 (ite c3 (bvshl x2 #x0000000000000008) x2)) (n3 (ite c3 (bvadd n2 #x0000000000000008) n2)))\n"
        "                  (let ((c4 (= (bvand x3 #xf000000000000000) #x0000000000000000)))\n"
        "                    (let ((x4 (ite c4 (bvshl x3 #x0000000000000004) x3)) (n4 (ite c4 (bvadd n3 #x0000000000000004) n3)))\n"
        "                      (let ((c5 (= (bvand x4 #xc000000000000000) #x0000000000000000)))\n"
        "                        (let ((x5 (ite c5 (bvshl x4 #x0000000000000002) x4)) (n5 (ite c5 (bvadd n4 #x0000000000000002) n4)))\n"
        "                          (ite (= (bvand x5 #x8000000000000000) #x0000000000000000) (bvadd n5 #x0000000000000001) n5))))))))))))))\n"
        "(define-fun seed_ctz ((x (_ BitVec 64))) (_ BitVec 64)\n"
        "  (ite (= x #x0000000000000000) #x0000000000000040\n"
        "    (let ((n0 #x0000000000000000))\n"
        "      (let ((c1 (= (bvand x #x00000000ffffffff) #x0000000000000000)))\n"
        "        (let ((x1 (ite c1 (bvlshr x #x0000000000000020) x)) (n1 (ite c1 (bvadd n0 #x0000000000000020) n0)))\n"
        "          (let ((c2 (= (bvand x1 #x000000000000ffff) #x0000000000000000)))\n"
        "            (let ((x2 (ite c2 (bvlshr x1 #x0000000000000010) x1)) (n2 (ite c2 (bvadd n1 #x0000000000000010) n1)))\n"
        "              (let ((c3 (= (bvand x2 #x00000000000000ff) #x0000000000000000)))\n"
        "                (let ((x3 (ite c3 (bvlshr x2 #x0000000000000008) x2)) (n3 (ite c3 (bvadd n2 #x0000000000000008) n2)))\n"
        "                  (let ((c4 (= (bvand x3 #x000000000000000f) #x0000000000000000)))\n"
        "                    (let ((x4 (ite c4 (bvlshr x3 #x0000000000000004) x3)) (n4 (ite c4 (bvadd n3 #x0000000000000004) n3)))\n"
        "                      (let ((c5 (= (bvand x4 #x0000000000000003) #x0000000000000000)))\n"
        "                        (let ((x5 (ite c5 (bvlshr x4 #x0000000000000002) x4)) (n5 (ite c5 (bvadd n4 #x0000000000000002) n4)))\n"
        "                          (ite (= (bvand x5 #x0000000000000001) #x0000000000000000) (bvadd n5 #x0000000000000001) n5))))))))))))))\n"
        "(define-fun seed_popcnt ((x (_ BitVec 64))) (_ BitVec 64)\n"
        "  (let ((x1 (bvsub x (bvand (bvlshr x #x0000000000000001) #x5555555555555555))))\n"
        "    (let ((x2 (bvadd (bvand x1 #x3333333333333333) (bvand (bvlshr x1 #x0000000000000002) #x3333333333333333))))\n"
        "      (let ((x3 (bvand (bvadd x2 (bvlshr x2 #x0000000000000004)) #x0f0f0f0f0f0f0f0f)))\n"
        "        (bvlshr (bvmul x3 #x0101010101010101) #x0000000000000038)))))\n\n");
}

static void smt_put_hex64(seed_buf_t *b, uint64_t v) {
    static const char kHex[17] = "0123456789abcdef";
    seed_buf_puts(b, "#x");
    for (int i = 15; i >= 0; --i) {
        seed_buf_putc(b, kHex[(v >> (uint32_t)(i * 4)) & 0xFU]);
    }
}

static void smt_put_s(seed_buf_t *b, uint32_t id) {
    seed_buf_putc(b, 's');
    seed_buf_put_u64(b, (uint64_t)id);
}

static void smt_put_b(seed_buf_t *b, uint32_t bid) {
    seed_buf_putc(b, 'b');
    seed_buf_put_u64(b, (uint64_t)bid);
}

static uint32_t smt_new_param(smt_ctx_t *c, uint32_t idx) {
    uint32_t id = c->next_id++;
    seed_buf_puts(&c->sb, "(declare-const ");
    smt_put_s(&c->sb, id);
    seed_buf_puts(&c->sb, " (_ BitVec 64)) ; p");
    seed_buf_put_u64(&c->sb, (uint64_t)idx);
    seed_buf_putc(&c->sb, '\n');
    return id;
}

static uint32_t smt_const(smt_ctx_t *c, uint64_t v) {
    uint32_t id = c->next_id++;
    seed_buf_puts(&c->sb, "(define-const ");
    smt_put_s(&c->sb, id);
    seed_buf_puts(&c->sb, " (_ BitVec 64) ");
    smt_put_hex64(&c->sb, v);
    seed_buf_puts(&c->sb, ")\n");
    return id;
}

static uint32_t smt_bool_const(smt_ctx_t *c, bool v) {
    uint32_t bid = c->next_bid++;
    seed_buf_puts(&c->sb, "(define-const ");
    smt_put_b(&c->sb, bid);
    seed_buf_puts(&c->sb, v ? " Bool true)\n" : " Bool false)\n");
    return bid;
}

static uint32_t smt_bool_op2(smt_ctx_t *c, const char *op, uint32_t a, uint32_t b) {
    uint32_t bid = c->next_bid++;
    seed_buf_puts(&c->sb, "(define-const ");
    smt_put_b(&c->sb, bid);
    seed_buf_puts(&c->sb, " Bool (");
    seed_buf_puts(&c->sb, op);
    seed_buf_putc(&c->sb, ' ');
    smt_put_b(&c->sb, a);
    seed_buf_putc(&c->sb, ' ');
    smt_put_b(&c->sb, b);
    seed_buf_puts(&c->sb, "))\n");
    return bid;
}

static uint32_t smt_bool_not(smt_ctx_t *c, uint32_t a) {
    uint32_t bid = c->next_bid++;
    seed_buf_puts(&c->sb, "(define-const ");
    smt_put_b(&c->sb, bid);
    seed_buf_puts(&c->sb, " Bool (not ");
    smt_put_b(&c->sb, a);
    seed_buf_puts(&c->sb, "))\n");
    return bid;
}

static uint32_t smt_bool_nz(smt_ctx_t *c, uint32_t a) {
    uint32_t bid = c->next_bid++;
    seed_buf_puts(&c->sb, "(define-const ");
    smt_put_b(&c->sb, bid);
    seed_buf_puts(&c->sb, " Bool (not (= ");
    smt_put_s(&c->sb, a);
    seed_buf_puts(&c->sb, " #x0000000000000000)))\n");
    return bid;
}

static uint32_t smt_bool_eqz(smt_ctx_t *c, uint32_t a) {
    uint32_t bid = c->next_bid++;
    seed_buf_puts(&c->sb, "(define-const ");
    smt_put_b(&c->sb, bid);
    seed_buf_puts(&c->sb, " Bool (= ");
    smt_put_s(&c->sb, a);
    seed_buf_puts(&c->sb, " #x0000000000000000))\n");
    return bid;
}

static uint32_t smt_bool_cmp(smt_ctx_t *c, const char *op, uint32_t a, uint32_t b) {
    uint32_t bid = c->next_bid++;
    seed_buf_puts(&c->sb, "(define-const ");
    smt_put_b(&c->sb, bid);
    seed_buf_puts(&c->sb, " Bool (");
    seed_buf_puts(&c->sb, op);
    seed_buf_putc(&c->sb, ' ');
    smt_put_s(&c->sb, a);
    seed_buf_putc(&c->sb, ' ');
    smt_put_s(&c->sb, b);
    seed_buf_puts(&c->sb, "))\n");
    return bid;
}

static uint32_t smt_ext_bool(smt_ctx_t *c, uint32_t bid) {
    uint32_t id = c->next_id++;
    seed_buf_puts(&c->sb, "(define-const ");
    smt_put_s(&c->sb, id);
    seed_buf_puts(&c->sb, " (_ BitVec 64) (ite ");
    smt_put_b(&c->sb, bid);
    seed_buf_puts(&c->sb, " #x0000000000000001 #x0000000000000000))\n");
    return id;
}

static uint32_t smt_un(smt_ctx_t *c, const char *op, uint32_t a) {
    uint32_t id = c->next_id++;
    seed_buf_puts(&c->sb, "(define-const ");
    smt_put_s(&c->sb, id);
    seed_buf_puts(&c->sb, " (_ BitVec 64) (");
    seed_buf_puts(&c->sb, op);
    seed_buf_putc(&c->sb, ' ');
    smt_put_s(&c->sb, a);
    seed_buf_puts(&c->sb, "))\n");
    return id;
}

static uint32_t smt_bin(smt_ctx_t *c, const char *op, uint32_t a, uint32_t b) {
    uint32_t id = c->next_id++;
    seed_buf_puts(&c->sb, "(define-const ");
    smt_put_s(&c->sb, id);
    seed_buf_puts(&c->sb, " (_ BitVec 64) (");
    seed_buf_puts(&c->sb, op);
    seed_buf_putc(&c->sb, ' ');
    smt_put_s(&c->sb, a);
    seed_buf_putc(&c->sb, ' ');
    smt_put_s(&c->sb, b);
    seed_buf_puts(&c->sb, "))\n");
    return id;
}

static uint32_t smt_tri(smt_ctx_t *c, const char *op, uint32_t a, uint32_t b, uint32_t d) {
    uint32_t id = c->next_id++;
    seed_buf_puts(&c->sb, "(define-const ");
    smt_put_s(&c->sb, id);
    seed_buf_puts(&c->sb, " (_ BitVec 64) (");
    seed_buf_puts(&c->sb, op);
    seed_buf_putc(&c->sb, ' ');
    smt_put_s(&c->sb, a);
    seed_buf_putc(&c->sb, ' ');
    smt_put_s(&c->sb, b);
    seed_buf_putc(&c->sb, ' ');
    smt_put_s(&c->sb, d);
    seed_buf_puts(&c->sb, "))\n");
    return id;
}

static uint32_t smt_sh(smt_ctx_t *c, const char *op, uint32_t a, uint32_t k) {
    uint32_t id = c->next_id++;
    seed_buf_puts(&c->sb, "(define-const ");
    smt_put_s(&c->sb, id);
    seed_buf_puts(&c->sb, " (_ BitVec 64) (");
    seed_buf_puts(&c->sb, op);
    seed_buf_putc(&c->sb, ' ');
    smt_put_s(&c->sb, a);
    seed_buf_puts(&c->sb, " (bv_mask_sh ");
    smt_put_s(&c->sb, k);
    seed_buf_puts(&c->sb, ")))\n");
    return id;
}

static uint32_t smt_ite(smt_ctx_t *c, uint32_t cond_b, uint32_t tv, uint32_t fv) {
    if (tv == fv) return tv;
    uint32_t id = c->next_id++;
    seed_buf_puts(&c->sb, "(define-const ");
    smt_put_s(&c->sb, id);
    seed_buf_puts(&c->sb, " (_ BitVec 64) (ite ");
    smt_put_b(&c->sb, cond_b);
    seed_buf_putc(&c->sb, ' ');
    smt_put_s(&c->sb, tv);
    seed_buf_putc(&c->sb, ' ');
    smt_put_s(&c->sb, fv);
    seed_buf_puts(&c->sb, "))\n");
    return id;
}

static smt_val_t smt_val_scalar(uint32_t id) {
    smt_val_t v;
    v.is_struct = false;
    v.struct_ti = UINT32_C(0xFFFFFFFF);
    v.id = id;
    return v;
}

static smt_val_t smt_val_ite(smt_ctx_t *c, const seed_unit_t *u, uint32_t cond_b,
                             smt_val_t tv, smt_val_t fv) {
    if (tv.is_struct && fv.is_struct && tv.struct_ti == fv.struct_ti &&
        tv.struct_ti < u->type_count) {
        smt_val_t out;
        out.is_struct = true;
        out.struct_ti = tv.struct_ti;
        out.id = 0U;
        uint32_t fc = u->types[tv.struct_ti].field_count;
        for (uint32_t i = 0U; i < fc && i < SEED_MAX_FIELDS; ++i) {
            out.fields[i] = smt_ite(c, cond_b, tv.fields[i], fv.fields[i]);
        }
        return out;
    }
    return smt_val_scalar(smt_ite(c, cond_b, tv.id, fv.id));
}

static int32_t smt_run_z3(const char *script, size_t len, char *model_out, size_t model_cap) {
    /* Returns: 0 = unsat (PROVED), 1 = sat (REFUTED), 2 = unknown/error */
    if (model_out && model_cap > 0U) model_out[0] = '\0';
    char path[128];
    snprintf(path, sizeof(path), "/tmp/seed_smt_%ld.smt2", (long)getpid());
    FILE *fp = fopen(path, "wb");
    if (!fp) return 2;
    size_t w = fwrite(script, 1U, len, fp);
    fclose(fp);
    if (w != len) {
        (void)remove(path);
        return 2;
    }
    const char *z3 = getenv("SEED_Z3");
    if (!z3 || z3[0] == '\0') z3 = "z3";
    char cmd[256];
    snprintf(cmd, sizeof(cmd), "%s -T:10 %s 2>/dev/null", z3, path);
    FILE *pp = popen(cmd, "r");
    if (!pp) {
        (void)remove(path);
        return 2;
    }
    char line[256];
    int32_t res = 2;
    if (fgets(line, (int)sizeof(line), pp) != NULL) {
        if (line[0] == 'u' && line[1] == 'n' && line[2] == 's' && line[3] == 'a' && line[4] == 't') {
            res = 0;
        } else if (line[0] == 's' && line[1] == 'a' && line[2] == 't') {
            res = 1;
            if (model_out && model_cap > 1U) {
                size_t mp = 0U;
                while (fgets(line, (int)sizeof(line), pp) != NULL && mp + 2U < model_cap) {
                    for (size_t i = 0U; line[i] != '\0' && mp + 1U < model_cap; ++i) {
                        char ch = (line[i] == '\n' || line[i] == '\r') ? ' ' : line[i];
                        model_out[mp++] = ch;
                    }
                }
                model_out[mp] = '\0';
            }
        }
    }
    (void)pclose(pp);
    (void)remove(path);
    return res;
}

static int32_t smt_run_z3_batch(const char *script, size_t len, int32_t *results, uint32_t count) {
    /* Returns number of parsed check-sat answers (0 = unsat, 1 = sat, 2 = unknown/error). */
    for (uint32_t i = 0U; i < count; ++i) results[i] = 2;
    if (count == 0U) return 0;
    char path[128];
    snprintf(path, sizeof(path), "/tmp/seed_smtb_%ld.smt2", (long)getpid());
    FILE *fp = fopen(path, "wb");
    if (!fp) return 0;
    size_t w = fwrite(script, 1U, len, fp);
    fclose(fp);
    if (w != len) {
        (void)remove(path);
        return 0;
    }
    const char *z3 = getenv("SEED_Z3");
    if (!z3 || z3[0] == '\0') z3 = "z3";
    char cmd[256];
    snprintf(cmd, sizeof(cmd), "%s -T:15 %s 2>/dev/null", z3, path);
    FILE *pp = popen(cmd, "r");
    if (!pp) {
        (void)remove(path);
        return 0;
    }
    char line[256];
    uint32_t idx = 0U;
    while (idx < count && fgets(line, (int)sizeof(line), pp) != NULL) {
        if (line[0] == 'u' && line[1] == 'n' && line[2] == 's' && line[3] == 'a' && line[4] == 't') {
            results[idx++] = 0;
        } else if (line[0] == 's' && line[1] == 'a' && line[2] == 't') {
            results[idx++] = 1;
        } else if (line[0] == 'u' && line[1] == 'n' && line[2] == 'k') {
            results[idx++] = 2;
        }
    }
    (void)pclose(pp);
    (void)remove(path);
    return (int32_t)idx;
}

static uint64_t smt_refine_cache_key(const char *fname, const char *hdr, size_t hdr_len,
                                     const char *lean, size_t lean_len) {
    uint64_t h = UINT64_C(0xCBF29CE484222325);
    static const char kTag[] = "seed-tv-asm-v1:";
    for (size_t i = 0U; kTag[i] != '\0'; ++i) {
        h = (h ^ (uint64_t)(uint8_t)kTag[i]) * UINT64_C(0x100000001B3);
    }
    for (size_t i = 0U; fname[i] != '\0'; ++i) {
        h = (h ^ (uint64_t)(uint8_t)fname[i]) * UINT64_C(0x100000001B3);
    }
    h = (h ^ seed_fnv1a64(hdr, hdr_len)) * UINT64_C(0x100000001B3);
    h = (h ^ seed_fnv1a64(lean, lean_len)) * UINT64_C(0x100000001B3);
    return h;
}

static char smt_cache_get(uint64_t key) {
    const char *nc = getenv("SEED_NO_CACHE");
    if (nc && nc[0] == '1') return '\0';
    char p[128];
    snprintf(p, sizeof(p), "/tmp/seed_tv_cache/%016llx.res", (unsigned long long)key);
    FILE *fp = fopen(p, "rb");
    if (!fp) return '\0';
    int ch = fgetc(fp);
    fclose(fp);
    if (ch == 'A' || ch == 'I' || ch == 'U') return (char)ch;
    return '\0';
}

static void smt_cache_put(uint64_t key, char val) {
    const char *nc = getenv("SEED_NO_CACHE");
    if (nc && nc[0] == '1') return;
    if (val != 'A' && val != 'I' && val != 'U') return;
    (void)mkdir("/tmp/seed_tv_cache", 0755);
    char p[128];
    snprintf(p, sizeof(p), "/tmp/seed_tv_cache/%016llx.res", (unsigned long long)key);
    FILE *fp = fopen(p, "wb");
    if (!fp) return;
    (void)fputc((int)val, fp);
    fclose(fp);
}

/* --- SDAG -> QF_BV Symbolic Evaluator --- */

static uint32_t smt_find_type_by_sym(const seed_unit_t *u, uint32_t sym) {
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, sym, target, sizeof(target));
    for (uint32_t ti = 0U; ti < u->type_count; ++ti) {
        char tn[SEED_MAX_IDENT];
        seed_sym_read(u, u->types[ti].name_sym, tn, sizeof(tn));
        if (seed_streq(tn, target) && !u->types[ti].is_alias) return ti;
    }
    return UINT32_C(0xFFFFFFFF);
}

static int32_t smt_find_field_idx(const seed_unit_t *u, uint32_t ti, uint32_t fsym, uint64_t *mask) {
    if (!u || ti >= u->type_count) return -1;
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, fsym, target, sizeof(target));
    const seed_type_decl_t *td = &u->types[ti];
    for (uint32_t i = 0U; i < td->field_count; ++i) {
        char fn[SEED_MAX_IDENT];
        seed_sym_read(u, td->fields[i].name_sym, fn, sizeof(fn));
        if (seed_streq(fn, target)) {
            if (mask) {
                uint32_t sz = td->fields[i].byte_size;
                if (sz == 1U) *mask = UINT64_C(0xFF);
                else if (sz == 2U) *mask = UINT64_C(0xFFFF);
                else if (sz == 4U) *mask = UINT64_C(0xFFFFFFFF);
                else *mask = UINT64_C(0xFFFFFFFFFFFFFFFF);
            }
            return (int32_t)i;
        }
    }
    return -1;
}

static int32_t smt_find_fn_idx(const seed_unit_t *u, uint32_t sym) {
    char target[SEED_MAX_IDENT];
    seed_sym_read(u, sym, target, sizeof(target));
    for (uint32_t i = 0U; i < u->fn_count; ++i) {
        if (u->fns[i].is_test || u->fns[i].is_prop) continue;
        char fn[SEED_MAX_IDENT];
        seed_sym_read(u, u->fns[i].name_sym, fn, sizeof(fn));
        if (seed_streq(fn, target)) return (int32_t)i;
    }
    return -1;
}

static bool smt_eval_node(smt_ctx_t *c, const seed_unit_t *u, const seed_fn_decl_t *fn,
                          uint32_t node, smt_val_t *locals, uint32_t guard_b,
                          uint32_t call_depth, uint32_t ast_depth, smt_val_t *out);

static uint32_t smt_flatten_block(const seed_unit_t *u, uint32_t node, uint32_t *stmts, uint32_t cap) {
    uint32_t rev[256];
    uint32_t rc = 0U;
    uint32_t cur = node;
    while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK && rc < 255U) {
        rev[rc++] = u->skel[cur].b;
        cur = u->skel[cur].a;
    }
    if (cur > 0U && cur < u->skel_count && rc < 255U) rev[rc++] = cur;
    uint32_t oc = 0U;
    for (uint32_t i = rc; i > 0U && oc < cap; --i) {
        stmts[oc++] = rev[i - 1U];
    }
    return oc;
}

static bool smt_eval_fn_inline(smt_ctx_t *c, const seed_unit_t *u, const seed_fn_decl_t *fn,
                               const smt_val_t *args, uint32_t argc, uint32_t guard_b,
                               uint32_t call_depth, smt_val_t *out) {
    if (!fn || call_depth > SMT_MAX_CALL_DEP) return false;
    if ((fn->effect_mask & (SEED_EFF_GPU | SEED_EFF_HOST_IO | SEED_EFF_ENTROPY)) != 0U) {
        return false;
    }
    uint32_t saved_top = g_smt_pool_top;
    smt_val_t *locals = smt_pool_alloc();
    if (!locals) return false;
    uint32_t zero_id = smt_const(c, UINT64_C(0));
    for (uint32_t i = 0U; i < SMT_MAX_VARS; ++i) locals[i] = smt_val_scalar(zero_id);
    for (uint32_t pi = 0U; pi < fn->param_count && pi < argc && pi < SMT_MAX_VARS; ++pi) {
        uint32_t sl = fn->params[pi].slot_idx;
        if (sl < u->slot_count &&
            (u->slots[sl].type_kind == (uint8_t)SEED_TY_SLICE ||
             u->slots[sl].type_kind == (uint8_t)SEED_TY_ARENA)) {
            g_smt_pool_top = saved_top;
            return false;
        }
        locals[pi] = args[pi];
    }
    bool ok = smt_eval_node(c, u, fn, fn->body_root, locals, guard_b, call_depth, 0U, out);
    g_smt_pool_top = saved_top;
    return ok;
}

static void smt_merge_locals(smt_ctx_t *c, const seed_unit_t *u, uint32_t cond_b,
                             const smt_val_t *tl, const smt_val_t *fl, smt_val_t *dst) {
    for (uint32_t i = 0U; i < SMT_MAX_VARS; ++i) {
        if (tl[i].is_struct == fl[i].is_struct && !tl[i].is_struct && tl[i].id == fl[i].id) {
            dst[i] = tl[i];
        } else {
            dst[i] = smt_val_ite(c, u, cond_b, tl[i], fl[i]);
        }
    }
}

static bool smt_eval_node(smt_ctx_t *c, const seed_unit_t *u, const seed_fn_decl_t *fn,
                          uint32_t node, smt_val_t *locals, uint32_t guard_b,
                          uint32_t call_depth, uint32_t ast_depth, smt_val_t *out) {
    if (c->sb.overflow || ast_depth > 160U) return false;
    if (node == 0U || node >= u->skel_count) {
        *out = smt_val_scalar(smt_const(c, UINT64_C(0)));
        return true;
    }
    const seed_skel_node_t *n = &u->skel[node];
    smt_val_t va, vb, vc;
    switch ((seed_op_t)n->op) {
    case SEED_OP_NOP:
        return smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, out);
    case SEED_OP_CONST:
        *out = smt_val_scalar(smt_const(c, (uint64_t)n->a | ((uint64_t)n->b << 32U)));
        return true;
    case SEED_OP_BOOL:
        *out = smt_val_scalar(smt_const(c, n->a ? UINT64_C(1) : UINT64_C(0)));
        return true;
    case SEED_OP_BVAR:
        if (n->a >= SMT_MAX_VARS) return false;
        *out = locals[n->a];
        return true;
    case SEED_OP_BLOCK: {
        uint32_t stmts[256];
        uint32_t sc = smt_flatten_block(u, node, stmts, 256U);
        smt_val_t last = smt_val_scalar(smt_const(c, UINT64_C(0)));
        for (uint32_t i = 0U; i < sc; ++i) {
            if (!smt_eval_node(c, u, fn, stmts[i], locals, guard_b, call_depth, ast_depth + 1U, &last)) {
                return false;
            }
        }
        *out = last;
        return true;
    }
    case SEED_OP_LET:
        if (n->a >= SMT_MAX_VARS) return false;
        if (n->slot_idx > 0U && n->slot_idx < u->slot_count) {
            uint8_t tk = u->slots[n->slot_idx].type_kind;
            if (tk == (uint8_t)SEED_TY_SLICE || tk == (uint8_t)SEED_TY_ARENA) return false;
        }
        if (!smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) {
            return false;
        }
        locals[n->a] = vb;
        *out = vb;
        return true;
    case SEED_OP_ASSIGN: {
        if (n->a == 0U || n->a >= u->skel_count || u->skel[n->a].op != SEED_OP_BVAR) return false;
        uint32_t lidx = u->skel[n->a].a;
        if (lidx >= SMT_MAX_VARS) return false;
        if (!smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) {
            return false;
        }
        locals[lidx] = vb;
        *out = smt_val_scalar(smt_const(c, UINT64_C(0)));
        return true;
    }
    case SEED_OP_FIELD_GET: {
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va)) {
            return false;
        }
        if (!va.is_struct) return false;
        int32_t fidx = smt_find_field_idx(u, va.struct_ti, n->b, NULL);
        if (fidx < 0 || (uint32_t)fidx >= SEED_MAX_FIELDS) return false;
        *out = smt_val_scalar(va.fields[(uint32_t)fidx]);
        return true;
    }
    case SEED_OP_FIELD_SET: {
        if (n->a == 0U || n->a >= u->skel_count || u->skel[n->a].op != SEED_OP_BVAR) return false;
        uint32_t lidx = u->skel[n->a].a;
        if (lidx >= SMT_MAX_VARS || !locals[lidx].is_struct) return false;
        uint64_t mask = UINT64_C(0xFFFFFFFFFFFFFFFF);
        int32_t fidx = smt_find_field_idx(u, locals[lidx].struct_ti, n->b, &mask);
        if (fidx < 0 || (uint32_t)fidx >= SEED_MAX_FIELDS) return false;
        if (!smt_eval_node(c, u, fn, n->c, locals, guard_b, call_depth, ast_depth + 1U, &vc)) {
            return false;
        }
        uint32_t val_id = (mask != UINT64_C(0xFFFFFFFFFFFFFFFF))
                              ? smt_bin(c, "bvand", vc.id, smt_const(c, mask))
                              : vc.id;
        locals[lidx].fields[(uint32_t)fidx] = val_id;
        *out = smt_val_scalar(smt_const(c, UINT64_C(0)));
        return true;
    }
    case SEED_OP_STRUCT_LIT: {
        uint32_t st_idx = ((n->flags & 1U) != 0U && n->slot_idx < u->type_count &&
                           !u->types[n->slot_idx].is_alias)
                              ? n->slot_idx
                              : smt_find_type_by_sym(u, n->a);
        if (st_idx >= u->type_count) return false;
        smt_val_t sv;
        sv.is_struct = true;
        sv.struct_ti = st_idx;
        sv.id = 0U;
        uint32_t z = smt_const(c, UINT64_C(0));
        for (uint32_t i = 0U; i < SEED_MAX_FIELDS; ++i) sv.fields[i] = z;
        uint32_t cur = n->b;
        uint32_t g = 0U;
        while (cur > 0U && cur < u->skel_count && g < SEED_MAX_FIELDS) {
            const seed_skel_node_t *arg = &u->skel[cur];
            if (arg->op != SEED_OP_ARG) break;
            uint64_t mask = UINT64_C(0xFFFFFFFFFFFFFFFF);
            int32_t fidx = smt_find_field_idx(u, st_idx, arg->c, &mask);
            if (fidx >= 0 && u->types[st_idx].fields[(uint32_t)fidx].type_kind != (uint8_t)SEED_TY_VECTOR) {
                if (!smt_eval_node(c, u, fn, arg->a, locals, guard_b, call_depth, ast_depth + 1U, &va)) {
                    return false;
                }
                sv.fields[(uint32_t)fidx] = (mask != UINT64_C(0xFFFFFFFFFFFFFFFF))
                                                ? smt_bin(c, "bvand", va.id, smt_const(c, mask))
                                                : va.id;
            }
            cur = arg->b;
            g++;
        }
        *out = sv;
        return true;
    }
    case SEED_OP_ADD:
    case SEED_OP_ADD_WRAP:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = smt_val_scalar(smt_bin(c, "bvadd", va.id, vb.id));
        return true;
    case SEED_OP_SUB:
    case SEED_OP_SUB_WRAP:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = smt_val_scalar(smt_bin(c, "bvsub", va.id, vb.id));
        return true;
    case SEED_OP_MUL:
    case SEED_OP_MUL_WRAP:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = smt_val_scalar(smt_bin(c, "bvmul", va.id, vb.id));
        return true;
    case SEED_OP_ADD_SAT:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = smt_val_scalar(smt_bin(c, "seed_sat_add", va.id, vb.id));
        return true;
    case SEED_OP_SUB_SAT:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = smt_val_scalar(smt_bin(c, "seed_sat_sub", va.id, vb.id));
        return true;
    case SEED_OP_BAND:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = smt_val_scalar(smt_bin(c, "bvand", va.id, vb.id));
        return true;
    case SEED_OP_BOR:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = smt_val_scalar(smt_bin(c, "bvor", va.id, vb.id));
        return true;
    case SEED_OP_BXOR:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = smt_val_scalar(smt_bin(c, "bvxor", va.id, vb.id));
        return true;
    case SEED_OP_SHL:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = smt_val_scalar(smt_sh(c, "bvshl", va.id, vb.id));
        return true;
    case SEED_OP_SHR:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = smt_val_scalar(smt_sh(c, "bvlshr", va.id, vb.id));
        return true;
    case SEED_OP_ASHR:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = smt_val_scalar(smt_bin(c, "seed_ashr", va.id, vb.id));
        return true;
    case SEED_OP_SYM_SHR:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = smt_val_scalar(smt_bin(c, "seed_sym_shr", va.id, vb.id));
        return true;
    case SEED_OP_MUL_SHR:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb) ||
            !smt_eval_node(c, u, fn, n->c, locals, guard_b, call_depth, ast_depth + 1U, &vc)) return false;
        *out = smt_val_scalar(smt_tri(c, "seed_mul_shr", va.id, vb.id, vc.id));
        return true;
    case SEED_OP_ROTL:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = smt_val_scalar(smt_bin(c, "seed_rotl", va.id, vb.id));
        return true;
    case SEED_OP_ROTR:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = smt_val_scalar(smt_bin(c, "seed_rotr", va.id, vb.id));
        return true;
    case SEED_OP_CLZ:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va)) return false;
        *out = smt_val_scalar(smt_un(c, "seed_clz", va.id));
        return true;
    case SEED_OP_CTZ:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va)) return false;
        *out = smt_val_scalar(smt_un(c, "seed_ctz", va.id));
        return true;
    case SEED_OP_POPCNT:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va)) return false;
        *out = smt_val_scalar(smt_un(c, "seed_popcnt", va.id));
        return true;
    case SEED_OP_NEG:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va)) return false;
        *out = smt_val_scalar(smt_un(c, "bvneg", va.id));
        return true;
    case SEED_OP_BNOT:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va)) return false;
        *out = smt_val_scalar(smt_un(c, "bvnot", va.id));
        return true;
    case SEED_OP_LNOT:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va)) return false;
        *out = smt_val_scalar(smt_ext_bool(c, smt_bool_eqz(c, va.id)));
        return true;
    case SEED_OP_LAND:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = smt_val_scalar(smt_ext_bool(c, smt_bool_op2(c, "and", smt_bool_nz(c, va.id), smt_bool_nz(c, vb.id))));
        return true;
    case SEED_OP_LOR:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = smt_val_scalar(smt_ext_bool(c, smt_bool_op2(c, "or", smt_bool_nz(c, va.id), smt_bool_nz(c, vb.id))));
        return true;
    case SEED_OP_CMP_EQ:
    case SEED_OP_CMP_NE:
    case SEED_OP_CMP_LT:
    case SEED_OP_CMP_LE:
    case SEED_OP_CMP_GT:
    case SEED_OP_CMP_GE: {
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        bool is_uns = (n->flags & SEED_CMP_UNSIGNED) != 0U;
        uint32_t bid = 0U;
        if (n->op == SEED_OP_CMP_EQ) bid = smt_bool_cmp(c, "=", va.id, vb.id);
        else if (n->op == SEED_OP_CMP_NE) bid = smt_bool_not(c, smt_bool_cmp(c, "=", va.id, vb.id));
        else if (n->op == SEED_OP_CMP_LT) bid = smt_bool_cmp(c, is_uns ? "bvult" : "bvslt", va.id, vb.id);
        else if (n->op == SEED_OP_CMP_LE) bid = smt_bool_cmp(c, is_uns ? "bvule" : "bvsle", va.id, vb.id);
        else if (n->op == SEED_OP_CMP_GT) bid = smt_bool_cmp(c, is_uns ? "bvugt" : "bvsgt", va.id, vb.id);
        else bid = smt_bool_cmp(c, is_uns ? "bvuge" : "bvsge", va.id, vb.id);
        *out = smt_val_scalar(smt_ext_bool(c, bid));
        return true;
    }
    case SEED_OP_SELECT:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb) ||
            !smt_eval_node(c, u, fn, n->c, locals, guard_b, call_depth, ast_depth + 1U, &vc)) return false;
        *out = smt_val_ite(c, u, smt_bool_nz(c, va.id), vb, vc);
        return true;
    case SEED_OP_MUX:
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        *out = smt_val_scalar(smt_ite(c, smt_bool_nz(c, va.id), vb.id, smt_const(c, UINT64_C(0))));
        return true;
    case SEED_OP_SUPERPOS_UNIFORM:
        return smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, out);
    case SEED_OP_LIFT3_FWD:
    case SEED_OP_LIFT3_INV:
        return smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, out);
    case SEED_OP_FWHT_STEP: {
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va)) {
            return false;
        }
        uint32_t hs = seed_fwht_half_shift(u, n->b);
        if (hs > 0U) {
            *out = smt_val_scalar(smt_sh(c, "bvshl", va.id, smt_const(c, (uint64_t)hs)));
        } else {
            *out = va;
        }
        return true;
    }
    case SEED_OP_PROVIDE_SCOPE:
        return smt_eval_node(c, u, fn, n->c, locals, guard_b, call_depth, ast_depth + 1U, out);
    case SEED_OP_IF: {
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va)) return false;
        uint32_t cond_b = smt_bool_nz(c, va.id);
        uint32_t tg = smt_bool_op2(c, "and", guard_b, cond_b);
        uint32_t fg = smt_bool_op2(c, "and", guard_b, smt_bool_not(c, cond_b));
        uint32_t saved_top = g_smt_pool_top;
        smt_val_t *tl = smt_pool_alloc();
        smt_val_t *fl = smt_pool_alloc();
        if (!tl || !fl) {
            g_smt_pool_top = saved_top;
            return false;
        }
        seed_memcpy_s(tl, locals, SMT_MAX_VARS * sizeof(smt_val_t));
        seed_memcpy_s(fl, locals, SMT_MAX_VARS * sizeof(smt_val_t));
        smt_val_t tr = smt_val_scalar(smt_const(c, UINT64_C(0)));
        smt_val_t fr = tr;
        if (!smt_eval_node(c, u, fn, n->b, tl, tg, call_depth, ast_depth + 1U, &tr)) {
            g_smt_pool_top = saved_top;
            return false;
        }
        uint32_t el = n->c & 0xFFFFU;
        if (el != 0U) {
            if (!smt_eval_node(c, u, fn, el, fl, fg, call_depth, ast_depth + 1U, &fr)) {
                g_smt_pool_top = saved_top;
                return false;
            }
        }
        smt_merge_locals(c, u, cond_b, tl, fl, locals);
        *out = smt_val_ite(c, u, cond_b, tr, fr);
        g_smt_pool_top = saved_top;
        return true;
    }
    case SEED_OP_MATCH: {
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va)) return false;
        uint32_t arms[64];
        uint32_t ac = 0U;
        uint32_t cur = n->b;
        while (cur > 0U && cur < u->skel_count && ac < 64U) {
            if (u->skel[cur].op != SEED_OP_MATCH_ARM) break;
            arms[ac++] = cur;
            cur = u->skel[cur].c;
        }
        if (ac == 0U) {
            *out = smt_val_scalar(smt_const(c, UINT64_C(0)));
            return true;
        }
        uint32_t saved_top = g_smt_pool_top;
        smt_val_t *base_l = smt_pool_alloc();
        smt_val_t *acc_l = smt_pool_alloc();
        smt_val_t *arm_l = smt_pool_alloc();
        if (!base_l || !acc_l || !arm_l) {
            g_smt_pool_top = saved_top;
            return false;
        }
        seed_memcpy_s(base_l, locals, SMT_MAX_VARS * sizeof(smt_val_t));
        smt_val_t acc_r = smt_val_scalar(smt_const(c, UINT64_C(0)));
        uint32_t rem_g = guard_b;
        for (uint32_t i = 0U; i < ac; ++i) {
            const seed_skel_node_t *arm = &u->skel[arms[i]];
            seed_memcpy_s(arm_l, base_l, SMT_MAX_VARS * sizeof(smt_val_t));
            uint32_t a_cond;
            if ((arm->flags & 1U) != 0U || i + 1U == ac) {
                a_cond = smt_bool_const(c, true);
            } else if ((arm->flags & 2U) != 0U) {
                a_cond = arm->a ? smt_bool_nz(c, va.id) : smt_bool_eqz(c, va.id);
            } else if ((arm->flags & 4U) != 0U) {
                uint64_t nv = UINT64_C(0) - (uint64_t)arm->a;
                a_cond = smt_bool_cmp(c, "=", va.id, smt_const(c, nv));
            } else if ((arm->flags & 8U) != 0U) {
                smt_val_t pv;
                if (!smt_eval_node(c, u, fn, arm->a, base_l, rem_g, call_depth, ast_depth + 1U, &pv)) {
                    g_smt_pool_top = saved_top;
                    return false;
                }
                a_cond = smt_bool_cmp(c, "=", va.id, pv.id);
            } else {
                a_cond = smt_bool_cmp(c, "=", va.id, smt_const(c, (uint64_t)arm->a));
            }
            uint32_t ag = smt_bool_op2(c, "and", rem_g, a_cond);
            smt_val_t ar;
            if (!smt_eval_node(c, u, fn, arm->b, arm_l, ag, call_depth, ast_depth + 1U, &ar)) {
                g_smt_pool_top = saved_top;
                return false;
            }
            if (i == 0U) {
                seed_memcpy_s(acc_l, arm_l, SMT_MAX_VARS * sizeof(smt_val_t));
                acc_r = ar;
            } else {
                smt_merge_locals(c, u, ag, arm_l, acc_l, acc_l);
                acc_r = smt_val_ite(c, u, ag, ar, acc_r);
            }
            rem_g = smt_bool_op2(c, "and", rem_g, smt_bool_not(c, a_cond));
        }
        seed_memcpy_s(locals, acc_l, SMT_MAX_VARS * sizeof(smt_val_t));
        *out = acc_r;
        g_smt_pool_top = saved_top;
        return true;
    }
    case SEED_OP_STEP: {
        uint32_t max_n = n->a;
        if (max_n > SMT_MAX_STEP_UNR) return false;
        uint32_t lv = n->c & 0xFFFFU;
        if (lv >= SMT_MAX_VARS) return false;
        bool has_lim = ((n->flags & 1U) != 0U && n->slot_idx > 0U);
        uint32_t where_expr = 0U;
        uint32_t body_node = n->b;
        if ((n->flags & 2U) != 0U && n->b > 0U && n->b < u->skel_count &&
            u->skel[n->b].op == SEED_OP_ARG) {
            where_expr = u->skel[n->b].a;
            body_node = u->skel[n->b].b;
        }
        uint32_t lim_id = smt_const(c, (uint64_t)max_n);
        if (has_lim) {
            if (!smt_eval_node(c, u, fn, n->slot_idx, locals, guard_b, call_depth, ast_depth + 1U, &va)) {
                return false;
            }
            lim_id = va.id;
        }
        uint32_t active = smt_bool_const(c, true);
        for (uint32_t iter = 0U; iter < max_n; ++iter) {
            uint32_t iv = smt_const(c, (uint64_t)iter);
            locals[lv] = smt_val_scalar(iv);
            uint32_t cond = active;
            if (has_lim) {
                cond = smt_bool_op2(c, "and", cond, smt_bool_cmp(c, "bvult", iv, lim_id));
            }
            if (where_expr > 0U) {
                if (!smt_eval_node(c, u, fn, where_expr, locals, smt_bool_op2(c, "and", guard_b, cond),
                                   call_depth, ast_depth + 1U, &vb)) return false;
                cond = smt_bool_op2(c, "and", cond, smt_bool_nz(c, vb.id));
            }
            uint32_t saved_top = g_smt_pool_top;
            smt_val_t *bl = smt_pool_alloc();
            if (!bl) {
                g_smt_pool_top = saved_top;
                return false;
            }
            seed_memcpy_s(bl, locals, SMT_MAX_VARS * sizeof(smt_val_t));
            smt_val_t br;
            if (!smt_eval_node(c, u, fn, body_node, bl, smt_bool_op2(c, "and", guard_b, cond),
                               call_depth, ast_depth + 1U, &br)) {
                g_smt_pool_top = saved_top;
                return false;
            }
            smt_merge_locals(c, u, cond, bl, locals, locals);
            g_smt_pool_top = saved_top;
            active = cond;
        }
        *out = smt_val_scalar(smt_const(c, UINT64_C(0)));
        return true;
    }
    case SEED_OP_ASSERT_EQ: {
        if (!smt_eval_node(c, u, fn, n->a, locals, guard_b, call_depth, ast_depth + 1U, &va) ||
            !smt_eval_node(c, u, fn, n->b, locals, guard_b, call_depth, ast_depth + 1U, &vb)) return false;
        if (c->collect_asserts) {
            if (c->assert_cnt >= SMT_MAX_ASSERTS) return false;
            c->asserts[c->assert_cnt].guard_bool = guard_b;
            c->asserts[c->assert_cnt].lhs_id = va.id;
            c->asserts[c->assert_cnt].rhs_id = vb.id;
            c->assert_cnt++;
        }
        *out = smt_val_scalar(smt_ext_bool(c, smt_bool_cmp(c, "=", va.id, vb.id)));
        return true;
    }
    case SEED_OP_CALL: {
        int32_t cfi = smt_find_fn_idx(u, n->a);
        if (cfi < 0) return false;
        smt_val_t args[SEED_MAX_PARAMS];
        uint32_t ac = 0U;
        uint32_t cur = n->b;
        while (cur > 0U && cur < u->skel_count && ac < SEED_MAX_PARAMS) {
            uint32_t an = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
            if (!smt_eval_node(c, u, fn, an, locals, guard_b, call_depth, ast_depth + 1U, &args[ac])) {
                return false;
            }
            ac++;
            cur = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].b : 0U;
        }
        return smt_eval_fn_inline(c, u, &u->fns[(uint32_t)cfi], args, ac, guard_b,
                                  call_depth + 1U, out);
    }
    default:
        return false;
    }
}

/* --- Independent Raw WebAssembly 1.0 Binary Symbolic Lifter --- */

typedef struct {
    uint32_t nparams;
    uint32_t nlocals;
    size_t body_off;
    size_t body_end;
} smt_wfn_t;

typedef struct {
    uint32_t fn_count;
    uint32_t type_nparams[SMT_MAX_WASM_FNS];
    uint32_t fn_type[SMT_MAX_WASM_FNS];
    smt_wfn_t fns[SMT_MAX_WASM_FNS];
    uint32_t exp_count;
    char exp_names[SMT_MAX_WASM_FNS][SEED_MAX_IDENT];
    uint32_t exp_fn_idx[SMT_MAX_WASM_FNS];
} smt_wmod_t;

static smt_wmod_t g_wmod;

static bool wu_uleb(const uint8_t *b, size_t end, size_t *pos, uint32_t *out) {
    uint32_t r = 0U, sh = 0U;
    while (*pos < end && sh < 35U) {
        uint8_t byte = b[(*pos)++];
        r |= ((uint32_t)(byte & 0x7FU)) << sh;
        if ((byte & 0x80U) == 0U) {
            *out = r;
            return true;
        }
        sh += 7U;
    }
    return false;
}

static bool wu_sleb64(const uint8_t *b, size_t end, size_t *pos, int64_t *out) {
    uint64_t r = UINT64_C(0);
    uint32_t sh = 0U;
    uint8_t byte = 0U;
    while (*pos < end && sh < 70U) {
        byte = b[(*pos)++];
        if (sh < 64U) r |= ((uint64_t)(byte & 0x7FU)) << sh;
        sh += 7U;
        if ((byte & 0x80U) == 0U) {
            if (sh < 64U && (byte & 0x40U) != 0U) {
                r |= (UINT64_C(0xFFFFFFFFFFFFFFFF) << sh);
            }
            *out = (int64_t)r;
            return true;
        }
    }
    return false;
}

static bool smt_parse_wasm(const uint8_t *w, size_t wlen, smt_wmod_t *m) {
    seed_memset_s(m, 0U, sizeof(*m));
    if (wlen < 8U || w[0] != 0x00 || w[1] != 0x61 || w[2] != 0x73 || w[3] != 0x6D) return false;
    size_t pos = 8U;
    uint32_t type_cnt = 0U;
    while (pos < wlen) {
        uint8_t id = w[pos++];
        uint32_t slen = 0U;
        if (!wu_uleb(w, wlen, &pos, &slen) || slen > wlen - pos) return false;
        size_t send = pos + (size_t)slen;
        size_t p = pos;
        if (id == 1U) {
            if (!wu_uleb(w, send, &p, &type_cnt) || type_cnt > SMT_MAX_WASM_FNS) return false;
            for (uint32_t i = 0U; i < type_cnt; ++i) {
                if (p >= send || w[p++] != 0x60U) return false;
                uint32_t np = 0U, nr = 0U;
                if (!wu_uleb(w, send, &p, &np)) return false;
                m->type_nparams[i] = np;
                for (uint32_t k = 0U; k < np; ++k) if (p < send) p++;
                if (!wu_uleb(w, send, &p, &nr)) return false;
                for (uint32_t k = 0U; k < nr; ++k) if (p < send) p++;
            }
        } else if (id == 3U) {
            uint32_t fc = 0U;
            if (!wu_uleb(w, send, &p, &fc) || fc > SMT_MAX_WASM_FNS) return false;
            m->fn_count = fc;
            for (uint32_t i = 0U; i < fc; ++i) {
                uint32_t ti = 0U;
                if (!wu_uleb(w, send, &p, &ti) || ti >= type_cnt) return false;
                m->fn_type[i] = ti;
                m->fns[i].nparams = m->type_nparams[ti];
            }
        } else if (id == 7U) {
            uint32_t ec = 0U;
            if (!wu_uleb(w, send, &p, &ec)) return false;
            for (uint32_t i = 0U; i < ec; ++i) {
                uint32_t nl = 0U;
                if (!wu_uleb(w, send, &p, &nl) || nl > send - p) return false;
                char nm[SEED_MAX_IDENT];
                size_t cp = (nl < SEED_MAX_IDENT - 1U) ? (size_t)nl : (SEED_MAX_IDENT - 1U);
                seed_memcpy_s(nm, w + p, cp);
                nm[cp] = '\0';
                p += (size_t)nl;
                if (p >= send) return false;
                uint8_t kind = w[p++];
                uint32_t idx = 0U;
                if (!wu_uleb(w, send, &p, &idx)) return false;
                if (kind == 0x00U && m->exp_count < SMT_MAX_WASM_FNS) {
                    seed_strcpy_s(m->exp_names[m->exp_count], SEED_MAX_IDENT, nm);
                    m->exp_fn_idx[m->exp_count] = idx;
                    m->exp_count++;
                }
            }
        } else if (id == 10U) {
            uint32_t cc = 0U;
            if (!wu_uleb(w, send, &p, &cc) || cc != m->fn_count) return false;
            for (uint32_t i = 0U; i < cc; ++i) {
                uint32_t bsz = 0U;
                if (!wu_uleb(w, send, &p, &bsz) || bsz > send - p) return false;
                size_t bend = p + (size_t)bsz;
                uint32_t lgroups = 0U;
                if (!wu_uleb(w, bend, &p, &lgroups)) return false;
                uint32_t nloc = 0U;
                for (uint32_t g = 0U; g < lgroups; ++g) {
                    uint32_t cnt = 0U;
                    if (!wu_uleb(w, bend, &p, &cnt) || p >= bend) return false;
                    (void)w[p++]; /* valtype */
                    nloc += cnt;
                }
                m->fns[i].nlocals = nloc;
                m->fns[i].body_off = p;
                m->fns[i].body_end = bend;
                p = bend;
            }
        }
        pos = send;
    }
    return m->fn_count > 0U;
}

typedef struct {
    bool is_bool;
    uint32_t id;
} smt_wv_t;

typedef struct {
    bool is_if;
    bool has_res;
    uint32_t sp_base;
    uint32_t cond_b;
    uint32_t then_locals[SMT_MAX_VARS];
    smt_wv_t then_res;
    bool saw_else;
    uint32_t saved_locals[SMT_MAX_VARS];
} smt_wframe_t;

static bool smt_lift_wasm_range(smt_ctx_t *c, const uint8_t *w, const smt_wmod_t *m,
                                size_t p, size_t end, uint32_t *locals,
                                smt_wv_t *stack, uint32_t *sp_io, uint32_t call_depth,
                                bool *out_br, uint32_t *out_br_depth, uint32_t br_guard);

static bool smt_lift_wasm_fn(smt_ctx_t *c, const uint8_t *w, const smt_wmod_t *m,
                             uint32_t fn_idx, const uint32_t *args, uint32_t call_depth,
                             uint32_t *out_id) {
    if (fn_idx >= m->fn_count || call_depth > SMT_MAX_CALL_DEP) return false;
    const smt_wfn_t *wf = &m->fns[fn_idx];
    if (wf->nparams + wf->nlocals > SMT_MAX_VARS) return false;
    uint32_t locals[SMT_MAX_VARS];
    uint32_t z = smt_const(c, UINT64_C(0));
    for (uint32_t i = 0U; i < SMT_MAX_VARS; ++i) locals[i] = z;
    for (uint32_t i = 0U; i < wf->nparams; ++i) locals[i] = args[i];
    smt_wv_t stack[SMT_MAX_WSTACK];
    uint32_t sp = 0U;
    bool hit_br = false;
    uint32_t br_d = 0U;
    if (!smt_lift_wasm_range(c, w, m, wf->body_off, wf->body_end, locals, stack, &sp,
                             call_depth, &hit_br, &br_d, smt_bool_const(c, true))) {
        return false;
    }
    if (sp == 0U || stack[sp - 1U].is_bool) return false;
    *out_id = stack[sp - 1U].id;
    return true;
}

static bool smt_lift_wasm_range(smt_ctx_t *c, const uint8_t *w, const smt_wmod_t *m,
                                size_t p, size_t end, uint32_t *locals,
                                smt_wv_t *stack, uint32_t *sp_io, uint32_t call_depth,
                                bool *out_br, uint32_t *out_br_depth, uint32_t br_guard) {
    if (c->sb.overflow) return false;
    uint32_t sp = *sp_io;
    while (p < end) {
        if (c->sb.overflow) return false;
        uint8_t op = w[p++];
        if (op == 0x0BU) {
            break;
        } else if (op == 0x42U) {
            int64_t val = 0;
            if (!wu_sleb64(w, end, &p, &val) || sp >= SMT_MAX_WSTACK) return false;
            stack[sp].is_bool = false;
            stack[sp].id = smt_const(c, (uint64_t)val);
            sp++;
        } else if (op == 0x20U) {
            uint32_t idx = 0U;
            if (!wu_uleb(w, end, &p, &idx) || idx >= SMT_MAX_VARS || sp >= SMT_MAX_WSTACK) return false;
            stack[sp].is_bool = false;
            stack[sp].id = locals[idx];
            sp++;
        } else if (op == 0x21U) {
            uint32_t idx = 0U;
            if (!wu_uleb(w, end, &p, &idx) || idx >= SMT_MAX_VARS || sp == 0U) return false;
            sp--;
            if (stack[sp].is_bool) return false;
            locals[idx] = stack[sp].id;
        } else if (op == 0x22U) {
            uint32_t idx = 0U;
            if (!wu_uleb(w, end, &p, &idx) || idx >= SMT_MAX_VARS || sp == 0U) return false;
            if (stack[sp - 1U].is_bool) return false;
            locals[idx] = stack[sp - 1U].id;
        } else if (op == 0x1AU) {
            if (sp == 0U) return false;
            sp--;
        } else if (op == 0x1BU) {
            if (sp < 3U) return false;
            smt_wv_t cond = stack[--sp];
            smt_wv_t fv = stack[--sp];
            smt_wv_t tv = stack[--sp];
            if (fv.is_bool || tv.is_bool) return false;
            uint32_t cb = cond.is_bool ? cond.id : smt_bool_nz(c, cond.id);
            stack[sp].is_bool = false;
            stack[sp].id = smt_ite(c, cb, tv.id, fv.id);
            sp++;
        } else if (op == 0x50U) {
            if (sp == 0U || stack[sp - 1U].is_bool) return false;
            uint32_t a = stack[--sp].id;
            stack[sp].is_bool = true;
            stack[sp].id = smt_bool_eqz(c, a);
            sp++;
        } else if (op >= 0x51U && op <= 0x5AU) {
            if (sp < 2U) return false;
            uint32_t b = stack[--sp].id;
            uint32_t a = stack[--sp].id;
            static const char *const kOps[10] = {
                "=", "", "bvslt", "bvult", "bvsgt", "bvugt", "bvsle", "bvule", "bvsge", "bvuge"
            };
            uint32_t bid = (op == 0x52U) ? smt_bool_not(c, smt_bool_cmp(c, "=", a, b))
                                         : smt_bool_cmp(c, kOps[op - 0x51U], a, b);
            stack[sp].is_bool = true;
            stack[sp].id = bid;
            sp++;
        } else if (op == 0x71U || op == 0x72U) {
            if (sp < 2U) return false;
            smt_wv_t b = stack[--sp];
            smt_wv_t a = stack[--sp];
            uint32_t ba = a.is_bool ? a.id : smt_bool_nz(c, a.id);
            uint32_t bb = b.is_bool ? b.id : smt_bool_nz(c, b.id);
            stack[sp].is_bool = true;
            stack[sp].id = smt_bool_op2(c, (op == 0x71U) ? "and" : "or", ba, bb);
            sp++;
        } else if (op == 0xADU) {
            if (sp == 0U) return false;
            smt_wv_t v = stack[--sp];
            stack[sp].is_bool = false;
            stack[sp].id = v.is_bool ? smt_ext_bool(c, v.id) : v.id;
            sp++;
        } else if (op == 0x79U || op == 0x7AU || op == 0x7BU) {
            if (sp == 0U || stack[sp - 1U].is_bool) return false;
            uint32_t a = stack[--sp].id;
            const char *fn_op = (op == 0x79U) ? "seed_clz" : ((op == 0x7AU) ? "seed_ctz" : "seed_popcnt");
            stack[sp].is_bool = false;
            stack[sp].id = smt_un(c, fn_op, a);
            sp++;
        } else if (op == 0x7CU || op == 0x7DU || op == 0x7EU ||
                   (op >= 0x83U && op <= 0x8AU)) {
            if (sp < 2U) return false;
            uint32_t b = stack[--sp].id;
            uint32_t a = stack[--sp].id;
            uint32_t res = 0U;
            if (op == 0x7CU) res = smt_bin(c, "bvadd", a, b);
            else if (op == 0x7DU) res = smt_bin(c, "bvsub", a, b);
            else if (op == 0x7EU) res = smt_bin(c, "bvmul", a, b);
            else if (op == 0x83U) res = smt_bin(c, "bvand", a, b);
            else if (op == 0x84U) res = smt_bin(c, "bvor", a, b);
            else if (op == 0x85U) res = smt_bin(c, "bvxor", a, b);
            else if (op == 0x86U) res = smt_sh(c, "bvshl", a, b);
            else if (op == 0x87U) res = smt_bin(c, "seed_ashr", a, b);
            else if (op == 0x88U) res = smt_sh(c, "bvlshr", a, b);
            else if (op == 0x89U) res = smt_bin(c, "seed_rotl", a, b);
            else res = smt_bin(c, "seed_rotr", a, b);
            stack[sp].is_bool = false;
            stack[sp].id = res;
            sp++;
        } else if (op == 0x10U) {
            uint32_t callee = 0U;
            if (!wu_uleb(w, end, &p, &callee) || callee >= m->fn_count) return false;
            uint32_t np = m->fns[callee].nparams;
            if (sp < np) return false;
            uint32_t args[SEED_MAX_PARAMS];
            if (np > SEED_MAX_PARAMS) return false;
            for (uint32_t ri = np; ri > 0U; --ri) {
                sp--;
                if (stack[sp].is_bool) return false;
                args[ri - 1U] = stack[sp].id;
            }
            uint32_t res_id = 0U;
            if (!smt_lift_wasm_fn(c, w, m, callee, args, call_depth + 1U, &res_id)) return false;
            stack[sp].is_bool = false;
            stack[sp].id = res_id;
            sp++;
        } else if (op == 0x04U) {
            /* if (bt) then [else] end */
            if (p >= end || sp == 0U) return false;
            uint8_t bt = w[p++];
            if (bt != 0x40U && bt != 0x7EU) return false;
            smt_wv_t cv = stack[--sp];
            uint32_t cb = cv.is_bool ? cv.id : smt_bool_nz(c, cv.id);
            /* Find matching top-level else (0x05) and end (0x0B) */
            size_t else_pos = 0U, end_pos = 0U;
            uint32_t depth = 1U;
            size_t scan = p;
            while (scan < end) {
                uint8_t sop = w[scan++];
                if (sop == 0x02U || sop == 0x03U || sop == 0x04U) {
                    if (scan >= end) return false;
                    scan++;
                    depth++;
                } else if (sop == 0x05U && depth == 1U) {
                    else_pos = scan - 1U;
                } else if (sop == 0x0BU) {
                    depth--;
                    if (depth == 0U) {
                        end_pos = scan - 1U;
                        break;
                    }
                } else if (sop == 0x0CU || sop == 0x0DU || sop == 0x10U || sop == 0x20U ||
                           sop == 0x21U || sop == 0x22U || sop == 0x23U || sop == 0x24U) {
                    uint32_t t = 0U;
                    if (!wu_uleb(w, end, &scan, &t)) return false;
                } else if (sop == 0x42U) {
                    int64_t t = 0;
                    if (!wu_sleb64(w, end, &scan, &t)) return false;
                } else if (sop == 0x28U || sop == 0x29U || sop == 0x31U || sop == 0x33U ||
                           sop == 0x35U || sop == 0x37U || sop == 0x3CU || sop == 0x3DU || sop == 0x3EU) {
                    uint32_t t1 = 0U, t2 = 0U;
                    if (!wu_uleb(w, end, &scan, &t1) || !wu_uleb(w, end, &scan, &t2)) return false;
                }
            }
            if (end_pos == 0U) return false;
            size_t then_end = (else_pos > 0U) ? else_pos : end_pos;
            uint32_t tl[SMT_MAX_VARS], fl[SMT_MAX_VARS];
            seed_memcpy_s(tl, locals, sizeof(tl));
            seed_memcpy_s(fl, locals, sizeof(fl));
            uint32_t tsp = sp, fsp = sp;
            bool tb = false, fb = false;
            uint32_t td = 0U, fd = 0U;
            if (!smt_lift_wasm_range(c, w, m, p, then_end, tl, stack, &tsp, call_depth, &tb, &td,
                                     smt_bool_op2(c, "and", br_guard, cb))) return false;
            smt_wv_t tres = {false, 0U};
            if (bt == 0x7EU) {
                if (tsp != sp + 1U) return false;
                tres = stack[sp];
            }
            if (else_pos > 0U) {
                if (!smt_lift_wasm_range(c, w, m, else_pos + 1U, end_pos, fl, stack, &fsp, call_depth,
                                         &fb, &fd, smt_bool_op2(c, "and", br_guard, smt_bool_not(c, cb)))) {
                    return false;
                }
            }
            smt_wv_t fres = {false, 0U};
            if (bt == 0x7EU) {
                if (fsp != sp + 1U) return false;
                fres = stack[sp];
            }
            if (tb || fb) return false; /* unstructured br out of if unsupported */
            for (uint32_t i = 0U; i < SMT_MAX_VARS; ++i) {
                locals[i] = smt_ite(c, cb, tl[i], fl[i]);
            }
            if (bt == 0x7EU) {
                stack[sp].is_bool = false;
                stack[sp].id = smt_ite(c, cb, tres.id, fres.id);
                sp++;
            }
            p = end_pos + 1U;
        } else {
            /* Memory/global/loop/br opcodes: cleanly report unsupported (never false-pass) */
            return false;
        }
    }
    *sp_io = sp;
    *out_br = false;
    *out_br_depth = 0U;
    (void)br_guard;
    return true;
}

/* --- Public Entrypoints --- */

static void smt_add_param_domain(smt_ctx_t *c, const seed_unit_t *u,
                                 const seed_fn_decl_t *fn, uint32_t pi, uint32_t pid) {
    if (pi >= fn->param_count || fn->params[pi].slot_idx >= u->slot_count) return;
    uint8_t tk = u->slots[fn->params[pi].slot_idx].type_kind;
    if (tk == (uint8_t)SEED_TY_BOOL) {
        seed_buf_puts(&c->sb, "(assert (or (= ");
        smt_put_s(&c->sb, pid);
        seed_buf_puts(&c->sb, " #x0000000000000000) (= ");
        smt_put_s(&c->sb, pid);
        seed_buf_puts(&c->sb, " #x0000000000000001)))\n");
    } else if (tk == (uint8_t)SEED_TY_U8) {
        seed_buf_puts(&c->sb, "(assert (bvule ");
        smt_put_s(&c->sb, pid);
        seed_buf_puts(&c->sb, " #x00000000000000ff))\n");
    } else if (tk == (uint8_t)SEED_TY_U16) {
        seed_buf_puts(&c->sb, "(assert (bvule ");
        smt_put_s(&c->sb, pid);
        seed_buf_puts(&c->sb, " #x000000000000ffff))\n");
    } else if (tk == (uint8_t)SEED_TY_U32) {
        seed_buf_puts(&c->sb, "(assert (bvule ");
        smt_put_s(&c->sb, pid);
        seed_buf_puts(&c->sb, " #x00000000ffffffff))\n");
    }
}

static bool smt_fn_has_slice_or_arena(const seed_unit_t *u, const seed_fn_decl_t *fn) {
    if (!fn || fn->is_test || fn->is_prop) return true;
    if ((fn->effect_mask & (SEED_EFF_GPU | SEED_EFF_HOST_IO | SEED_EFF_ENTROPY)) != 0U) return true;
    for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
        uint32_t sl = fn->params[pi].slot_idx;
        if (sl < u->slot_count) {
            uint8_t tk = u->slots[sl].type_kind;
            if (tk == (uint8_t)SEED_TY_SLICE || tk == (uint8_t)SEED_TY_ARENA ||
                tk == (uint8_t)SEED_TY_VECTOR) {
                return true;
            }
        }
    }
    return false;
}

static int32_t smt_check_two_fns_equiv(const seed_unit_t *u1, const seed_fn_decl_t *f1,
                                       const seed_unit_t *u2, const seed_fn_decl_t *f2,
                                       char *model_out, size_t model_cap) {
    /* -1 = skipped, 0 = PROVED, 1 = REFUTED */
    if (smt_fn_has_slice_or_arena(u1, f1) || smt_fn_has_slice_or_arena(u2, f2)) return -1;
    if (f1->param_count != f2->param_count || f1->param_count > SEED_MAX_PARAMS) return -1;
    smt_init(&g_smt_ctx);
    smt_val_t args[SEED_MAX_PARAMS];
    uint32_t z = smt_const(&g_smt_ctx, UINT64_C(0));
    for (uint32_t pi = 0U; pi < f1->param_count; ++pi) {
        uint32_t ti = f1->params[pi].type_idx;
        if (ti < u1->type_count && !u1->types[ti].is_alias) {
            args[pi].is_struct = true;
            args[pi].struct_ti = ti;
            args[pi].id = 0U;
            for (uint32_t fi = 0U; fi < SEED_MAX_FIELDS; ++fi) args[pi].fields[fi] = z;
            for (uint32_t fi = 0U; fi < u1->types[ti].field_count && fi < SEED_MAX_FIELDS; ++fi) {
                if (u1->types[ti].fields[fi].type_kind != (uint8_t)SEED_TY_VECTOR) {
                    args[pi].fields[fi] = smt_new_param(&g_smt_ctx, pi * 32U + fi);
                }
            }
        } else {
            uint32_t pid = smt_new_param(&g_smt_ctx, pi);
            smt_add_param_domain(&g_smt_ctx, u1, f1, pi, pid);
            args[pi] = smt_val_scalar(pid);
        }
    }
    uint32_t t = smt_bool_const(&g_smt_ctx, true);
    smt_val_t r1, r2;
    if (!smt_eval_fn_inline(&g_smt_ctx, u1, f1, args, f1->param_count, t, 0U, &r1)) return -1;
    if (!smt_eval_fn_inline(&g_smt_ctx, u2, f2, args, f2->param_count, t, 0U, &r2)) return -1;
    if (r1.is_struct != r2.is_struct) return -1;
    if (r1.is_struct) {
        if (r1.struct_ti >= u1->type_count) return -1;
        uint32_t fc = u1->types[r1.struct_ti].field_count;
        seed_buf_puts(&g_smt_ctx.sb, "(assert (or false");
        for (uint32_t fi = 0U; fi < fc && fi < SEED_MAX_FIELDS; ++fi) {
            if (u1->types[r1.struct_ti].fields[fi].type_kind == (uint8_t)SEED_TY_VECTOR) continue;
            seed_buf_puts(&g_smt_ctx.sb, " (not (= ");
            smt_put_s(&g_smt_ctx.sb, r1.fields[fi]);
            seed_buf_putc(&g_smt_ctx.sb, ' ');
            smt_put_s(&g_smt_ctx.sb, r2.fields[fi]);
            seed_buf_puts(&g_smt_ctx.sb, "))");
        }
        seed_buf_puts(&g_smt_ctx.sb, "))\n");
    } else {
        seed_buf_puts(&g_smt_ctx.sb, "(assert (not (= ");
        smt_put_s(&g_smt_ctx.sb, r1.id);
        seed_buf_putc(&g_smt_ctx.sb, ' ');
        smt_put_s(&g_smt_ctx.sb, r2.id);
        seed_buf_puts(&g_smt_ctx.sb, ")))\n");
    }
    seed_buf_puts(&g_smt_ctx.sb, "(check-sat)\n(get-model)\n");
    if (g_smt_ctx.sb.overflow) return -1;
    int32_t zres = smt_run_z3(g_smt_buf, g_smt_ctx.sb.len, model_out, model_cap);
    return (zres == 0) ? 0 : ((zres == 1) ? 1 : -1);
}

bool seed_smt_verify_egraph_equiv(const seed_unit_t *orig_u, const seed_unit_t *opt_u,
                                  uint32_t *out_proved, uint32_t *out_skipped,
                                  uint32_t *out_refuted) {
    uint32_t proved = 0U, skipped = 0U, refuted = 0U;
    uint32_t cand_fi[SEED_MAX_FNS];
    uint32_t cand_cnt = 0U;
    int32_t results[SEED_MAX_FNS];
    smt_init(&g_smt_ctx);
    for (uint32_t fi = 0U; fi < orig_u->fn_count && fi < opt_u->fn_count; ++fi) {
        const seed_fn_decl_t *f1 = &orig_u->fns[fi];
        if (f1->is_test || f1->is_prop) continue;
        const seed_fn_decl_t *f2 = &opt_u->fns[fi];
        if (smt_fn_has_slice_or_arena(orig_u, f1) || smt_fn_has_slice_or_arena(opt_u, f2) ||
            f1->param_count != f2->param_count || f1->param_count > SEED_MAX_PARAMS) {
            skipped++;
            continue;
        }
        size_t saved_len = g_smt_ctx.sb.len;
        uint32_t saved_id = g_smt_ctx.next_id;
        uint32_t saved_bid = g_smt_ctx.next_bid;
        seed_buf_puts(&g_smt_ctx.sb, "(push 1)\n");
        smt_val_t args[SEED_MAX_PARAMS];
        bool args_ok = true;
        for (uint32_t pi = 0U; pi < f1->param_count; ++pi) {
            uint32_t ti = f1->params[pi].type_idx;
            if (ti < orig_u->type_count && !orig_u->types[ti].is_alias) {
                const seed_type_decl_t *td = &orig_u->types[ti];
                if (td->field_count > SEED_MAX_FIELDS) { args_ok = false; break; }
                args[pi].is_struct = true;
                args[pi].struct_ti = ti;
                args[pi].id = 0U;
                for (uint32_t ffi = 0U; ffi < td->field_count; ++ffi) {
                    if (td->fields[ffi].type_kind == (uint8_t)SEED_TY_VECTOR) {
                        args[pi].fields[ffi] = smt_const(&g_smt_ctx, UINT64_C(0));
                    } else {
                        uint32_t fid = smt_new_param(&g_smt_ctx, pi * 32U + ffi);
                        args[pi].fields[ffi] = fid;
                    }
                }
            } else {
                uint32_t pid = smt_new_param(&g_smt_ctx, pi);
                smt_add_param_domain(&g_smt_ctx, orig_u, f1, pi, pid);
                args[pi] = smt_val_scalar(pid);
            }
        }
        uint32_t t = smt_bool_const(&g_smt_ctx, true);
        smt_val_t r1, r2;
        bool ok = args_ok &&
                  smt_eval_fn_inline(&g_smt_ctx, orig_u, f1, args, f1->param_count, t, 0U, &r1) &&
                  smt_eval_fn_inline(&g_smt_ctx, opt_u, f2, args, f2->param_count, t, 0U, &r2) &&
                  (r1.is_struct == r2.is_struct);
        if (ok && r1.is_struct) {
            if (r1.struct_ti >= orig_u->type_count) ok = false;
            else {
                uint32_t fc = orig_u->types[r1.struct_ti].field_count;
                seed_buf_puts(&g_smt_ctx.sb, "(assert (or false");
                for (uint32_t ffi = 0U; ffi < fc && ffi < SEED_MAX_FIELDS; ++ffi) {
                    if (orig_u->types[r1.struct_ti].fields[ffi].type_kind == (uint8_t)SEED_TY_VECTOR) continue;
                    seed_buf_puts(&g_smt_ctx.sb, " (not (= ");
                    smt_put_s(&g_smt_ctx.sb, r1.fields[ffi]);
                    seed_buf_putc(&g_smt_ctx.sb, ' ');
                    smt_put_s(&g_smt_ctx.sb, r2.fields[ffi]);
                    seed_buf_puts(&g_smt_ctx.sb, "))");
                }
                seed_buf_puts(&g_smt_ctx.sb, "))\n");
            }
        } else if (ok) {
            seed_buf_puts(&g_smt_ctx.sb, "(assert (not (= ");
            smt_put_s(&g_smt_ctx.sb, r1.id);
            seed_buf_putc(&g_smt_ctx.sb, ' ');
            smt_put_s(&g_smt_ctx.sb, r2.id);
            seed_buf_puts(&g_smt_ctx.sb, ")))\n");
        }
        if (ok && !g_smt_ctx.sb.overflow && g_smt_ctx.sb.len + 64U < SMT_BUF_CAP) {
            seed_buf_puts(&g_smt_ctx.sb, "(check-sat)\n(pop 1)\n");
            cand_fi[cand_cnt++] = fi;
        } else {
            g_smt_ctx.sb.len = saved_len;
            g_smt_ctx.sb.overflow = false;
            if (saved_len < SMT_BUF_CAP) g_smt_buf[saved_len] = '\0';
            g_smt_ctx.next_id = saved_id;
            g_smt_ctx.next_bid = saved_bid;
            /* Retry standalone only if buffer was getting full, else skip */
            if (args_ok && g_smt_ctx.sb.len + 4096U >= SMT_BUF_CAP) {
                char model[512];
                int32_t sr = smt_check_two_fns_equiv(orig_u, f1, opt_u, f2, model, sizeof(model));
                if (sr == 0) proved++;
                else if (sr == 1) {
                    char fn_n[SEED_MAX_IDENT];
                    seed_sym_read(orig_u, f1->name_sym, fn_n, sizeof(fn_n));
                    fprintf(stderr, "TV_EGRAPH_FAIL fn=%s status=REFUTED model=%s\n", fn_n, model);
                    refuted++;
                } else skipped++;
            } else {
                skipped++;
            }
        }
    }
    if (cand_cnt > 0U) {
        (void)smt_run_z3_batch(g_smt_buf, g_smt_ctx.sb.len, results, cand_cnt);
        for (uint32_t ci = 0U; ci < cand_cnt; ++ci) {
            uint32_t fi = cand_fi[ci];
            const seed_fn_decl_t *f1 = &orig_u->fns[fi];
            const seed_fn_decl_t *f2 = &opt_u->fns[fi];
            if (results[ci] == 0) {
                proved++;
            } else if (results[ci] == 1) {
                char model[512];
                (void)smt_check_two_fns_equiv(orig_u, f1, opt_u, f2, model, sizeof(model));
                char fn_n[SEED_MAX_IDENT];
                seed_sym_read(orig_u, f1->name_sym, fn_n, sizeof(fn_n));
                fprintf(stderr, "TV_EGRAPH_FAIL fn=%s status=REFUTED model=%s\n", fn_n, model);
                refuted++;
            } else {
                /* Per-fn retry on batch timeout */
                char model[512];
                int32_t sr = smt_check_two_fns_equiv(orig_u, f1, opt_u, f2, model, sizeof(model));
                if (sr == 0) proved++;
                else if (sr == 1) {
                    char fn_n[SEED_MAX_IDENT];
                    seed_sym_read(orig_u, f1->name_sym, fn_n, sizeof(fn_n));
                    fprintf(stderr, "TV_EGRAPH_FAIL fn=%s status=REFUTED model=%s\n", fn_n, model);
                    refuted++;
                } else skipped++;
            }
        }
    }
    if (out_proved) *out_proved = proved;
    if (out_skipped) *out_skipped = skipped;
    if (out_refuted) *out_refuted = refuted;
    return refuted == 0U;
}

static int32_t smt_check_fn_wasm_equiv(const seed_unit_t *u, const seed_fn_decl_t *fn,
                                       const uint8_t *wasm, const smt_wmod_t *wm,
                                       uint32_t wfn_idx, char *model_out, size_t model_cap) {
    if (smt_fn_has_slice_or_arena(u, fn) || fn->param_count > SEED_MAX_PARAMS) return -1;
    if (fn->ret_slot < u->slot_count) {
        uint8_t rk = u->slots[fn->ret_slot].type_kind;
        if (rk == (uint8_t)SEED_TY_STRUCT || rk == (uint8_t)SEED_TY_CELL64) return -1;
    }
    for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
        uint32_t ti = fn->params[pi].type_idx;
        if (ti < u->type_count && !u->types[ti].is_alias) return -1;
    }
    smt_init(&g_smt_ctx);
    smt_val_t args[SEED_MAX_PARAMS];
    uint32_t wargs[SEED_MAX_PARAMS];
    for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
        uint32_t pid = smt_new_param(&g_smt_ctx, pi);
        smt_add_param_domain(&g_smt_ctx, u, fn, pi, pid);
        args[pi] = smt_val_scalar(pid);
        wargs[pi] = pid;
    }
    uint32_t t = smt_bool_const(&g_smt_ctx, true);
    smt_val_t sr;
    if (!smt_eval_fn_inline(&g_smt_ctx, u, fn, args, fn->param_count, t, 0U, &sr)) return -1;
    uint32_t wr = 0U;
    if (!smt_lift_wasm_fn(&g_smt_ctx, wasm, wm, wfn_idx, wargs, 0U, &wr)) return -1;
    seed_buf_puts(&g_smt_ctx.sb, "(assert (not (= ");
    smt_put_s(&g_smt_ctx.sb, sr.id);
    seed_buf_putc(&g_smt_ctx.sb, ' ');
    smt_put_s(&g_smt_ctx.sb, wr);
    seed_buf_puts(&g_smt_ctx.sb, ")))\n(check-sat)\n(get-model)\n");
    if (g_smt_ctx.sb.overflow) return -1;
    int32_t zres = smt_run_z3(g_smt_buf, g_smt_ctx.sb.len, model_out, model_cap);
    return (zres == 0) ? 0 : ((zres == 1) ? 1 : -1);
}

int seed_prove_cli_main(uint32_t argc, char **argv) {
    if (argc < 2U) {
        puts("Usage: seed prove <in.seed> [--strict]");
        return 1;
    }
    const char *path = argv[1];
    bool strict = false;
    for (uint32_t i = 2U; i < argc; ++i) {
        if (seed_streq(argv[i], "--strict")) strict = true;
    }
    if (!seed_parse_file_with_imports(&g_smt_unit, path) || g_smt_unit.diag_count > 0U ||
        !seed_air_check_and_erase(&g_smt_unit) || g_smt_unit.diag_count > 0U) {
        seed_buf_t db;
        seed_buf_init(&db, g_smt_aux, sizeof(g_smt_aux));
        seed_diag_format_agent(&g_smt_unit, &db);
        fputs(g_smt_aux, stderr);
        return 2;
    }
    uint32_t total = 0U, proved = 0U, skipped = 0U, refuted = 0U;
    uint32_t cand_fi[SEED_MAX_FNS];
    uint32_t cand_ac[SEED_MAX_FNS];
    uint32_t cand_cnt = 0U;
    int32_t results[SEED_MAX_FNS];
    smt_init(&g_smt_ctx);
    for (uint32_t fi = 0U; fi < g_smt_unit.fn_count; ++fi) {
        const seed_fn_decl_t *fn = &g_smt_unit.fns[fi];
        if (!fn->is_prop) continue;
        total++;
        char pname[SEED_MAX_IDENT];
        seed_sym_read(&g_smt_unit, fn->recv_sym, pname, sizeof(pname));
        size_t saved_len = g_smt_ctx.sb.len;
        uint32_t saved_id = g_smt_ctx.next_id;
        uint32_t saved_bid = g_smt_ctx.next_bid;
        g_smt_ctx.assert_cnt = 0U;
        g_smt_ctx.collect_asserts = true;
        seed_buf_puts(&g_smt_ctx.sb, "(push 1)\n");
        smt_val_t locals[SMT_MAX_VARS];
        uint32_t z = smt_const(&g_smt_ctx, UINT64_C(0));
        for (uint32_t i = 0U; i < SMT_MAX_VARS; ++i) locals[i] = smt_val_scalar(z);
        for (uint32_t pi = 0U; pi < fn->param_count && pi < SMT_MAX_VARS; ++pi) {
            uint32_t pid = smt_new_param(&g_smt_ctx, pi);
            smt_add_param_domain(&g_smt_ctx, &g_smt_unit, fn, pi, pid);
            locals[pi] = smt_val_scalar(pid);
        }
        uint32_t t = smt_bool_const(&g_smt_ctx, true);
        smt_val_t dummy;
        if (!smt_eval_node(&g_smt_ctx, &g_smt_unit, fn, fn->body_root, locals, t, 0U, 0U, &dummy) ||
            g_smt_ctx.assert_cnt == 0U || g_smt_ctx.sb.overflow ||
            g_smt_ctx.sb.len + 128U >= SMT_BUF_CAP) {
            g_smt_ctx.sb.len = saved_len;
            g_smt_ctx.sb.overflow = false;
            if (saved_len < SMT_BUF_CAP) g_smt_buf[saved_len] = '\0';
            g_smt_ctx.next_id = saved_id;
            g_smt_ctx.next_bid = saved_bid;
            printf("PROVE_SKIP prop=%s\n", pname[0] ? pname : "unnamed");
            skipped++;
            continue;
        }
        seed_buf_puts(&g_smt_ctx.sb, "(assert (or false");
        for (uint32_t ai = 0U; ai < g_smt_ctx.assert_cnt; ++ai) {
            seed_buf_puts(&g_smt_ctx.sb, " (and ");
            smt_put_b(&g_smt_ctx.sb, g_smt_ctx.asserts[ai].guard_bool);
            seed_buf_puts(&g_smt_ctx.sb, " (not (= ");
            smt_put_s(&g_smt_ctx.sb, g_smt_ctx.asserts[ai].lhs_id);
            seed_buf_putc(&g_smt_ctx.sb, ' ');
            smt_put_s(&g_smt_ctx.sb, g_smt_ctx.asserts[ai].rhs_id);
            seed_buf_puts(&g_smt_ctx.sb, ")))");
        }
        seed_buf_puts(&g_smt_ctx.sb, "))\n(check-sat)\n(pop 1)\n");
        cand_fi[cand_cnt] = fi;
        cand_ac[cand_cnt] = g_smt_ctx.assert_cnt;
        cand_cnt++;
    }
    if (cand_cnt > 0U) {
        (void)smt_run_z3_batch(g_smt_buf, g_smt_ctx.sb.len, results, cand_cnt);
        for (uint32_t ci = 0U; ci < cand_cnt; ++ci) {
            const seed_fn_decl_t *fn = &g_smt_unit.fns[cand_fi[ci]];
            char pname[SEED_MAX_IDENT];
            seed_sym_read(&g_smt_unit, fn->recv_sym, pname, sizeof(pname));
            if (results[ci] == 0) {
                printf("PROVE_OK prop=%s params=%u assertions=%u domain=ALL_INPUTS status=PROVED\n",
                       pname[0] ? pname : "unnamed", fn->param_count, cand_ac[ci]);
                proved++;
            } else if (results[ci] == 1) {
                /* Re-run just this property to extract counterexample model */
                smt_init(&g_smt_ctx);
                g_smt_ctx.collect_asserts = true;
                smt_val_t locals[SMT_MAX_VARS];
                uint32_t z = smt_const(&g_smt_ctx, UINT64_C(0));
                for (uint32_t i = 0U; i < SMT_MAX_VARS; ++i) locals[i] = smt_val_scalar(z);
                for (uint32_t pi = 0U; pi < fn->param_count && pi < SMT_MAX_VARS; ++pi) {
                    uint32_t pid = smt_new_param(&g_smt_ctx, pi);
                    smt_add_param_domain(&g_smt_ctx, &g_smt_unit, fn, pi, pid);
                    locals[pi] = smt_val_scalar(pid);
                }
                uint32_t t = smt_bool_const(&g_smt_ctx, true);
                smt_val_t dummy;
                (void)smt_eval_node(&g_smt_ctx, &g_smt_unit, fn, fn->body_root, locals, t, 0U, 0U, &dummy);
                seed_buf_puts(&g_smt_ctx.sb, "(assert (or false");
                for (uint32_t ai = 0U; ai < g_smt_ctx.assert_cnt; ++ai) {
                    seed_buf_puts(&g_smt_ctx.sb, " (and ");
                    smt_put_b(&g_smt_ctx.sb, g_smt_ctx.asserts[ai].guard_bool);
                    seed_buf_puts(&g_smt_ctx.sb, " (not (= ");
                    smt_put_s(&g_smt_ctx.sb, g_smt_ctx.asserts[ai].lhs_id);
                    seed_buf_putc(&g_smt_ctx.sb, ' ');
                    smt_put_s(&g_smt_ctx.sb, g_smt_ctx.asserts[ai].rhs_id);
                    seed_buf_puts(&g_smt_ctx.sb, ")))");
                }
                seed_buf_puts(&g_smt_ctx.sb, "))\n(check-sat)\n(get-model)\n");
                char model[1024];
                (void)smt_run_z3(g_smt_buf, g_smt_ctx.sb.len, model, sizeof(model));
                printf("PROVE_FAIL prop=%s params=%u status=REFUTED model=%s\n",
                       pname[0] ? pname : "unnamed", fn->param_count, model);
                refuted++;
            } else {
                printf("PROVE_SKIP prop=%s reason=unknown\n", pname[0] ? pname : "unnamed");
                skipped++;
            }
        }
    }
    printf("PROVE_SUMMARY file=%s proved=%u/%u skipped=%u refuted=%u\n",
           path, proved, total, skipped, refuted);
    if (refuted > 0U) return 2;
    if (strict && (total == 0U || skipped > 0U)) return 2;
    return 0;
}

static bool smt_fn_eligible_asm_refine(const seed_unit_t *u, const seed_fn_decl_t *fn) {
    if (fn->is_test || fn->is_prop) return false;
    if ((fn->effect_mask & (SEED_EFF_GPU | SEED_EFF_HOST_IO)) != 0U) return false;
    if (smt_fn_has_slice_or_arena(u, fn)) return false;
    if (fn->param_count > 6U || fn->betti1 > 4U) return false;
    if (fn->ret_slot < u->slot_count) {
        uint8_t rk = u->slots[fn->ret_slot].type_kind;
        if (rk == (uint8_t)SEED_TY_STRUCT || rk == (uint8_t)SEED_TY_CELL64) return false;
    }
    for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
        uint32_t ti = fn->params[pi].type_idx;
        if (ti < u->type_count && !u->types[ti].is_alias) return false;
    }
    return true;
}

static bool smt_node_has_op_heavy(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 64U) return false;
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_STEP || n->op == SEED_OP_MUL_SHR ||
        n->op == SEED_OP_CLZ || n->op == SEED_OP_CTZ || n->op == SEED_OP_CALL) {
        return true;
    }
    if (n->op == SEED_OP_CONST || n->op == SEED_OP_BOOL || n->op == SEED_OP_BVAR) return false;
    if (n->op == SEED_OP_IF) {
        return smt_node_has_op_heavy(u, n->a, depth + 1U) ||
               smt_node_has_op_heavy(u, n->b, depth + 1U) ||
               smt_node_has_op_heavy(u, n->c & 0xFFFFU, depth + 1U);
    }
    return smt_node_has_op_heavy(u, n->a, depth + 1U) ||
           smt_node_has_op_heavy(u, n->b, depth + 1U);
}

bool seed_smt_verify_wasm_equiv(const seed_unit_t *u, uint32_t *out_proved,
                                uint32_t *out_skipped, uint32_t *out_refuted) {
    uint32_t wm_proved = 0U, wm_skip = 0U, wm_refuted = 0U;
    size_t wlen = seed_emit_wasm_ex(u, g_smt_wasm, sizeof(g_smt_wasm), 0U);
    bool wm_ok = (wlen > 0U) && smt_parse_wasm(g_smt_wasm, wlen, &g_wmod);
    uint32_t cand_fi[SEED_MAX_FNS];
    uint32_t cand_widx[SEED_MAX_FNS];
    uint32_t cand_cnt = 0U;
    int32_t results[SEED_MAX_FNS];
    smt_init(&g_smt_ctx);
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        const seed_fn_decl_t *fn = &u->fns[fi];
        if (fn->is_test || fn->is_prop) continue;
        if (!wm_ok || smt_fn_has_slice_or_arena(u, fn) || fn->param_count > SEED_MAX_PARAMS) {
            wm_skip++;
            continue;
        }
        bool bad_ty = false;
        if (fn->ret_slot < u->slot_count) {
            uint8_t rk = u->slots[fn->ret_slot].type_kind;
            if (rk == (uint8_t)SEED_TY_STRUCT || rk == (uint8_t)SEED_TY_CELL64) bad_ty = true;
        }
        for (uint32_t pi = 0U; pi < fn->param_count && !bad_ty; ++pi) {
            uint32_t ti = fn->params[pi].type_idx;
            if (ti < u->type_count && !u->types[ti].is_alias) bad_ty = true;
        }
        if (bad_ty) { wm_skip++; continue; }
        char fname[SEED_MAX_IDENT];
        seed_sym_read(u, fn->name_sym, fname, sizeof(fname));
        int32_t widx = -1;
        for (uint32_t ei = 0U; ei < g_wmod.exp_count; ++ei) {
            if (seed_streq(g_wmod.exp_names[ei], fname)) {
                widx = (int32_t)g_wmod.exp_fn_idx[ei];
                break;
            }
        }
        if (widx < 0) { wm_skip++; continue; }
        size_t saved_len = g_smt_ctx.sb.len;
        uint32_t saved_id = g_smt_ctx.next_id;
        uint32_t saved_bid = g_smt_ctx.next_bid;
        seed_buf_puts(&g_smt_ctx.sb, "(push 1)\n");
        smt_val_t args[SEED_MAX_PARAMS];
        uint32_t wargs[SEED_MAX_PARAMS];
        for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
            uint32_t pid = smt_new_param(&g_smt_ctx, pi);
            smt_add_param_domain(&g_smt_ctx, u, fn, pi, pid);
            args[pi] = smt_val_scalar(pid);
            wargs[pi] = pid;
        }
        uint32_t t = smt_bool_const(&g_smt_ctx, true);
        smt_val_t sr;
        uint32_t wr = 0U;
        if (smt_eval_fn_inline(&g_smt_ctx, u, fn, args, fn->param_count, t, 0U, &sr) &&
            smt_lift_wasm_fn(&g_smt_ctx, g_smt_wasm, &g_wmod, (uint32_t)widx, wargs, 0U, &wr) &&
            !g_smt_ctx.sb.overflow && g_smt_ctx.sb.len + 64U < SMT_BUF_CAP) {
            seed_buf_puts(&g_smt_ctx.sb, "(assert (not (= ");
            smt_put_s(&g_smt_ctx.sb, sr.id);
            seed_buf_putc(&g_smt_ctx.sb, ' ');
            smt_put_s(&g_smt_ctx.sb, wr);
            seed_buf_puts(&g_smt_ctx.sb, ")))\n(check-sat)\n(pop 1)\n");
            cand_fi[cand_cnt] = fi;
            cand_widx[cand_cnt] = (uint32_t)widx;
            cand_cnt++;
        } else {
            g_smt_ctx.sb.len = saved_len;
            g_smt_ctx.sb.overflow = false;
            if (saved_len < SMT_BUF_CAP) g_smt_buf[saved_len] = '\0';
            g_smt_ctx.next_id = saved_id;
            g_smt_ctx.next_bid = saved_bid;
            wm_skip++;
        }
    }
    if (cand_cnt > 0U) {
        (void)smt_run_z3_batch(g_smt_buf, g_smt_ctx.sb.len, results, cand_cnt);
        for (uint32_t ci = 0U; ci < cand_cnt; ++ci) {
            const seed_fn_decl_t *fn = &u->fns[cand_fi[ci]];
            char fname[SEED_MAX_IDENT];
            seed_sym_read(u, fn->name_sym, fname, sizeof(fname));
            if (results[ci] == 0) {
                wm_proved++;
            } else if (results[ci] == 1) {
                char model[512];
                (void)smt_check_fn_wasm_equiv(u, fn, g_smt_wasm, &g_wmod, cand_widx[ci],
                                              model, sizeof(model));
                fprintf(stderr, "TV_WASM_FAIL fn=%s status=REFUTED model=%s\n", fname, model);
                wm_refuted++;
            } else {
                char model[512];
                int32_t r = smt_check_fn_wasm_equiv(u, fn, g_smt_wasm, &g_wmod, cand_widx[ci],
                                                    model, sizeof(model));
                if (r == 0) wm_proved++;
                else if (r == 1) {
                    fprintf(stderr, "TV_WASM_FAIL fn=%s status=REFUTED model=%s\n", fname, model);
                    wm_refuted++;
                } else wm_skip++;
            }
        }
    }
    if (out_proved) *out_proved = wm_proved;
    if (out_skipped) *out_skipped = wm_skip;
    if (out_refuted) *out_refuted = wm_refuted;
    return wm_refuted == 0U;
}

int seed_verify_tv_cli_main(uint32_t argc, char **argv) {
    if (argc < 2U) {
        puts("Usage: seed verify-tv <in.seed> [--asm] [--strict]");
        return 1;
    }
    const char *path = argv[1];
    bool do_asm = false;
    bool strict = false;
    for (uint32_t i = 2U; i < argc; ++i) {
        if (seed_streq(argv[i], "--asm")) do_asm = true;
        else if (seed_streq(argv[i], "--strict")) strict = true;
    }
    if (!seed_parse_file_with_imports(&g_smt_unit, path) || g_smt_unit.diag_count > 0U ||
        !seed_air_check_and_erase(&g_smt_unit) || g_smt_unit.diag_count > 0U) {
        seed_buf_t db;
        seed_buf_init(&db, g_smt_aux, sizeof(g_smt_aux));
        seed_diag_format_agent(&g_smt_unit, &db);
        fputs(g_smt_aux, stderr);
        return 2;
    }

    uint32_t total_fns = 0U;
    for (uint32_t fi = 0U; fi < g_smt_unit.fn_count; ++fi) {
        if (!g_smt_unit.fns[fi].is_test && !g_smt_unit.fns[fi].is_prop) total_fns++;
    }

    /* Stage A: E-Graph Opt Translation Validation (SDAG == OPT_SDAG) */
    g_smt_unit2 = g_smt_unit;
    uint32_t eg_proved = 0U, eg_skip = 0U, eg_refuted = 0U;
    (void)seed_egraph_optimize(&g_smt_unit2, 8U, NULL, NULL);
    (void)seed_smt_verify_egraph_equiv(&g_smt_unit, &g_smt_unit2, &eg_proved, &eg_skip, &eg_refuted);

    /* Stage B: Raw WASM 1.0 Binary Translation Validation (SDAG == RAW_WASM) */
    uint32_t wm_proved = 0U, wm_skip = 0U, wm_refuted = 0U;
    (void)seed_smt_verify_wasm_equiv(&g_smt_unit, &wm_proved, &wm_skip, &wm_refuted);

    /* Stage C (optional --asm): ARM64/x86_64 Clang -O2 ASM <-> Lean 4 via `auditor refine` */
    uint32_t asm_proved = 0U, asm_elig = 0U, asm_ir_fb = 0U, asm_unk = 0U, asm_failed = 0U;
    if (do_asm) {
        const char *aud = getenv("AUDITOR");
        if (!aud || aud[0] == '\0') aud = "auditor";
        char hpath[128], cpath[128], lpath[128], rlog[128];
        snprintf(hpath, sizeof(hpath), "/tmp/seed_tv_%ld.h", (long)getpid());
        snprintf(cpath, sizeof(cpath), "/tmp/seed_tv_%ld.c", (long)getpid());
        snprintf(lpath, sizeof(lpath), "/tmp/seed_tv_%ld.lean", (long)getpid());
        snprintf(rlog, sizeof(rlog), "/tmp/seed_tv_%ld.log", (long)getpid());
        seed_buf_t hb, lb, cb;
        seed_buf_init(&hb, g_smt_aux, sizeof(g_smt_aux));
        seed_buf_init(&lb, g_smt_lean, sizeof(g_smt_lean));
        if (seed_emit_c17(&g_smt_unit, &hb, true) &&
            seed_emit_lean_spec_ex(&g_smt_unit, &lb, false)) {
            seed_buf_init(&cb, g_smt_buf, sizeof(g_smt_buf));
            seed_buf_puts(&cb, "#define SEED_REFINE_MODE 1\n#include \"");
            seed_buf_puts(&cb, hpath);
            seed_buf_puts(&cb, "\"\n\n");
            for (uint32_t fi = 0U; fi < g_smt_unit.fn_count; ++fi) {
                const seed_fn_decl_t *fn = &g_smt_unit.fns[fi];
                if (!smt_fn_eligible_asm_refine(&g_smt_unit, fn)) continue;
                if (smt_node_has_op_heavy(&g_smt_unit, fn->body_root, 0U)) continue;
                char fname[SEED_MAX_IDENT];
                seed_sym_read(&g_smt_unit, fn->name_sym, fname, sizeof(fname));
                seed_buf_puts(&cb, "uint64_t exp_");
                seed_buf_puts(&cb, fname);
                seed_buf_putc(&cb, '(');
                if (fn->param_count == 0U) seed_buf_puts(&cb, "void");
                for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
                    if (pi > 0U) seed_buf_puts(&cb, ", ");
                    seed_buf_puts(&cb, "uint64_t p");
                    seed_buf_put_u64(&cb, (uint64_t)pi);
                }
                seed_buf_puts(&cb, ") { return seed_fn_");
                seed_buf_puts(&cb, fname);
                seed_buf_putc(&cb, '(');
                for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
                    if (pi > 0U) seed_buf_puts(&cb, ", ");
                    seed_buf_putc(&cb, 'p');
                    seed_buf_put_u64(&cb, (uint64_t)pi);
                }
                seed_buf_puts(&cb, "); }\n");
            }
            FILE *hf = fopen(hpath, "wb"), *cf = fopen(cpath, "wb"), *lf = fopen(lpath, "wb");
            if (hf && cf && lf) {
                (void)fwrite(g_smt_aux, 1U, hb.len, hf);
                (void)fwrite(g_smt_buf, 1U, cb.len, cf);
                (void)fwrite(g_smt_lean, 1U, lb.len, lf);
                fclose(hf); fclose(cf); fclose(lf);
                for (uint32_t fi = 0U; fi < g_smt_unit.fn_count; ++fi) {
                    const seed_fn_decl_t *fn = &g_smt_unit.fns[fi];
                    if (!smt_fn_eligible_asm_refine(&g_smt_unit, fn)) continue;
                    if (smt_node_has_op_heavy(&g_smt_unit, fn->body_root, 0U)) continue;
                    char fname[SEED_MAX_IDENT];
                    seed_sym_read(&g_smt_unit, fn->name_sym, fname, sizeof(fname));
                    asm_elig++;
                    uint64_t ckey = smt_refine_cache_key(fname, g_smt_aux, hb.len,
                                                         g_smt_lean, lb.len);
                    char cached = smt_cache_get(ckey);
                    if (cached == 'A') { asm_proved++; continue; }
                    if (cached == 'I') { asm_ir_fb++; continue; }
                    if (cached == 'U') { asm_unk++; continue; }
                    char cmd[640];
                    snprintf(cmd, sizeof(cmd),
                             "%s refine %s --fn exp_%s --spec %s --spec-fn seed_fn_%s "
                             "--opt O2 --asm --timeout-ms 5000 --strict >%s 2>&1",
                             aud, cpath, fname, lpath, fname, rlog);
                    int rc = system(cmd);
                    if (rc != -1 && WIFEXITED(rc) && WEXITSTATUS(rc) == 0) {
                        asm_proved++;
                        smt_cache_put(ckey, 'A');
                    } else {
                        /* Distinguish unsupported target opcode (e.g. AArch64 ccmp) or ASM Z3 UNKNOWN timeout from REFUTED */
                        bool unsup = false;
                        FILE *rf = fopen(rlog, "rb");
                        if (rf) {
                            char lbuf[1024];
                            size_t rn = fread(lbuf, 1U, sizeof(lbuf) - 1U, rf);
                            fclose(rf);
                            lbuf[rn] = '\0';
                            for (size_t k = 0U; k + 7U <= rn; ++k) {
                                if ((k + 11U <= rn &&
                                     lbuf[k] == 'u' && lbuf[k + 1U] == 'n' &&
                                     lbuf[k + 2U] == 's' && lbuf[k + 3U] == 'u' &&
                                     lbuf[k + 4U] == 'p' && lbuf[k + 5U] == 'p' &&
                                     lbuf[k + 6U] == 'o' && lbuf[k + 7U] == 'r' &&
                                     lbuf[k + 8U] == 't' && lbuf[k + 9U] == 'e' &&
                                     lbuf[k + 10U] == 'd') ||
                                    (lbuf[k] == 'U' && lbuf[k + 1U] == 'N' &&
                                     lbuf[k + 2U] == 'K' && lbuf[k + 3U] == 'N' &&
                                     lbuf[k + 4U] == 'O' && lbuf[k + 5U] == 'W' &&
                                     lbuf[k + 6U] == 'N')) {
                                    unsup = true;
                                    break;
                                }
                            }
                        }
                        if (unsup) {
                            snprintf(cmd, sizeof(cmd),
                                     "%s refine %s --fn exp_%s --spec %s --spec-fn seed_fn_%s "
                                     "--opt O2 --timeout-ms 5000 --strict >%s 2>&1",
                                     aud, cpath, fname, lpath, fname, rlog);
                            int irc = system(cmd);
                            if (irc != -1 && WIFEXITED(irc) && WEXITSTATUS(irc) == 0) {
                                asm_ir_fb++;
                                smt_cache_put(ckey, 'I');
                            } else {
                                bool ir_unk = false;
                                FILE *irf = fopen(rlog, "rb");
                                if (irf) {
                                    char lbuf[1024];
                                    size_t rn = fread(lbuf, 1U, sizeof(lbuf) - 1U, irf);
                                    fclose(irf);
                                    lbuf[rn] = '\0';
                                    for (size_t k = 0U; k + 7U <= rn; ++k) {
                                        if (lbuf[k] == 'U' && lbuf[k + 1U] == 'N' &&
                                            lbuf[k + 2U] == 'K' && lbuf[k + 3U] == 'N' &&
                                            lbuf[k + 4U] == 'O' && lbuf[k + 5U] == 'W' &&
                                            lbuf[k + 6U] == 'N') {
                                            ir_unk = true;
                                            break;
                                        }
                                    }
                                }
                                if (ir_unk) {
                                    asm_unk++;
                                    smt_cache_put(ckey, 'U');
                                } else {
                                    fprintf(stderr, "TV_ASM_FAIL fn=%s (ir_fallback_failed)\n", fname);
                                    asm_failed++;
                                }
                            }
                        } else {
                            fprintf(stderr, "TV_ASM_FAIL fn=%s\n", fname);
                            asm_failed++;
                        }
                    }
                }
            } else {
                if (hf) fclose(hf);
                if (cf) fclose(cf);
                if (lf) fclose(lf);
            }
            (void)remove(hpath);
            (void)remove(cpath);
            (void)remove(lpath);
            (void)remove(rlog);
        }
    }

    uint32_t total_refuted = eg_refuted + wm_refuted + asm_failed;
    if (total_refuted > 0U) {
        fprintf(stderr, "VERIFY_TV_FAIL file=%s egraph=%u/%u wasm=%u/%u asm=%u/%u(ir=%u) refuted=%u\n",
                path, eg_proved, total_fns, wm_proved, total_fns, asm_proved, asm_elig, asm_ir_fb,
                total_refuted);
        return 2;
    }
    if (strict && eg_proved == 0U && wm_proved == 0U) {
        fprintf(stderr, "VERIFY_TV_FAIL file=%s no functions proved\n", path);
        return 2;
    }
    printf("VERIFY_TV_OK file=%s egraph=%u/%u(skip=%u) wasm=%u/%u(skip=%u) asm=%u/%u(ir=%u,unk=%u) refuted=0\n",
           path, eg_proved, total_fns, eg_skip, wm_proved, total_fns, wm_skip,
           asm_proved, asm_elig, asm_ir_fb, asm_unk);
    return 0;
}

/* --- v3.1 CEGAR Guarded QF_BV Prover & Exact `(get-value ...)` Extractor --- */

static void smt_emit_cegar_guard_asserts(smt_ctx_t *c, const uint32_t *pids, uint32_t nparams,
                                         const seed_cegar_atom_t *guards, uint32_t guard_cnt) {
    for (uint32_t gi = 0U; gi < guard_cnt; ++gi) {
        const seed_cegar_atom_t *g = &guards[gi];
        if (g->p0 >= nparams) continue;
        uint32_t s0 = pids[g->p0];
        if (g->op == (uint8_t)SEED_CG_LE_PARAM || g->op == (uint8_t)SEED_CG_LT_PARAM ||
            g->op == (uint8_t)SEED_CG_ADD_LE_CONST) {
            if (g->p1 >= nparams) continue;
            uint32_t s1 = pids[g->p1];
            if (g->op == (uint8_t)SEED_CG_ADD_LE_CONST) {
                uint32_t sc = smt_const(c, g->imm);
                seed_buf_puts(&c->sb, "(assert (and (bvule (bvadd ");
                smt_put_s(&c->sb, s0);
                seed_buf_putc(&c->sb, ' ');
                smt_put_s(&c->sb, s1);
                seed_buf_puts(&c->sb, ") ");
                smt_put_s(&c->sb, sc);
                seed_buf_puts(&c->sb, ") (bvuge (bvadd ");
                smt_put_s(&c->sb, s0);
                seed_buf_putc(&c->sb, ' ');
                smt_put_s(&c->sb, s1);
                seed_buf_puts(&c->sb, ") ");
                smt_put_s(&c->sb, s0);
                seed_buf_puts(&c->sb, ")))\n");
            } else {
                const char *cmp = (g->op == (uint8_t)SEED_CG_LE_PARAM)
                                      ? (g->is_signed ? "bvsle" : "bvule")
                                      : (g->is_signed ? "bvslt" : "bvult");
                seed_buf_puts(&c->sb, "(assert (");
                seed_buf_puts(&c->sb, cmp);
                seed_buf_putc(&c->sb, ' ');
                smt_put_s(&c->sb, s0);
                seed_buf_putc(&c->sb, ' ');
                smt_put_s(&c->sb, s1);
                seed_buf_puts(&c->sb, "))\n");
            }
            continue;
        }
        uint32_t sc = smt_const(c, g->imm);
        if (g->op == (uint8_t)SEED_CG_NEQ_CONST) {
            seed_buf_puts(&c->sb, "(assert (not (= ");
            smt_put_s(&c->sb, s0);
            seed_buf_putc(&c->sb, ' ');
            smt_put_s(&c->sb, sc);
            seed_buf_puts(&c->sb, ")))\n");
        } else if (g->op == (uint8_t)SEED_CG_MASK_ZERO) {
            seed_buf_puts(&c->sb, "(assert (= (bvand ");
            smt_put_s(&c->sb, s0);
            seed_buf_putc(&c->sb, ' ');
            smt_put_s(&c->sb, sc);
            seed_buf_puts(&c->sb, ") #x0000000000000000))\n");
        } else {
            const char *cmp = "bvule";
            if (g->op == (uint8_t)SEED_CG_GT_CONST) cmp = g->is_signed ? "bvsgt" : "bvugt";
            else if (g->op == (uint8_t)SEED_CG_GE_CONST) cmp = g->is_signed ? "bvsge" : "bvuge";
            else if (g->op == (uint8_t)SEED_CG_LT_CONST) cmp = g->is_signed ? "bvslt" : "bvult";
            else if (g->op == (uint8_t)SEED_CG_LE_CONST) cmp = g->is_signed ? "bvsle" : "bvule";
            seed_buf_puts(&c->sb, "(assert (");
            seed_buf_puts(&c->sb, cmp);
            seed_buf_putc(&c->sb, ' ');
            smt_put_s(&c->sb, s0);
            seed_buf_putc(&c->sb, ' ');
            smt_put_s(&c->sb, sc);
            seed_buf_puts(&c->sb, "))\n");
        }
    }
}

static uint32_t smt_hex_digit(char ch, bool *ok) {
    if (ch >= '0' && ch <= '9') { *ok = true; return (uint32_t)(ch - '0'); }
    if (ch >= 'a' && ch <= 'f') { *ok = true; return (uint32_t)(ch - 'a') + 10U; }
    if (ch >= 'A' && ch <= 'F') { *ok = true; return (uint32_t)(ch - 'A') + 10U; }
    *ok = false;
    return 0U;
}

static void smt_parse_get_values(const char *txt, const uint32_t *pids, uint32_t nparams,
                                 uint64_t *out_vals) {
    for (uint32_t pi = 0U; pi < nparams; ++pi) {
        out_vals[pi] = UINT64_C(0);
        char tok[32];
        snprintf(tok, sizeof(tok), "s%u", pids[pi]);
        size_t tlen = seed_strlen(tok);
        for (size_t i = 0U; txt[i] != '\0'; ++i) {
            if (txt[i] != 's') continue;
            if (i > 0U && ((txt[i - 1U] >= 'a' && txt[i - 1U] <= 'z') ||
                           (txt[i - 1U] >= 'A' && txt[i - 1U] <= 'Z') ||
                           (txt[i - 1U] >= '0' && txt[i - 1U] <= '9') ||
                           txt[i - 1U] == '_')) {
                continue;
            }
            bool match = true;
            for (size_t k = 0U; k < tlen; ++k) {
                if (txt[i + k] != tok[k]) { match = false; break; }
            }
            if (!match) continue;
            char after = txt[i + tlen];
            if (after != ' ' && after != '\t' && after != '\n' && after != '\r') continue;
            size_t j = i + tlen;
            while (txt[j] == ' ' || txt[j] == '\t' || txt[j] == '\n' || txt[j] == '\r') j++;
            if (txt[j] == '#' && txt[j + 1U] == 'x') {
                j += 2U;
                uint64_t v = UINT64_C(0);
                for (uint32_t d = 0U; d < 16U && txt[j] != '\0'; ++d) {
                    bool ok = false;
                    uint32_t hv = smt_hex_digit(txt[j], &ok);
                    if (!ok) break;
                    v = (v << 4U) | (uint64_t)hv;
                    j++;
                }
                out_vals[pi] = v;
                break;
            } else if (txt[j] == '#' && txt[j + 1U] == 'b') {
                j += 2U;
                uint64_t v = UINT64_C(0);
                for (uint32_t d = 0U; d < 64U && (txt[j] == '0' || txt[j] == '1'); ++d) {
                    v = (v << 1U) | (uint64_t)(txt[j] == '1' ? 1U : 0U);
                    j++;
                }
                out_vals[pi] = v;
                break;
            }
        }
    }
}

int32_t seed_smt_prove_prop_guarded(const seed_unit_t *u, uint32_t fn_idx,
                                    const seed_cegar_atom_t *guards, uint32_t guard_cnt,
                                    seed_smt_prop_res_t *out_res) {
    if (!out_res) return 2;
    out_res->status = 2;
    out_res->param_count = 0U;
    out_res->asserts_checked = 0U;
    for (uint32_t i = 0U; i < SEED_MAX_PARAMS; ++i) out_res->cx_vals[i] = UINT64_C(0);
    if (!u || fn_idx >= u->fn_count) return 2;
    const seed_fn_decl_t *fn = &u->fns[fn_idx];
    if (!fn->is_prop) return 2;
    out_res->param_count = fn->param_count;

    smt_init(&g_smt_ctx);
    g_smt_ctx.assert_cnt = 0U;
    g_smt_ctx.collect_asserts = true;
    smt_val_t locals[SMT_MAX_VARS];
    uint32_t pids[SEED_MAX_PARAMS];
    for (uint32_t i = 0U; i < SEED_MAX_PARAMS; ++i) pids[i] = 0U;
    uint32_t z = smt_const(&g_smt_ctx, UINT64_C(0));
    for (uint32_t i = 0U; i < SMT_MAX_VARS; ++i) locals[i] = smt_val_scalar(z);
    for (uint32_t pi = 0U; pi < fn->param_count && pi < SEED_MAX_PARAMS; ++pi) {
        uint32_t pid = smt_new_param(&g_smt_ctx, pi);
        smt_add_param_domain(&g_smt_ctx, u, fn, pi, pid);
        pids[pi] = pid;
        locals[pi] = smt_val_scalar(pid);
    }
    if (guards && guard_cnt > 0U) {
        smt_emit_cegar_guard_asserts(&g_smt_ctx, pids, fn->param_count, guards, guard_cnt);
    }
    uint32_t t = smt_bool_const(&g_smt_ctx, true);
    smt_val_t dummy;
    if (!smt_eval_node(&g_smt_ctx, u, fn, fn->body_root, locals, t, 0U, 0U, &dummy) ||
        g_smt_ctx.assert_cnt == 0U || g_smt_ctx.sb.overflow ||
        g_smt_ctx.sb.len + 256U >= SMT_BUF_CAP) {
        return 2;
    }
    out_res->asserts_checked = g_smt_ctx.assert_cnt;
    seed_buf_puts(&g_smt_ctx.sb, "(assert (or false");
    for (uint32_t ai = 0U; ai < g_smt_ctx.assert_cnt; ++ai) {
        seed_buf_puts(&g_smt_ctx.sb, " (and ");
        smt_put_b(&g_smt_ctx.sb, g_smt_ctx.asserts[ai].guard_bool);
        seed_buf_puts(&g_smt_ctx.sb, " (not (= ");
        smt_put_s(&g_smt_ctx.sb, g_smt_ctx.asserts[ai].lhs_id);
        seed_buf_putc(&g_smt_ctx.sb, ' ');
        smt_put_s(&g_smt_ctx.sb, g_smt_ctx.asserts[ai].rhs_id);
        seed_buf_puts(&g_smt_ctx.sb, ")))");
    }
    seed_buf_puts(&g_smt_ctx.sb, "))\n(check-sat)\n");
    if (fn->param_count > 0U) {
        seed_buf_puts(&g_smt_ctx.sb, "(get-value (");
        for (uint32_t pi = 0U; pi < fn->param_count && pi < SEED_MAX_PARAMS; ++pi) {
            if (pi > 0U) seed_buf_putc(&g_smt_ctx.sb, ' ');
            smt_put_s(&g_smt_ctx.sb, pids[pi]);
        }
        seed_buf_puts(&g_smt_ctx.sb, "))\n");
    }
    char val_buf[2048];
    int32_t zres = smt_run_z3(g_smt_buf, g_smt_ctx.sb.len, val_buf, sizeof(val_buf));
    if (zres == 0) {
        out_res->status = 0;
    } else if (zres == 1) {
        out_res->status = 1;
        if (fn->param_count > 0U) {
            smt_parse_get_values(val_buf, pids, fn->param_count, out_res->cx_vals);
        }
    } else {
        out_res->status = 2;
    }
    return out_res->status;
}

bool seed_smt_guard_is_sat(const seed_unit_t *u, uint32_t fn_idx,
                           const seed_cegar_atom_t *guards, uint32_t guard_cnt) {
    if (!u || fn_idx >= u->fn_count) return false;
    const seed_fn_decl_t *fn = &u->fns[fn_idx];
    if (fn->param_count == 0U) return true;
    smt_init(&g_smt_ctx);
    uint32_t pids[SEED_MAX_PARAMS];
    for (uint32_t pi = 0U; pi < fn->param_count && pi < SEED_MAX_PARAMS; ++pi) {
        uint32_t pid = smt_new_param(&g_smt_ctx, pi);
        smt_add_param_domain(&g_smt_ctx, u, fn, pi, pid);
        pids[pi] = pid;
    }
    if (guards && guard_cnt > 0U) {
        smt_emit_cegar_guard_asserts(&g_smt_ctx, pids, fn->param_count, guards, guard_cnt);
    }
    seed_buf_puts(&g_smt_ctx.sb, "(check-sat)\n");
    return smt_run_z3(g_smt_buf, g_smt_ctx.sb.len, NULL, 0U) == 1;
}
