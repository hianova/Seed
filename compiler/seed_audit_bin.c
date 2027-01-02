/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include "seed_common.h"

/* ============================================================================
 * SEED_AUDIT_BIN — Native Binary Self-Verifier (Zero objdump, Zero nm, Zero Heap)
 * ============================================================================
 * Replaces external `auditor asm/ct/wasm/gpu` dependencies for Seed outputs:
 *   - seed audit-bin --arm64 [--pure-gpr] [--zero-undef] [--no-path-leaks] [--branchless] [--strict] <file.o...>
 *   - seed audit-bin --wasm  [--ring0] [--no-path-leaks] [--strict] <file.wasm...>
 *   - seed audit-bin --gpu   [--strict] <file.wgsl...>
 * ============================================================================ */

static uint8_t g_ab_buf[2097152];

static uint32_t ab_rd_le32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8U) |
           ((uint32_t)p[2] << 16U) | ((uint32_t)p[3] << 24U);
}

static uint64_t ab_rd_le64(const uint8_t *p) {
    return (uint64_t)ab_rd_le32(p) | ((uint64_t)ab_rd_le32(p + 4U) << 32U);
}

static uint64_t ab_rd_uleb(const uint8_t *buf, size_t len, size_t *pos, bool *ok) {
    uint64_t res = UINT64_C(0);
    uint32_t sh = 0U;
    while (*pos < len && sh < 64U) {
        uint8_t b = buf[(*pos)++];
        if (sh == 63U && (b & 0x7EU) != 0U) {
            *ok = false;
            return UINT64_C(0);
        }
        res |= ((uint64_t)(b & 0x7FU) << sh);
        if ((b & 0x80U) == 0U) return res;
        sh += 7U;
    }
    *ok = false;
    return UINT64_C(0);
}

static void ab_skip_sleb(const uint8_t *buf, size_t len, size_t *pos, bool *ok) {
    uint32_t sh = 0U;
    while (*pos < len && sh < 64U) {
        uint8_t b = buf[(*pos)++];
        if (sh == 63U && b != 0x00U && b != 0x7FU) {
            *ok = false;
            return;
        }
        if ((b & 0x80U) == 0U) return;
        sh += 7U;
    }
    *ok = false;
}

static size_t ab_read_file(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return 0U;
    size_t n = fread(g_ab_buf, 1U, sizeof(g_ab_buf), fp);
    if (n == sizeof(g_ab_buf) && fgetc(fp) != EOF) {
        fclose(fp);
        return 0U; /* reject oversized file instead of silently truncating */
    }
    fclose(fp);
    return n;
}

static bool ab_streq_bounded(const uint8_t *buf, size_t pos, size_t end, const char *want) {
    size_t wl = seed_strlen(want);
    if (pos > end || wl >= end - pos) return false;
    for (size_t i = 0U; i < wl; ++i) {
        if (buf[pos + i] != (uint8_t)want[i]) return false;
    }
    return buf[pos + wl] == 0U;
}

static bool ab_match_icase_xor(const uint8_t *b, const uint8_t *pat_xor, size_t pl) {
    for (size_t i = 0U; i < pl; ++i) {
        uint8_t c1 = b[i];
        uint8_t c2 = (uint8_t)(pat_xor[i] ^ 0x5AU);
        if (c1 >= 'A' && c1 <= 'Z') c1 = (uint8_t)(c1 + 32U);
        if (c2 >= 'A' && c2 <= 'Z') c2 = (uint8_t)(c2 + 32U);
        if (c1 != c2) return false;
    }
    return true;
}

static uint32_t ab_count_path_leaks(const uint8_t *buf, size_t len) {
    /* Patterns stored XOR 0x5A so seed_audit_bin.o contains zero literal host paths */
    static const uint8_t p0[7]  = { '/'^0x5A, 'U'^0x5A, 's'^0x5A, 'e'^0x5A, 'r'^0x5A, 's'^0x5A, '/'^0x5A };
    static const uint8_t p1[6]  = { '/'^0x5A, 'h'^0x5A, 'o'^0x5A, 'm'^0x5A, 'e'^0x5A, '/'^0x5A };
    static const uint8_t p2[9]  = { 'C'^0x5A, ':'^0x5A, '\\'^0x5A, 'U'^0x5A, 's'^0x5A, 'e'^0x5A, 'r'^0x5A, 's'^0x5A, '\\'^0x5A };
    static const uint8_t p3[13] = { '/'^0x5A, 'v'^0x5A, 'a'^0x5A, 'r'^0x5A, '/'^0x5A, 'f'^0x5A, 'o'^0x5A, 'l'^0x5A, 'd'^0x5A, 'e'^0x5A, 'r'^0x5A, 's'^0x5A, '/'^0x5A };
    static const uint8_t *const kPats[4] = { p0, p1, p2, p3 };
    static const size_t kLens[4] = { 7U, 6U, 9U, 13U };
    uint32_t leaks = 0U;
    for (size_t i = 0U; i < len; ++i) {
        for (uint32_t k = 0U; k < 4U; ++k) {
            size_t pl = kLens[k];
            if (pl <= len - i && ab_match_icase_xor(buf + i, kPats[k], pl)) {
                leaks++;
                i += pl - 1U;
                break;
            }
        }
    }
    return leaks;
}

/* --- 1. Native ARM64 Mach-O Decoder & Verifier --- */

static bool ab_is_arm64_int_vec_ls(uint32_t w) {
    uint32_t grp = (w >> 27U) & 0x7U;
    /* 128-bit Q-register LDR/STR (imm, unscaled, reg-off): bits[29:27]=111, size=00, opc[1]=1 */
    if (grp == 0x7U && (w >> 30U) == 0U && ((w >> 23U) & 1U) == 1U) {
        return true;
    }
    /* 128-bit Q-register LDP/STP: bits[29:27]=101, opc=10 */
    if (grp == 0x5U && (w >> 30U) == 2U) {
        return true;
    }
    /* Advanced SIMD LD1/ST1..LD4/ST4 raw lane transfer: bit31=0, bits[29:27]=001, bits[24:23]=00 */
    if (grp == 0x1U && (w >> 31U) == 0U && ((w >> 23U) & 3U) == 0U) {
        return true;
    }
    return false;
}

static bool ab_is_arm64_int_vec_dp(uint32_t w) {
    /* op0 == 0x7 (bits[28:25] == 0111): Advanced SIMD Vector & Crypto (allowlist exact int R^k) */
    uint32_t bit31 = (w >> 31U) & 1U;
    uint32_t bit24 = (w >> 24U) & 1U;
    if (bit31 == 1U) {
        /* ARMv8.2-A Crypto EOR3/BCAX/RAX1/XAR (0xCE..) */
        return bit24 == 0U;
    }
    if (bit24 == 1U) {
        if (((w >> 10U) & 1U) == 0U) return false;
        uint32_t immh = (w >> 19U) & 0x1FU;
        if (immh == 0U) {
            /* Modified immediate: MOVI/MVNI/ORR/BIC (cmode == 0xF is FMOV -> FP!) */
            uint32_t cmode = (w >> 12U) & 0xFU;
            return cmode != 0xFU;
        }
        /* Shift by immediate: exact integer SHL/USHR/SSHR/USRA/SSRA/SLI/SRI/SHRN/SSHLL/USHLL */
        uint32_t sop = (w >> 11U) & 0x1FU;
        return sop == 0x00U || sop == 0x02U || sop == 0x08U || sop == 0x0AU ||
               sop == 0x10U || sop == 0x14U;
    }
    /* bit31 == 0, bit24 == 0 */
    if (((w >> 21U) & 1U) == 1U && ((w >> 10U) & 1U) == 1U) {
        /* Three-same exact integer vector ops (FP ops all have opc >= 0x18) */
        uint32_t opc = (w >> 11U) & 0x1FU;
        return opc == 0x01U || opc == 0x03U || (opc >= 0x05U && opc <= 0x08U) ||
               (opc >= 0x0CU && opc <= 0x13U) || (opc == 0x17U && ((w >> 29U) & 1U) == 0U);
    }
    if (((w >> 21U) & 0xFU) == 0U && ((w >> 15U) & 1U) == 0U) {
        /* Copy (DUP/INS/UMOV/SMOV), EXT, TBL/TBX */
        if (((w >> 10U) & 1U) == 1U) return true;
        if (((w >> 29U) & 1U) == 1U) return true;
        if (((w >> 11U) & 1U) == 0U) return true;
    }
    if (((w >> 29U) & 1U) == 0U && ((w >> 21U) & 1U) == 0U &&
        ((w >> 15U) & 1U) == 0U && ((w >> 11U) & 1U) == 1U && ((w >> 10U) & 1U) == 0U) {
        /* Permute: UZP1/2, TRN1/2, ZIP1/2 */
        return true;
    }
    if (((w >> 17U) & 0x1FU) == 0x10U && ((w >> 10U) & 3U) == 2U) {
        /* Two-reg misc exact integer: REV64/32/16, CLS/CLZ, CNT/NOT/RBIT, ABS/NEG */
        uint32_t opc2 = (w >> 12U) & 0x1FU;
        return opc2 == 0x00U || opc2 == 0x01U || opc2 == 0x04U ||
               opc2 == 0x05U || opc2 == 0x0BU;
    }
    return false;
}

static bool ab_audit_arm64_mem(const uint8_t *buf, size_t len,
                               bool pure_gpr, bool ring_vec, bool zero_undef,
                               bool no_path_leaks, bool branchless,
                               const char *filter_fn,
                               uint32_t *out_funcs, uint32_t *out_insns,
                               uint32_t *out_fp, uint32_t *out_int_vec, uint32_t *out_div,
                               uint32_t *out_ind, uint32_t *out_cond,
                               uint32_t *out_undef, uint32_t *out_leaks) {
    if (len < 32U || ab_rd_le32(buf) != UINT32_C(0xFEEDFACF) ||
        ab_rd_le32(buf + 4U) != UINT32_C(0x0100000C)) {
        return false;
    }
    uint32_t ncmds = ab_rd_le32(buf + 16U);
    uint32_t sizeofcmds = ab_rd_le32(buf + 20U);
    if ((size_t)sizeofcmds > len - 32U) return false;
    size_t pos = 32U;
    uint32_t text_off = 0U, text_sz = 0U, text_sect_idx = 0U, sect_idx = 0U;
    uint32_t symoff = 0U, nsyms = 0U, stroff = 0U, strsize = 0U;
    for (uint32_t ci = 0U; ci < ncmds; ++ci) {
        if (pos > len || len - pos < 8U) return false;
        uint32_t cmd = ab_rd_le32(buf + pos);
        uint32_t cmdsize = ab_rd_le32(buf + pos + 4U);
        if (cmdsize < 8U || cmdsize > len - pos) return false;
        if (cmd == UINT32_C(0x19) && cmdsize >= 72U) { /* LC_SEGMENT_64 */
            uint32_t nsects = ab_rd_le32(buf + pos + 64U);
            size_t sp = pos + 72U;
            size_t cmd_end = pos + (size_t)cmdsize;
            if ((size_t)nsects > (cmd_end - sp) / 80U) return false;
            for (uint32_t si = 0U; si < nsects; ++si) {
                sect_idx++;
                if (buf[sp] == '_' && buf[sp + 1U] == '_' && buf[sp + 2U] == 't' &&
                    buf[sp + 3U] == 'e' && buf[sp + 4U] == 'x' && buf[sp + 5U] == 't' &&
                    buf[sp + 6U] == 0U) {
                    uint64_t tsz64 = ab_rd_le64(buf + sp + 40U);
                    if (tsz64 > (uint64_t)len) return false;
                    text_sz = (uint32_t)tsz64;
                    text_off = ab_rd_le32(buf + sp + 48U);
                    text_sect_idx = sect_idx;
                }
                sp += 80U;
            }
        } else if (cmd == UINT32_C(0x02) && cmdsize >= 24U) { /* LC_SYMTAB */
            symoff = ab_rd_le32(buf + pos + 8U);
            nsyms = ab_rd_le32(buf + pos + 12U);
            stroff = ab_rd_le32(buf + pos + 16U);
            strsize = ab_rd_le32(buf + pos + 20U);
        }
        pos += (size_t)cmdsize;
    }

    if (text_sz > 0U && (text_off == 0U || (size_t)text_off > len ||
                         (size_t)text_sz > len - (size_t)text_off)) {
        return false;
    }
    if ((size_t)symoff > len || (size_t)stroff > len) {
        return false;
    }
    size_t str_end = ((size_t)strsize <= len - (size_t)stroff)
                         ? ((size_t)stroff + (size_t)strsize)
                         : len;
    size_t max_syms = (len - (size_t)symoff) / 16U;

    uint32_t funcs = 0U, undef = 0U;
    uint32_t total_words = (text_off > 0U) ? (text_sz / 4U) : 0U;
    uint32_t fn_start_w = 0U, fn_end_w = total_words;
    bool fn_found = (filter_fn == NULL);
    for (uint32_t si = 0U; si < nsyms && (size_t)si < max_syms; ++si) {
        size_t np = (size_t)symoff + (size_t)si * 16U;
        uint32_t sidx = ab_rd_le32(buf + np);
        uint8_t n_type = buf[np + 4U];
        uint8_t n_sect = buf[np + 5U];
        uint64_t val = ab_rd_le64(buf + np + 8U);
        if ((n_type & 0x0EU) == 0U && (n_type & 0x01U) != 0U) {
            undef++;
        } else if ((n_type & 0x0EU) == 0x0EU && text_sect_idx != 0U && n_sect == text_sect_idx) {
            funcs++;
            if (filter_fn != NULL && sidx < strsize &&
                (size_t)sidx < str_end - (size_t)stroff) {
                size_t spos = (size_t)stroff + (size_t)sidx;
                if (ab_streq_bounded(buf, spos, str_end, filter_fn) ||
                    (buf[spos] == '_' && spos + 1U < str_end &&
                     ab_streq_bounded(buf, spos + 1U, str_end, filter_fn))) {
                    if (val > (uint64_t)text_sz) return false;
                    fn_start_w = (uint32_t)(val / UINT64_C(4));
                    fn_found = true;
                }
            }
        }
    }
    if (filter_fn != NULL) {
        if (!fn_found || fn_start_w >= total_words) return false;
        fn_end_w = total_words;
        for (uint32_t si = 0U; si < nsyms && (size_t)si < max_syms; ++si) {
            size_t np = (size_t)symoff + (size_t)si * 16U;
            uint8_t n_type = buf[np + 4U];
            uint8_t n_sect = buf[np + 5U];
            uint64_t val = ab_rd_le64(buf + np + 8U);
            if ((n_type & 0x0EU) == 0x0EU && text_sect_idx != 0U && n_sect == text_sect_idx &&
                val <= (uint64_t)text_sz) {
                uint32_t sw = (uint32_t)(val / UINT64_C(4));
                if (sw > fn_start_w && sw < fn_end_w) fn_end_w = sw;
            }
        }
        funcs = 1U;
    }

    uint32_t insns = 0U, fp_ops = 0U, int_vec = 0U, div_c = 0U, ind_br = 0U, cond_br = 0U;
    if (text_off > 0U && text_sz > 0U) {
        for (uint32_t i = fn_start_w; i < fn_end_w; ++i) {
            uint32_t w = ab_rd_le32(buf + (size_t)text_off + (size_t)i * 4U);
            insns++;
            uint32_t op0 = (w >> 25U) & 0xFU;
            /* Decouple true FP/SVE decoherence from exact integer direct-product ring R^k NEON */
            if (op0 == 0x7U) {
                if (ab_is_arm64_int_vec_dp(w)) int_vec++;
                else fp_ops++;
            } else if (op0 == 0xFU || op0 == 0x2U) {
                /* Scalar FP / AdvSIMD Scalar (op0=1111) or SVE (op0=0010): always forbidden in Ring-0 */
                fp_ops++;
            } else if ((op0 & 0x5U) == 0x4U && ((w >> 26U) & 1U) == 1U &&
                       ((w >> 27U) & 1U) == 1U) {
                /* SIMD/FP load/store class (op0 = 0110 or 1110) */
                if (ab_is_arm64_int_vec_ls(w)) int_vec++;
                else fp_ops++;
            }
            /* UDIV (0x1AC00800) / SDIV (0x1AC00C00), 32- and 64-bit */
            if ((w & UINT32_C(0x7FE0F800)) == UINT32_C(0x1AC00800)) {
                div_c++;
            }
            /* Uncond branch (reg): BR, BLR, RET xN (N!=30), PAC BRAA/BLRAA, ERET, DRPS */
            if ((w & UINT32_C(0xFE000000)) == UINT32_C(0xD6000000) &&
                w != UINT32_C(0xD65F03C0)) {
                ind_br++;
            }
            /* Conditional branches: B.cond, CBZ/CBNZ, TBZ/TBNZ */
            if ((w & UINT32_C(0xFF000010)) == UINT32_C(0x54000000) ||
                (w & UINT32_C(0x7E000000)) == UINT32_C(0x34000000) ||
                (w & UINT32_C(0x7E000000)) == UINT32_C(0x36000000)) {
                cond_br++;
            }
        }
    }

    uint32_t leaks = ab_count_path_leaks(buf, len);
    *out_funcs += funcs;
    *out_insns += insns;
    *out_fp += fp_ops;
    *out_int_vec += int_vec;
    *out_div += div_c;
    *out_ind += ind_br;
    *out_cond += cond_br;
    *out_undef += undef;
    *out_leaks += leaks;

    bool ok = true;
    if (pure_gpr && (fp_ops > 0U || int_vec > 0U || div_c > 0U || ind_br > 0U)) ok = false;
    if (ring_vec && (fp_ops > 0U || div_c > 0U || ind_br > 0U)) ok = false;
    if (zero_undef && undef > 0U) ok = false;
    if (no_path_leaks && leaks > 0U) ok = false;
    if (branchless && cond_br > 0U) ok = false;
    return ok;
}

/* --- 2. Native WASM 1.0 Ring-0 Verifier --- */

bool seed_audit_wasm_buf(const uint8_t *buf, size_t len, bool ring0, bool no_path_leaks,
                         uint32_t *out_imports, uint32_t *out_bad_ops, uint32_t *out_leaks) {
    uint32_t imports = 0U, bad_ops = 0U;
    uint32_t leaks = ab_count_path_leaks(buf, len);
    if (out_imports) *out_imports = 0U;
    if (out_bad_ops) *out_bad_ops = 0U;
    if (out_leaks) *out_leaks = leaks;
    if (len < 8U || buf[0] != 0x00U || buf[1] != 0x61U || buf[2] != 0x73U || buf[3] != 0x6DU ||
        buf[4] != 0x01U || buf[5] != 0x00U || buf[6] != 0x00U || buf[7] != 0x00U) {
        return false;
    }
    size_t pos = 8U;
    bool ok = true;
    while (pos < len) {
        uint8_t sec_id = buf[pos++];
        uint64_t sec_len = ab_rd_uleb(buf, len, &pos, &ok);
        if (!ok || sec_len > (uint64_t)(len - pos)) return false;
        size_t sec_end = pos + (size_t)sec_len;
        if (sec_id == 2U && sec_len > 0U) { /* Import section */
            size_t sp = pos;
            uint64_t cnt = ab_rd_uleb(buf, sec_end, &sp, &ok);
            if (!ok || cnt > (uint64_t)(UINT32_C(0xFFFFFFFF) - imports)) return false;
            imports += (uint32_t)cnt;
        } else if (ring0 && sec_id == 1U) { /* Type section: ban f32/f64/v128 */
            size_t sp = pos;
            uint64_t tcnt = ab_rd_uleb(buf, sec_end, &sp, &ok);
            if (!ok) return false;
            for (uint64_t ti = UINT64_C(0); ti < tcnt; ++ti) {
                if (sp >= sec_end || buf[sp++] != 0x60U) return false;
                uint64_t pc = ab_rd_uleb(buf, sec_end, &sp, &ok);
                if (!ok || pc > (uint64_t)(sec_end - sp)) return false;
                for (uint64_t pi = UINT64_C(0); pi < pc; ++pi) {
                    uint8_t vt = buf[sp++];
                    if (vt == 0x7DU || vt == 0x7CU || vt == 0x7BU) bad_ops++;
                }
                uint64_t rc = ab_rd_uleb(buf, sec_end, &sp, &ok);
                if (!ok || rc > (uint64_t)(sec_end - sp)) return false;
                for (uint64_t ri = UINT64_C(0); ri < rc; ++ri) {
                    uint8_t vt = buf[sp++];
                    if (vt == 0x7DU || vt == 0x7CU || vt == 0x7BU) bad_ops++;
                }
            }
        } else if (ring0 && sec_id == 6U) { /* Global section: ban float/v128 types & init ops */
            size_t sp = pos;
            uint64_t gcnt = ab_rd_uleb(buf, sec_end, &sp, &ok);
            if (!ok) return false;
            for (uint64_t gi = UINT64_C(0); gi < gcnt; ++gi) {
                if (sp + 2U > sec_end) return false;
                uint8_t vt = buf[sp++];
                if (vt == 0x7DU || vt == 0x7CU || vt == 0x7BU) bad_ops++;
                sp++; /* mutability byte */
                bool saw_end = false;
                while (sp < sec_end) {
                    uint8_t op = buf[sp++];
                    if (op == 0x0BU) { saw_end = true; break; }
                    if (op == 0x43U || op == 0x44U || op == 0xFDU || op == 0xFCU ||
                        op == 0xFBU || op == 0xFEU) {
                        bad_ops++;
                        saw_end = true;
                        gi = gcnt; /* stop decoding subsequent globals conservatively */
                        break;
                    }
                    if (op == 0x41U || op == 0x42U) {
                        ab_skip_sleb(buf, sec_end, &sp, &ok);
                        if (!ok) return false;
                    } else if (op == 0x23U) {
                        (void)ab_rd_uleb(buf, sec_end, &sp, &ok);
                        if (!ok) return false;
                    }
                }
                if (!saw_end) return false;
            }
        } else if (ring0 && sec_id == 10U) { /* Code section opcode check */
            size_t sp = pos;
            uint64_t fcnt = ab_rd_uleb(buf, sec_end, &sp, &ok);
            if (!ok) return false;
            for (uint64_t fi = UINT64_C(0); fi < fcnt; ++fi) {
                if (sp >= sec_end) return false;
                uint64_t fsz = ab_rd_uleb(buf, sec_end, &sp, &ok);
                if (!ok || fsz > (uint64_t)(sec_end - sp)) return false;
                size_t fend = sp + (size_t)fsz;
                uint64_t ldecl = ab_rd_uleb(buf, fend, &sp, &ok);
                if (!ok) return false;
                for (uint64_t li = UINT64_C(0); li < ldecl; ++li) {
                    (void)ab_rd_uleb(buf, fend, &sp, &ok);
                    if (!ok || sp >= fend) return false;
                    uint8_t vt = buf[sp++];
                    if (vt == 0x7DU || vt == 0x7CU || vt == 0x7BU) bad_ops++;
                }
                while (sp < fend) {
                    uint8_t op = buf[sp++];
                    if (op == 0x11U || op == 0x40U || op == 0xFDU ||
                        op == 0xFBU || op == 0xFEU ||
                        (op >= 0x6DU && op <= 0x70U) ||
                        (op >= 0x7FU && op <= 0x82U) ||
                        (op >= 0x43U && op <= 0x44U) ||
                        (op >= 0x5BU && op <= 0x66U) ||
                        (op >= 0x8BU && op <= 0xA6U) ||
                        (op >= 0xA8U && op <= 0xABU) ||
                        (op >= 0xAEU && op <= 0xBFU)) {
                        bad_ops++;
                        break; /* conservatively stop decoding this function body */
                    }
                    /* Skip immediates for safe opcode scanning */
                    if (op == 0x02U || op == 0x03U || op == 0x04U) {
                        if (sp < fend && (buf[sp] == 0x7DU || buf[sp] == 0x7CU || buf[sp] == 0x7BU)) {
                            bad_ops++;
                            break;
                        }
                        (void)ab_rd_uleb(buf, fend, &sp, &ok);
                        if (!ok) return false;
                    } else if (op == 0x41U || op == 0x42U) {
                        ab_skip_sleb(buf, fend, &sp, &ok);
                        if (!ok) return false;
                    } else if (op == 0x0CU || op == 0x0DU || op == 0x10U || op == 0x20U || op == 0x21U ||
                               op == 0x22U || op == 0x23U || op == 0x24U || op == 0x3FU) {
                        (void)ab_rd_uleb(buf, fend, &sp, &ok);
                        if (!ok) return false;
                    } else if (op == 0x0EU) {
                        uint64_t lcnt = ab_rd_uleb(buf, fend, &sp, &ok);
                        if (!ok || lcnt >= (uint64_t)(fend - sp)) return false;
                        for (uint64_t li = 0U; li <= lcnt; ++li) {
                            (void)ab_rd_uleb(buf, fend, &sp, &ok);
                            if (!ok) return false;
                        }
                    } else if (op == 0xFCU) {
                        uint64_t sub = ab_rd_uleb(buf, fend, &sp, &ok);
                        if (!ok) return false;
                        if (sub == 10U) { /* memory.copy dst, src */
                            (void)ab_rd_uleb(buf, fend, &sp, &ok);
                            (void)ab_rd_uleb(buf, fend, &sp, &ok);
                            if (!ok) return false;
                        } else if (sub == 11U) { /* memory.fill dst */
                            (void)ab_rd_uleb(buf, fend, &sp, &ok);
                            if (!ok) return false;
                        } else {
                            /* Reject float trunc_sat (0..7) and unknown 0xFC ops in Ring-0 */
                            bad_ops++;
                            break;
                        }
                    } else if (op >= 0x28U && op <= 0x3EU) {
                        (void)ab_rd_uleb(buf, fend, &sp, &ok);
                        (void)ab_rd_uleb(buf, fend, &sp, &ok);
                        if (!ok) return false;
                    }
                }
                sp = fend;
            }
        }
        pos = sec_end;
    }
    if (out_imports) *out_imports = imports;
    if (out_bad_ops) *out_bad_ops = bad_ops;
    if (out_leaks) *out_leaks = leaks;
    if (ring0 && (imports > 0U || bad_ops > 0U)) return false;
    if (no_path_leaks && leaks > 0U) return false;
    return true;
}

/* --- 3. Native WGSL GPU WarpDRF Verifier --- */

static bool ab_is_word(char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
           (c >= '0' && c <= '9') || c == '_';
}

static bool ab_contains_word(const char *s, size_t sl, const char *kw) {
    size_t kl = seed_strlen(kw);
    if (kl > sl) return false;
    for (size_t i = 0U; i + kl <= sl; ++i) {
        bool ok = true;
        for (size_t k = 0U; k < kl; ++k) {
            if (s[i + k] != kw[k]) { ok = false; break; }
        }
        if (!ok) continue;
        bool l_ok = (i == 0U) || !ab_is_word(s[i - 1U]);
        bool r_ok = (i + kl == sl) || !ab_is_word(s[i + kl]);
        if (l_ok && r_ok) return true;
    }
    return false;
}

static size_t ab_skip_wgsl_comment(const char *s, size_t len, size_t i, bool *unterminated) {
    if (i + 1U < len && s[i] == '/' && s[i + 1U] == '/') {
        i += 2U;
        while (i < len && s[i] != '\n') i++;
        return i;
    }
    if (i + 1U < len && s[i] == '/' && s[i + 1U] == '*') {
        uint32_t cdepth = 1U;
        i += 2U;
        while (i < len && cdepth > 0U) {
            if (i + 1U < len && s[i] == '/' && s[i + 1U] == '*') {
                cdepth++;
                i += 2U;
            } else if (i + 1U < len && s[i] == '*' && s[i + 1U] == '/') {
                cdepth--;
                i += 2U;
            } else {
                i++;
            }
        }
        if (cdepth > 0U && unterminated) *unterminated = true;
        return i;
    }
    return i;
}

static bool ab_audit_gpu_mem(const uint8_t *buf, size_t len, uint32_t *out_vetos) {
    const char *s = (const char *)buf;
    uint32_t vetos = 0U;
    uint32_t lane_depth = 0U;
    uint32_t br_depth = 0U;
    uint32_t lane_stack[64];
    bool pending_else_lane = false;
    seed_memset_s(lane_stack, 0U, sizeof(lane_stack));

    size_t i = 0U;
    while (i < len) {
        if (s[i] == ' ' || s[i] == '\t' || s[i] == '\n' || s[i] == '\r') {
            i++;
            continue;
        }
        if (s[i] == '/' && i + 1U < len && (s[i + 1U] == '/' || s[i + 1U] == '*')) {
            bool unterm = false;
            i = ab_skip_wgsl_comment(s, len, i, &unterm);
            if (unterm) vetos++;
            continue;
        }
        /* Check banned float types & raw division */
        if (s[i] == '/') vetos++;
        if (s[i] == 'f' && i + 3U <= len &&
            ((s[i + 1U] == '3' && s[i + 2U] == '2') ||
             (s[i + 1U] == '1' && s[i + 2U] == '6') ||
             (s[i + 1U] == '6' && s[i + 2U] == '4'))) {
            bool l_ok = (i == 0U) || !ab_is_word(s[i - 1U]);
            bool r_ok = (i + 3U == len) || !ab_is_word(s[i + 3U]);
            if (l_ok && r_ok) vetos++;
        }
        if (s[i] == 'e' && i + 4U <= len &&
            s[i + 1U] == 'l' && s[i + 2U] == 's' && s[i + 3U] == 'e' &&
            (i == 0U || !ab_is_word(s[i - 1U])) &&
            (i + 4U == len || !ab_is_word(s[i + 4U]))) {
            if (pending_else_lane) {
                if (br_depth < 64U) {
                    lane_stack[br_depth] = 1U;
                    lane_depth++;
                } else {
                    vetos++;
                }
                pending_else_lane = false;
            }
            i += 4U;
            continue;
        }
        if (s[i] == 'i' && i + 2U < len && s[i + 1U] == 'f' && !ab_is_word(s[i + 2U]) &&
            (i == 0U || !ab_is_word(s[i - 1U]))) {
            pending_else_lane = false;
            size_t j = i + 2U;
            bool is_lane = false;
            size_t seg = j;
            while (j < len && s[j] != '{') {
                if (s[j] == '/' && j + 1U < len && (s[j + 1U] == '/' || s[j + 1U] == '*')) {
                    if (j > seg) {
                        if (ab_contains_word(s + seg, j - seg, "local_invocation_id") ||
                            ab_contains_word(s + seg, j - seg, "global_invocation_id") ||
                            ab_contains_word(s + seg, j - seg, "lid") ||
                            ab_contains_word(s + seg, j - seg, "gid")) {
                            is_lane = true;
                        }
                    }
                    bool unterm = false;
                    j = ab_skip_wgsl_comment(s, len, j, &unterm);
                    if (unterm) vetos++;
                    seg = j;
                    continue;
                }
                j++;
            }
            if (j > seg) {
                if (ab_contains_word(s + seg, j - seg, "local_invocation_id") ||
                    ab_contains_word(s + seg, j - seg, "global_invocation_id") ||
                    ab_contains_word(s + seg, j - seg, "lid") ||
                    ab_contains_word(s + seg, j - seg, "gid")) {
                    is_lane = true;
                }
            }
            if (br_depth < 64U) {
                lane_stack[br_depth] = is_lane ? 1U : 0U;
                if (is_lane) lane_depth++;
            } else if (is_lane) {
                vetos++;
            }
        } else if (s[i] != '}') {
            pending_else_lane = false;
        }
        if (s[i] == '{') {
            br_depth++;
        } else if (s[i] == '}') {
            pending_else_lane = false;
            if (br_depth > 0U) {
                br_depth--;
                if (br_depth < 64U && lane_stack[br_depth]) {
                    if (lane_depth > 0U) lane_depth--;
                    lane_stack[br_depth] = 0U;
                    pending_else_lane = true;
                }
            }
        }
        if (i + 16U <= len && s[i] == 'w' &&
            (i == 0U || !ab_is_word(s[i - 1U])) &&
            (i + 16U == len || !ab_is_word(s[i + 16U])) &&
            ab_contains_word(s + i, 16U, "workgroupBarrier")) {
            if (lane_depth > 0U) vetos++;
            i += 16U;
            continue;
        }
        i++;
    }
    *out_vetos += vetos;
    return vetos == 0U;
}

int seed_audit_bin_cli_main(uint32_t argc, char **argv) {
    if (argc < 2U) {
        puts("Usage: seed audit-bin (--arm64|--wasm|--gpu) [flags] <files...>");
        return 1;
    }
    uint32_t mode = 0U; /* 1=arm64, 2=wasm, 3=gpu */
    bool pure_gpr = false, ring_vec = false, zero_undef = false, no_path_leaks = false;
    bool branchless = false, ring0 = false, strict = false;
    const char *filter_fn = NULL;
    const char *files[128];
    uint32_t nfiles = 0U;

    for (uint32_t i = 1U; i < argc; ++i) {
        if (seed_streq(argv[i], "--arm64")) mode = 1U;
        else if (seed_streq(argv[i], "--wasm")) mode = 2U;
        else if (seed_streq(argv[i], "--gpu")) mode = 3U;
        else if (seed_streq(argv[i], "--pure-gpr")) pure_gpr = true;
        else if (seed_streq(argv[i], "--ring-vec")) ring_vec = true;
        else if (seed_streq(argv[i], "--zero-undef")) zero_undef = true;
        else if (seed_streq(argv[i], "--no-path-leaks")) no_path_leaks = true;
        else if (seed_streq(argv[i], "--branchless")) branchless = true;
        else if (seed_streq(argv[i], "--ring0")) ring0 = true;
        else if (seed_streq(argv[i], "--strict")) strict = true;
        else if (seed_streq(argv[i], "--fn") && i + 1U < argc) filter_fn = argv[++i];
        else if (argv[i][0] != '-' && nfiles < 128U) files[nfiles++] = argv[i];
    }
    if (mode == 0U || nfiles == 0U) {
        fputs("ERROR: seed audit-bin requires --arm64|--wasm|--gpu and at least one file\n", stderr);
        return 1;
    }

    bool all_ok = true;
    if (mode == 1U) {
        uint32_t funcs = 0U, insns = 0U, fp = 0U, int_vec = 0U, div_c = 0U, ind = 0U, cond = 0U, undef = 0U, leaks = 0U;
        for (uint32_t i = 0U; i < nfiles; ++i) {
            size_t n = ab_read_file(files[i]);
            if (n == 0U || !ab_audit_arm64_mem(g_ab_buf, n, pure_gpr, ring_vec, zero_undef, no_path_leaks,
                                                branchless, filter_fn, &funcs, &insns, &fp, &int_vec, &div_c, &ind,
                                                &cond, &undef, &leaks)) {
                all_ok = false;
            }
        }
        if (ring_vec) {
            printf("AUDIT_ARM64 files=%u funcs=%u insns=%u fp_ops=%u int_vec=%u div=%u ind_br=%u cond_br=%u undef=%u path_leaks=%u ok=%s\n",
                   nfiles, funcs, insns, fp, int_vec, div_c, ind, cond, undef, leaks, all_ok ? "true" : "false");
        } else {
            printf("AUDIT_ARM64 files=%u funcs=%u insns=%u fp_simd=%u div=%u ind_br=%u cond_br=%u undef=%u path_leaks=%u ok=%s\n",
                   nfiles, funcs, insns, fp + int_vec, div_c, ind, cond, undef, leaks, all_ok ? "true" : "false");
        }
    } else if (mode == 2U) {
        uint32_t imp = 0U, bad = 0U, leaks = 0U;
        for (uint32_t i = 0U; i < nfiles; ++i) {
            size_t n = ab_read_file(files[i]);
            uint32_t f_imp = 0U, f_bad = 0U, f_leaks = 0U;
            if (n == 0U || !seed_audit_wasm_buf(g_ab_buf, n, ring0, no_path_leaks,
                                                &f_imp, &f_bad, &f_leaks)) {
                all_ok = false;
            }
            imp += f_imp; bad += f_bad; leaks += f_leaks;
        }
        printf("AUDIT_WASM files=%u imports=%u fp_div_simd=%u path_leaks=%u ok=%s\n",
               nfiles, imp, bad, leaks, all_ok ? "true" : "false");
    } else {
        uint32_t vetos = 0U;
        for (uint32_t i = 0U; i < nfiles; ++i) {
            size_t n = ab_read_file(files[i]);
            if (n == 0U || !ab_audit_gpu_mem(g_ab_buf, n, &vetos)) {
                all_ok = false;
            }
        }
        printf("AUDIT_GPU files=%u vetos=%u ok=%s\n", nfiles, vetos, all_ok ? "true" : "false");
    }
    return (strict && !all_ok) ? 1 : 0;
}
