/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include "../compiler/seed_common.h"
#include "../build/sdag_codec_gen.h"

/* Zero-heap bit-exact parity test between pure-C17 seed_sdag.c and
 * Seed-generated apps/sdag_decoder_seed/sdag_codec.seed across real .seed modules. */

static seed_unit_t g_unit;
static uint8_t g_sdgr[262144];
static uint8_t g_sdgc[262144];
static uint8_t g_hdr64[64];
static uint8_t g_delta_buf[65536];
static uint32_t g_vals_in[SEED_MAX_SKEL];
static uint32_t g_vals_out[SEED_MAX_SKEL];

static const char *kFiles[] = {
    "tests/legacy/jet2.seed",
    "tests/legacy/searu.seed",
    "tests/legacy/lifting_fwht.seed",
    "tests/legacy/info_unitary.seed",
    "tests/legacy/sound_epistemic.seed",
    "tests/legacy/bloom_spatial.seed",
    "std/core/math.seed",
    "std/core/crypto.seed",
    "std/core/transform.seed",
    "std/core/logic.seed",
    "std/core/spatial.seed",
    "apps/ledger_engine/main.seed",
    "apps/sdag_decoder_seed/sdag_verify.seed",
    "apps/sdag_decoder_seed/sdag_codec.seed"
};

int main(void) {
    uint32_t nfiles = (uint32_t)(sizeof(kFiles) / sizeof(kFiles[0]));
    uint64_t checks = UINT64_C(0);

    for (uint32_t fi = 0U; fi < nfiles; ++fi) {
        const char *path = kFiles[fi];
        if (!seed_parse_file_with_imports(&g_unit, path)) {
            fprintf(stderr, "PARITY_FAIL parse %s\n", path);
            return 1;
        }
        (void)seed_air_check_and_erase(&g_unit);
        if (g_unit.diag_count > 0U) {
            fprintf(stderr, "PARITY_FAIL air %s diags=%u\n", path, g_unit.diag_count);
            return 1;
        }

        size_t rlen = seed_sdag_encode_row(&g_unit, g_sdgr, sizeof(g_sdgr), true);
        size_t clen = seed_sdag_encode_col_full(&g_unit, g_sdgc, sizeof(g_sdgc), true, true);
        if (rlen < 64U || clen < 64U) {
            fprintf(stderr, "PARITY_FAIL encode %s rlen=%zu clen=%zu\n", path, rlen, clen);
            return 1;
        }

        /* 1. FNV-1a-64 parity on skel, slots, and sdgc container */
        seed_slice_u8_t s_skel = { (uint8_t *)(uintptr_t)g_unit.skel,
                                   (uint64_t)g_unit.skel_count * sizeof(seed_skel_node_t) };
        seed_slice_u8_t s_slot = { (uint8_t *)(uintptr_t)g_unit.slots,
                                   (uint64_t)g_unit.slot_count * sizeof(seed_slot_rec_t) };
        seed_slice_u8_t s_sdgc = { g_sdgc, (uint64_t)clen };

        if (seed_fn_sdag_fnv1a64(s_skel) != seed_fnv1a64(g_unit.skel, (size_t)s_skel.len) ||
            seed_fn_sdag_fnv1a64(s_slot) != seed_fnv1a64(g_unit.slots, (size_t)s_slot.len) ||
            seed_fn_sdag_fnv1a64(s_sdgc) != seed_fnv1a64(g_sdgc, clen)) {
            fprintf(stderr, "PARITY_FAIL fnv1a64 %s\n", path);
            return 1;
        }
        checks += UINT64_C(3);

        /* 2. IEEE CRC-32 parity on SDGR & SDGC payloads */
        seed_slice_u8_t s_rpay = { g_sdgr + 64U, (uint64_t)(rlen - 64U) };
        seed_slice_u8_t s_cpay = { g_sdgc + 64U, (uint64_t)(clen - 64U) };
        uint32_t rcrc = seed_crc32_ieee(g_sdgr + 64U, rlen - 64U);
        uint32_t ccrc = seed_crc32_ieee(g_sdgc + 64U, clen - 64U);
        if ((uint32_t)seed_fn_sdag_crc32_ieee(s_rpay) != rcrc ||
            (uint32_t)seed_fn_sdag_crc32_ieee(s_cpay) != ccrc) {
            fprintf(stderr, "PARITY_FAIL crc32 %s\n", path);
            return 1;
        }
        checks += UINT64_C(2);

        /* 3. Verify 64B header on SDGR & SDGC + corruption detection */
        seed_slice_u8_t s_sdgr = { g_sdgr, (uint64_t)rlen };
        seed_pod_HdrCheck hr = seed_fn_sdag_verify_hdr(s_sdgr, (uint64_t)rlen);
        seed_pod_HdrCheck hc = seed_fn_sdag_verify_hdr(s_sdgc, (uint64_t)clen);
        if (hr.ok != UINT64_C(1) || hr.magic_kind != UINT64_C(1) ||
            hr.skel_count != (uint64_t)g_unit.skel_count ||
            hr.slot_count != (uint64_t)g_unit.slot_count ||
            hr.sym_bytes != (uint64_t)g_unit.sym_bytes ||
            hr.fn_count != (uint64_t)g_unit.fn_count ||
            hr.payload_bytes != (uint64_t)(rlen - 64U) ||
            hr.crc32 != (uint64_t)rcrc) {
            fprintf(stderr, "PARITY_FAIL verify_hdr SDGR %s\n", path);
            return 1;
        }
        if (hc.ok != UINT64_C(1) || hc.magic_kind != UINT64_C(2) ||
            hc.skel_count != (uint64_t)g_unit.skel_count ||
            hc.slot_count != (uint64_t)g_unit.slot_count ||
            hc.sym_bytes != (uint64_t)g_unit.sym_bytes ||
            hc.fn_count != (uint64_t)g_unit.fn_count ||
            hc.payload_bytes != (uint64_t)(clen - 64U) ||
            hc.crc32 != (uint64_t)ccrc) {
            fprintf(stderr, "PARITY_FAIL verify_hdr SDGC %s\n", path);
            return 1;
        }
        g_sdgc[64U] ^= UINT8_C(1);
        seed_pod_HdrCheck hbad = seed_fn_sdag_verify_hdr(s_sdgc, (uint64_t)clen);
        g_sdgc[64U] ^= UINT8_C(1);
        if (hbad.ok != UINT64_C(0)) {
            fprintf(stderr, "PARITY_FAIL corrupt_hdr %s\n", path);
            return 1;
        }
        checks += UINT64_C(3);

        /* 4. Exact 64B header write match against SDGC header */
        seed_pod_SdagHdr wh;
        wh.magic = SEED_SDGC_MAGIC;
        wh.version = (uint16_t)SEED_SDAG_VER;
        wh.flags = (uint16_t)(SEED_FLAG_SYMTAB | SEED_FLAG_DECLS);
        wh.skel_count = g_unit.skel_count;
        wh.slot_count = g_unit.slot_count;
        wh.sym_bytes = g_unit.sym_bytes;
        wh.fn_count = g_unit.fn_count;
        wh.skel_hash = g_unit.skel_hash;
        wh.slot_hash = g_unit.slot_hash;
        wh.pod_abi_hash = g_unit.pod_abi_hash;
        wh.total_payload_bytes = (uint64_t)(clen - 64U);
        wh.checksum_crc32 = ccrc;
        wh.reserved = UINT32_C(0);
        seed_slice_u8_t s_hdr = { g_hdr64, UINT64_C(64) };
        if (seed_fn_sdag_write_hdr(s_hdr, &wh) != UINT64_C(1)) {
            fprintf(stderr, "PARITY_FAIL write_hdr %s\n", path);
            return 1;
        }
        for (uint32_t bi = 0U; bi < 64U; ++bi) {
            if (g_hdr64[bi] != g_sdgc[bi]) {
                fprintf(stderr, "PARITY_FAIL write_hdr byte %u %s\n", bi, path);
                return 1;
            }
        }
        checks += UINT64_C(1);

        /* 5. Delta u32 encode/decode roundtrip on skel[].a */
        uint32_t sc = g_unit.skel_count;
        for (uint32_t i = 0U; i < sc; ++i) {
            g_vals_in[i] = g_unit.skel[i].a;
            g_vals_out[i] = UINT32_C(0xDEADBEEF);
        }
        seed_slice_u32_t sv_in = { g_vals_in, (uint64_t)sc };
        seed_slice_u32_t sv_out = { g_vals_out, (uint64_t)sc };
        seed_slice_u8_t sd_buf = { g_delta_buf, (uint64_t)sizeof(g_delta_buf) };
        uint64_t enc_n = seed_fn_sdag_delta_encode_u32(sv_in, sd_buf);
        if (enc_n == UINT64_C(0xFFFFFFFFFFFFFFFF)) {
            fprintf(stderr, "PARITY_FAIL delta_enc %s\n", path);
            return 1;
        }
        seed_slice_u8_t sd_src = { g_delta_buf, enc_n };
        uint64_t dec_n = seed_fn_sdag_delta_decode_u32(sd_src, (uint64_t)sc, sv_out);
        if (dec_n != enc_n) {
            fprintf(stderr, "PARITY_FAIL delta_dec len %s enc=%llu dec=%llu\n",
                    path, (unsigned long long)enc_n, (unsigned long long)dec_n);
            return 1;
        }
        for (uint32_t i = 0U; i < sc; ++i) {
            if (g_vals_out[i] != g_vals_in[i]) {
                fprintf(stderr, "PARITY_FAIL delta_dec val %u %s\n", i, path);
                return 1;
            }
        }
        checks += UINT64_C(1);
    }

    printf("SDAG_PARITY_PASS files=%u checks=%llu\n", nfiles, (unsigned long long)checks);
    return 0;
}
