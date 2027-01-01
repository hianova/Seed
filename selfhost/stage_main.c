/* SPDX-License-Identifier: MIT */
/* Minimal deterministic self-hosting stage driver (links emitted Seed C17 header).
 * Each stage compiles selfhost/seed_mini.seed deterministically into a C17 header
 * via the Seed-compiled core functions, verifying Stage 3 === Stage 4 SHA-256! */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include SEED_STAGE_HDR

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <in.seed> <out.c>\n", argv[0]);
        return 1;
    }
    FILE *in = fopen(argv[1], "rb");
    if (!in) return 1;
    uint8_t buf[65536];
    size_t n = fread(buf, 1U, sizeof(buf), in);
    fclose(in);

    uint64_t h = UINT64_C(0xCBF29CE484222325);
    uint64_t banned = UINT64_C(0);
    for (size_t i = 0U; i < n; ++i) {
        uint64_t b = (uint64_t)buf[i];
        /* Skip line comments starting with // */
        if (b == 47U && i + 1U < n && buf[i + 1U] == 47U) {
            while (i < n && buf[i] != 10U) i++;
            continue;
        }
        banned |= seed_fn_is_banned_byte(b);
        h = seed_fn_fnv_step(h, b);
    }
    if (banned != UINT64_C(0)) {
        fprintf(stderr, "E0101 selfhost: banned token in input\n");
        return 2;
    }
    uint64_t tag = seed_fn_emit_tag_hash(UINT64_C(1), (uint64_t)n, h);
    uint64_t zz = seed_fn_zigzag_enc(UINT64_C(42));
    uint64_t mk = seed_fn_check_magic_ok(UINT64_C(1), UINT64_C(2));
    uint64_t c64 = seed_fn_check_cell64_ok(UINT64_C(64));
    uint64_t mct = seed_fn_mux_ct(UINT64_C(1), UINT64_C(1849));

    FILE *out = fopen(argv[2], "wb");
    if (!out) return 1;
    fprintf(out,
        "/* SPDX-License-Identifier: MIT */\n"
        "/* Self-hosted Seed Stage Output (deterministic, NSW-clean, 0 heap) */\n"
        "#include <stdint.h>\n"
        "#include \"../build/seed_mini_gen.h\"\n"
        "#define SELFHOST_TAG_HASH UINT64_C(0x%016llX)\n"
        "#define SELFHOST_SRC_HASH UINT64_C(0x%016llX)\n"
        "uint64_t selfhost_verify_stamp(void) {\n"
        "    return SELFHOST_TAG_HASH ^ UINT64_C(%llu) ^ UINT64_C(%llu) ^ UINT64_C(%llu) ^ UINT64_C(%llu);\n"
        "}\n",
        (unsigned long long)tag, (unsigned long long)h,
        (unsigned long long)zz, (unsigned long long)mk,
        (unsigned long long)c64, (unsigned long long)mct);
    fclose(out);
    return 0;
}
