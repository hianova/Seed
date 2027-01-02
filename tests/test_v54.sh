#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Seed v5.4.0 Verification Suite:
#   1. Pure-Init Lean 4 Bounds Proof (spec/SeedBoundsProof.lean, 0 .olean)
#   2. Proof-Carrying Static Bounds (--strict-bounds --bounds-report & E0302)
#   3. Direct-Product Ring R4 (tests/valid/v54_r4_ring.seed: check/test/thermo/ARM64 GPR & --ring-vec/C17)
#   4. R4-Upgraded ChaCha20 & BLAKE3 Kernels (proofs, --ring-vec exec, codesign, audit-bin, exact digests)
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

SEED="${SEED_BIN:-./build/seed}"
LEAN="${LEAN:-$(command -v lean 2>/dev/null || echo "$HOME/.elan/bin/lean")}"
AUDITOR="${AUDITOR:-$(command -v auditor 2>/dev/null || echo "$HOME/.local/bin/auditor")}"
CORPUS_DIR="${SEED_SHOWDOWN_V52_DIR:-$ROOT/../seed_showdown_v52}/corpus"

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== [1/4] Pure-Init Lean 4 Bounds Theory (spec/SeedBoundsProof.lean) ==="
"$LEAN" -DwarningAsError=true spec/SeedBoundsProof.lean
test ! -e spec/SeedBoundsProof.olean
"$SEED" audit-lean spec/SeedBoundsProof.lean --strict
if [ -x "$AUDITOR" ]; then
  "$AUDITOR" lean --pure-init --no-olean --strict spec/SeedBoundsProof.lean
fi

echo "=== [2/4] Proof-Carrying Static Bounds (--strict-bounds --bounds-report & E0302) ==="
BR_OK="$("$SEED" check --strict-bounds --bounds-report tests/valid/v54_bounds_proof.seed)"
echo "$BR_OK"
printf '%s\n' "$BR_OK" | grep -q "unproved=0"
printf '%s\n' "$BR_OK" | grep -q "oob=0"
"$SEED" test tests/valid/v54_bounds_proof.seed
"$SEED" test --arm64 tests/valid/v54_bounds_proof.seed

set +e
BR_BAD="$("$SEED" check --strict-bounds --bounds-report tests/adversarial/35_oob_slice_e0302.seed 2>&1)"
BR_BAD_RC=$?
set -e
echo "$BR_BAD (rc=$BR_BAD_RC)"
test "$BR_BAD_RC" -ne 0
printf '%s\n' "$BR_BAD" | grep -q "E0302"

echo "=== [3/4] Direct-Product Ring R4 (tests/valid/v54_r4_ring.seed) ==="
"$SEED" check --agent tests/valid/v54_r4_ring.seed
"$SEED" test tests/valid/v54_r4_ring.seed
"$SEED" test --arm64 tests/valid/v54_r4_ring.seed
TH_R4="$("$SEED" thermo --strict tests/valid/v54_r4_ring.seed)"
echo "$TH_R4"
printf '%s\n' "$TH_R4" | grep -q "THERMO_OK"

"$SEED" emit-arm64 tests/valid/v54_r4_ring.seed -o "$TMP_DIR/v54_r4_gpr.o"
AB_GPR="$("$SEED" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --strict "$TMP_DIR/v54_r4_gpr.o")"
echo "$AB_GPR"
printf '%s\n' "$AB_GPR" | grep -q "fp_simd=0"
printf '%s\n' "$AB_GPR" | grep -q "ok=true"

"$SEED" emit-arm64 --ring-vec tests/valid/v54_r4_ring.seed -o "$TMP_DIR/v54_r4_vec.o"
AB_VEC="$("$SEED" audit-bin --arm64 --ring-vec --zero-undef --no-path-leaks --strict "$TMP_DIR/v54_r4_vec.o")"
echo "$AB_VEC"
printf '%s\n' "$AB_VEC" | grep -q "fp_ops=0"
printf '%s\n' "$AB_VEC" | grep -q "ok=true"
R4_IV="$(printf '%s\n' "$AB_VEC" | sed -n 's/.*int_vec=\([0-9][0-9]*\).*/\1/p')"
test -n "$R4_IV" && test "$R4_IV" -gt 0

"$SEED" build tests/valid/v54_r4_ring.seed -o "$TMP_DIR/v54_r4_gen.h" --with-pod
printf '#include <stdio.h>\n#include "v54_r4_gen.h"\nint main(void) { uint64_t r = seed_fn_r4_self_test(); if (r != 0) { printf("FAIL rc=%%llu\\n", (unsigned long long)r); return 1; } return 0; }\n' > "$TMP_DIR/v54_r4_c17.c"
cc -std=c17 -O2 -Wall -Wextra -Werror -I"$TMP_DIR" "$TMP_DIR/v54_r4_c17.c" -o "$TMP_DIR/v54_r4_c17_o2"
"$TMP_DIR/v54_r4_c17_o2"
cc -std=c17 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -I"$TMP_DIR" "$TMP_DIR/v54_r4_c17.c" -o "$TMP_DIR/v54_r4_c17_gpr"
"$TMP_DIR/v54_r4_c17_gpr"

echo "=== [4/4] R4 ChaCha20 & BLAKE3 Kernels (Proofs + --ring-vec Exec + Parity) ==="
"$SEED" check --agent bench/showdown_v52/chacha20_seed.seed
"$SEED" test bench/showdown_v52/chacha20_seed.seed
"$SEED" test --arm64 bench/showdown_v52/chacha20_seed.seed
"$SEED" thermo --prove --strict bench/showdown_v52/chacha20_seed.seed
"$SEED" rev bench/showdown_v52/chacha20_seed.seed --fn chacha_arx_bij --prove
"$SEED" verify-tv bench/showdown_v52/chacha20_seed.seed --arm64

"$SEED" emit-arm64 bench/showdown_v52/chacha20_seed.seed --exec --ring-vec --fn main -o "$TMP_DIR/chacha20_vec_exec"
codesign --verify --verbose "$TMP_DIR/chacha20_vec_exec"
AB_CH="$("$SEED" audit-bin --arm64 --ring-vec --zero-undef --no-path-leaks --strict "$TMP_DIR/chacha20_vec_exec")"
echo "$AB_CH"
printf '%s\n' "$AB_CH" | grep -q "fp_ops=0"
printf '%s\n' "$AB_CH" | grep -q "ok=true"
CH_IV="$(printf '%s\n' "$AB_CH" | sed -n 's/.*int_vec=\([0-9][0-9]*\).*/\1/p')"
test -n "$CH_IV" && test "$CH_IV" -gt 0

"$SEED" check --agent bench/showdown_v52/blake3_holo_seed.seed
"$SEED" test bench/showdown_v52/blake3_holo_seed.seed
"$SEED" test --arm64 bench/showdown_v52/blake3_holo_seed.seed
HL_B3="$("$SEED" holo --strict bench/showdown_v52/blake3_holo_seed.seed)"
echo "$HL_B3"
printf '%s\n' "$HL_B3" | grep -q "HOLO_OK"

"$SEED" emit-arm64 bench/showdown_v52/blake3_holo_seed.seed --exec --ring-vec --fn main -o "$TMP_DIR/blake3_vec_exec"
codesign --verify --verbose "$TMP_DIR/blake3_vec_exec"
AB_B3="$("$SEED" audit-bin --arm64 --ring-vec --zero-undef --no-path-leaks --strict "$TMP_DIR/blake3_vec_exec")"
echo "$AB_B3"
printf '%s\n' "$AB_B3" | grep -q "fp_ops=0"
printf '%s\n' "$AB_B3" | grep -q "ok=true"
B3_IV="$(printf '%s\n' "$AB_B3" | sed -n 's/.*int_vec=\([0-9][0-9]*\).*/\1/p')"
test -n "$B3_IV" && test "$B3_IV" -gt 0

if [ -f "$CORPUS_DIR/blake3_65536.bin" ] && [ -f "$CORPUS_DIR/chacha_64k.bin" ]; then
  GOT_B0="$("$TMP_DIR/blake3_vec_exec" < "$CORPUS_DIR/blake3_0.bin")"
  GOT_B1="$("$TMP_DIR/blake3_vec_exec" < "$CORPUS_DIR/blake3_1.bin")"
  GOT_B1024="$("$TMP_DIR/blake3_vec_exec" < "$CORPUS_DIR/blake3_1024.bin")"
  GOT_B1025="$("$TMP_DIR/blake3_vec_exec" < "$CORPUS_DIR/blake3_1025.bin")"
  GOT_B65536="$("$TMP_DIR/blake3_vec_exec" < "$CORPUS_DIR/blake3_65536.bin")"
  echo "B3_0=$GOT_B0"
  echo "B3_1=$GOT_B1"
  echo "B3_1024=$GOT_B1024"
  echo "B3_1025=$GOT_B1025"
  echo "B3_65536=$GOT_B65536"
  test "$GOT_B0" = "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
  test "$GOT_B1" = "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213"
  test "$GOT_B1024" = "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7"
  test "$GOT_B1025" = "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"
  test "$GOT_B65536" = "68d647e619a930e7b1082f74f334b0c65a315725569bdc123f0ee11881717bfe"

  "$TMP_DIR/chacha20_vec_exec" < "$CORPUS_DIR/chacha_64k.bin" > "$TMP_DIR/chacha_out.bin"
  CH_FNV="$(python3 -c '
import sys
d = open(sys.argv[1], "rb").read()
h = 0xCBF29CE484222325
for b in d:
    h = ((h ^ b) * 0x00000100000001B3) & 0xFFFFFFFFFFFFFFFF
print(f"0x{h:016X}")
' "$TMP_DIR/chacha_out.bin")"
  echo "CHACHA_64K_VEC_FNV=$CH_FNV"
  test "$CH_FNV" = "0x90CC2616323A0088"
else
  GOT_B0="$(printf '' | "$TMP_DIR/blake3_vec_exec")"
  echo "B3_0_INLINE=$GOT_B0"
  test "$GOT_B0" = "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
fi

echo "TEST_V54_PASS"
