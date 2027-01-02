#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Seed v5.2.0 Acceptance Suite: Self-Hosting Prerequisites + Zero-C Fixed Point
set -euo pipefail

SEED_BIN="${SEED_BIN:-./build/seed}"
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== [Gate 1/6] v5.2.0 Phase 1 prerequisites across all backends ==="
"$SEED_BIN" check tests/valid/v52_selfhost_prereqs.seed
"$SEED_BIN" test tests/valid/v52_selfhost_prereqs.seed
"$SEED_BIN" test --arm64 tests/valid/v52_selfhost_prereqs.seed
"$SEED_BIN" verify-tv tests/valid/v52_selfhost_prereqs.seed --arm64
"$SEED_BIN" prove tests/valid/v52_selfhost_prereqs.seed --strict
"$SEED_BIN" emit-wasm tests/valid/v52_selfhost_prereqs.seed -o "$TMP_DIR/p.wasm"
"$SEED_BIN" audit-bin --wasm --ring0 --no-path-leaks --strict "$TMP_DIR/p.wasm"
"$SEED_BIN" emit-wgsl tests/valid/v52_selfhost_prereqs.seed -o "$TMP_DIR/p.wgsl"
"$SEED_BIN" audit-bin --gpu --strict "$TMP_DIR/p.wgsl"
"$SEED_BIN" emit-lean tests/valid/v52_selfhost_prereqs.seed -o "$TMP_DIR/p.lean"
test -s "$TMP_DIR/p.lean"

echo "=== [Gate 2/6] Stage 0 -> Stage 1 (build/seed -> seedc_stage1) ==="
"$SEED_BIN" check selfhost/seedc.seed
"$SEED_BIN" emit-arm64 selfhost/seedc.seed --exec --fn main -o build/seedc_stage1
codesign --verify --verbose build/seedc_stage1

echo "=== [Gate 3/6] Zero-C Fixed Point (Stage 1 -> Stage 2 -> Stage 3) ==="
./build/seedc_stage1 < selfhost/seedc.seed > build/seedc_stage2
chmod +x build/seedc_stage2
codesign --verify --verbose build/seedc_stage2

./build/seedc_stage2 < selfhost/seedc.seed > build/seedc_stage3
chmod +x build/seedc_stage3
codesign --verify --verbose build/seedc_stage3

H2="$(shasum -a 256 build/seedc_stage2 | awk '{print $1}')"
H3="$(shasum -a 256 build/seedc_stage3 | awk '{print $1}')"
echo "STAGE2_SHA256=$H2"
echo "STAGE3_SHA256=$H3"
if [ "$H2" != "$H3" ]; then
    echo "FAIL: Stage 2 != Stage 3"
    exit 1
fi
echo "ZERO_C_FIXED_POINT_OK=$H3"

echo "=== [Gate 4/6] Native audit-bin --strict on Stage 3 ==="
"$SEED_BIN" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --strict build/seedc_stage3

echo "=== [Gate 5/6] Stage 3 compiles 3 independent non-quine programs ==="
for prog in arith upper fnv; do
    src="tests/valid/v52_selfhost_${prog}.seed"
    out="$TMP_DIR/${prog}_bin"
    ./build/seedc_stage3 < "$src" > "$out"
    chmod +x "$out"
    codesign --verify --verbose "$out"
    "$SEED_BIN" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --strict "$out"
done

# Parity check 1: arith
ARITH_GOT="$("$TMP_DIR/arith_bin")"
ARITH_WANT="$(python3 - << 'PY'
M = (1 << 64) - 1
def rotl(x, k): return ((x << (k & 63)) | (x >> ((64 - k) & 63))) & M
def rotr(x, k): return ((x >> (k & 63)) | (x << ((64 - k) & 63))) & M
acc = 0x123456789ABCDEF0
k = 0x9E3779B97F4A7C15
for i in range(17):
    a = ((acc + ((i * k) & M)) & M) ^ rotl(acc, 13)
    b = rotr((a - ((i << 3) & M)) & M, 7)
    c = (b & 0xAAAAAAAAAAAAAAAA) | (((~b) & M) & 0x5555555555555555)
    acc = (a ^ c) if (i & 1) == 0 else (((b + c) & M) * 3) & M
print(f"{acc:016X}")
PY
)"
echo "ARITH got=$ARITH_GOT want=$ARITH_WANT"
test "$ARITH_GOT" = "$ARITH_WANT"

# Parity check 2: upper
SAMPLE_IN="Hello, Seed v5.2.0 Zero-C Self-Host! 0123 xyz_ABC"
UPPER_GOT="$(printf '%s' "$SAMPLE_IN" | "$TMP_DIR/upper_bin")"
UPPER_WANT="$(printf '%s' "$SAMPLE_IN" | python3 -c 'import sys; sys.stdout.write(sys.stdin.read().upper())')"
echo "UPPER got=[$UPPER_GOT] want=[$UPPER_WANT]"
test "$UPPER_GOT" = "$UPPER_WANT"

# Parity check 3: fnv (FNV-1a-64)
FNV_GOT="$(printf '%s' "$SAMPLE_IN" | "$TMP_DIR/fnv_bin")"
FNV_WANT="$(printf '%s' "$SAMPLE_IN" | python3 -c '
import sys
M = (1 << 64) - 1
h = 0xCBF29CE484222325
for b in sys.stdin.buffer.read():
    h = ((h ^ b) * 0x00000100000001B3) & M
print(f"{h:016X}")
')"
echo "FNV got=$FNV_GOT want=$FNV_WANT"
test "$FNV_GOT" = "$FNV_WANT"

echo "=== [Gate 6/6] MDL zero-clone gate ==="
"$SEED_BIN" mdl --scan compiler --strict

echo "TEST_V52_PASS"
