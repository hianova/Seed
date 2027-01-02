#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Seed v5.0.0 Verification Suite
set -euo pipefail

SEED="${SEED_BIN:-./build/seed}"
mkdir -p build

echo "=== [1/7] Zero External Nature Coupling & Consolidation ==="
if grep -rn '\.\./nature' Makefile compiler/ tests/ selfhost/ spec/; then
  echo "FAIL: found lingering external nature references"
  exit 1
fi
test ! -e compiler/seed_project.c
test ! -e compiler/seed_basis.c
echo "DECOUPLED_OK refs=0"

echo "=== [2/7] Native Per-Function alpha-MDL Clone Scanner ==="
"$SEED" mdl --scan compiler --strict
NEG_DIR="$(mktemp -d)"
trap 'rm -rf "$NEG_DIR"' EXIT
cat > "$NEG_DIR/a.c" <<'EOF'
#include <stdint.h>
uint64_t alpha_fn(uint64_t x, uint64_t y, uint64_t z) {
    uint64_t acc = x ^ y;
    acc = (acc + z) ^ (acc >> 3U);
    acc = (acc + 0x9E3779B9U) ^ (acc << 7U);
    acc = (acc + y) ^ (acc >> 5U);
    acc = (acc + x) ^ (acc << 11U);
    acc = (acc + z) ^ (acc >> 13U);
    acc = (acc + 0x85EBCA6BU) ^ (acc << 9U);
    acc = (acc + y) ^ (acc >> 17U);
    acc = (acc + x) ^ (acc << 4U);
    acc = (acc + z) ^ (acc >> 19U);
    acc = (acc + 0xC2B2AE35U) ^ (acc << 15U);
    return acc ^ (acc >> 16U);
}
EOF
cat > "$NEG_DIR/b.c" <<'EOF'
#include <stdint.h>
uint64_t beta_fn(uint64_t p, uint64_t q, uint64_t r) {
    uint64_t tot = p ^ q;
    tot = (tot + r) ^ (tot >> 3U);
    tot = (tot + 0x9E3779B9U) ^ (tot << 7U);
    tot = (tot + q) ^ (tot >> 5U);
    tot = (tot + p) ^ (tot << 11U);
    tot = (tot + r) ^ (tot >> 13U);
    tot = (tot + 0x85EBCA6BU) ^ (tot << 9U);
    tot = (tot + q) ^ (tot >> 17U);
    tot = (tot + p) ^ (tot << 4U);
    tot = (tot + r) ^ (tot >> 19U);
    tot = (tot + 0xC2B2AE35U) ^ (tot << 15U);
    return tot ^ (tot >> 16U);
}
EOF
set +e
NEG_OUT="$("$SEED" mdl --scan "$NEG_DIR" --strict 2>&1)"
NEG_RC=$?
set -e
echo "$NEG_OUT"
test "$NEG_RC" -ne 0
echo "$NEG_OUT" | grep -q "FUNC_CLONE"

echo "=== [3/7] HoTT Fin<K> Exhaustive Fiber Match Gate ==="
"$SEED" check --agent tests/valid/v50_hott_fiber_projection.seed
"$SEED" test --arm64 tests/valid/v50_hott_fiber_projection.seed
"$SEED" prove tests/valid/v50_hott_fiber_projection.seed --strict
"$SEED" verify-tv tests/valid/v50_hott_fiber_projection.seed --arm64 --strict
set +e
ADV28="$("$SEED" check --agent tests/adversarial/28_fin_fiber_non_exhaustive.seed 2>&1)"
ADV28_RC=$?
set -e
echo "$ADV28"
test "$ADV28_RC" -ne 0
echo "$ADV28" | grep -q "E0208"
set +e
ADV29="$("$SEED" check --agent tests/adversarial/29_fin_fiber_invalid_arm.seed 2>&1)"
ADV29_RC=$?
set -e
echo "$ADV29"
test "$ADV29_RC" -ne 0
echo "$ADV29" | grep -q "E0208"

echo "=== [4/7] Zero-Clang ARM64 Mach-O .o + audit-bin + verify-tv + MAP_JIT ==="
"$SEED" test tests/valid/v50_arm64_edge_cases.seed
"$SEED" test --arm64 tests/valid/v50_arm64_edge_cases.seed
"$SEED" emit-arm64 tests/valid/v50_arm64_edge_cases.seed -o build/v50_arm64_edge_cases.o
"$SEED" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --strict build/v50_arm64_edge_cases.o
for f in \
  std/core/math.seed \
  std/core/crypto.seed \
  std/core/logic.seed \
  std/core/transform.seed \
  std/core/spatial.seed \
  std/core/evidence.seed \
  std/core/adelic_crt.seed \
  std/core/galois.seed \
  tests/legacy/luna1849_ledger.seed \
  tests/valid/v21_syntax_and_sat.seed \
  tests/valid/v22_universal_proofs.seed \
  tests/valid/v50_hott_fiber_projection.seed; do
  bn="$(basename "$f" .seed)"
  "$SEED" emit-arm64 "$f" -o "build/v50_${bn}.o"
  "$SEED" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --strict "build/v50_${bn}.o"
  "$SEED" verify-tv "$f" --arm64 --strict
  "$SEED" test --arm64 "$f"
done

for m in logic spatial evidence adelic_crt; do
  "$SEED" audit-bin --arm64 --pure-gpr --branchless --strict "build/v50_${m}.o"
done
for fn in gl_add gl_sub gl_neg gl_reduce128 gl_mul secret_gate ascon_round_x0; do
  "$SEED" audit-bin --arm64 --pure-gpr --branchless --strict --fn "$fn" build/v50_crypto.o
done

echo "=== [5/7] Real Apple ld64 Link Test ==="
cat > build/v50_ld_test.c <<'EOF'
#include <stdint.h>
#include <stdio.h>
extern uint64_t gl_add(uint64_t a, uint64_t b);
extern uint64_t gl_mul(uint64_t a, uint64_t b);
extern uint64_t ascon_p12(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4);
extern uint64_t splitmix64_next(uint64_t s);
extern int64_t clamp_sym(int64_t v, int64_t lim);
extern int64_t add_sat(int64_t a, int64_t b);
int main(void) {
    uint64_t p = UINT64_C(0xFFFFFFFF00000001);
    uint64_t a = gl_add(p - 1U, 2U);
    uint64_t m = gl_mul(p - 1U, p - 1U);
    uint64_t sm = splitmix64_next(0U);
    int64_t cl = clamp_sym(100, 42);
    int64_t sat = add_sat(INT64_MAX, 5);
    uint64_t ap = ascon_p12(0U, 0U, 0U, 0U, 0U);
    printf("LD64_OK gl_add=%llu gl_mul=%llu sm=0x%016llx clamp=%lld sat=%lld ascon=0x%016llx\n",
           (unsigned long long)a, (unsigned long long)m, (unsigned long long)sm,
           (long long)cl, (long long)sat, (unsigned long long)ap);
    if (a != 1U || m != 1U || sm != UINT64_C(0xE220A8397B1DCDAF) || cl != 42 || sat != INT64_MAX) {
        return 1;
    }
    return 0;
}
EOF
cc -std=c17 -O2 build/v50_ld_test.c build/v50_math.o build/v50_crypto.o -o build/v50_ld_test
./build/v50_ld_test

echo "=== [6/7] Signed Standalone macOS ARM64 MH_EXECUTE (--exec) ==="
"$SEED" emit-arm64 tests/valid/v50_standalone_exec.seed --exec -o build/v50_standalone_exec
codesign --verify --verbose build/v50_standalone_exec
set +e
EXEC_OUT="$(printf 'seed_v5_arm64' | ./build/v50_standalone_exec)"
EXEC_RC=$?
set -e
echo "EXEC_OUT=$EXEC_OUT EXEC_RC=$EXEC_RC"
test "$EXEC_OUT" = "SEED_V5_ARM64"
test "$EXEC_RC" -eq 13

echo "=== [7/7] seed build --native-arm64 + audit-bin --wasm/--gpu ==="
"$SEED" build std/core/logic.seed --native-arm64 -o build/v50_native_logic.o
"$SEED" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --branchless --strict build/v50_native_logic.o
"$SEED" emit-wasm std/core/logic.seed -o build/v50_logic.wasm
"$SEED" audit-bin --wasm --ring0 --no-path-leaks --strict build/v50_logic.wasm
"$SEED" emit-wgsl std/core/spatial.seed -o build/v50_spatial.wgsl
"$SEED" audit-bin --gpu --strict build/v50_spatial.wgsl

echo "V50_ALL_CHECKS_PASS"
