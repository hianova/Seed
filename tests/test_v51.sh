#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Seed v5.1.0 Verification Suite:
#   Landauer Erasure Accounting (Erase(k) + uncompute) & Holographic Scale(L)
set -euo pipefail

SEED="${SEED_BIN:-./build/seed}"
mkdir -p build

echo "=== [1/7] Adversarial Gates (E0415, E0416, E0604, E0605, E0606) ==="
check_adv() {
  local f="$1"
  local code="$2"
  set +e
  local out
  out="$("$SEED" check --agent "$f" 2>&1)"
  local rc=$?
  set -e
  echo "$out"
  test "$rc" -ne 0
  echo "$out" | grep -q "$code"
}
check_adv tests/adversarial/30_erase_budget_exceeded.seed E0415
check_adv tests/adversarial/31_dirty_ancilla_uncompute.seed E0416
check_adv tests/adversarial/32_scale_missing_base_case.seed E0604
check_adv tests/adversarial/33_scale_non_decreasing.seed E0605
check_adv tests/adversarial/34_scale_bekenstein_overflow.seed E0606

echo "=== [2/7] Landauer Thermo Ledger & Z3 QF_BV Uncompute Proof ==="
"$SEED" check --agent tests/valid/v51_landauer_bennett.seed
TH_BEN="$("$SEED" thermo tests/valid/v51_landauer_bennett.seed --prove --strict)"
echo "$TH_BEN"
echo "$TH_BEN" | grep -q "THERMO_OK"
echo "$TH_BEN" | grep -q "UNCOMPUTE_PROVED fn=bennett_square_xor"
echo "$TH_BEN" | grep -q "UNCOMPUTE_PROVED fn=bennett_add_mix"
echo "$TH_BEN" | grep -q "failed=0"

TH_HOLO="$("$SEED" thermo tests/valid/v51_holo_scale.seed --strict)"
echo "$TH_HOLO"
echo "$TH_HOLO" | grep -q "fn=holo_ame3_fold erase_bits=0 cap=0"
echo "$TH_HOLO" | grep -q "THERMO_OK"

# Explicit Arena<16> (8 * 16 = 128 bits) Landauer drop accounting check
TMP_ARENA="$(mktemp -d)"
trap 'rm -rf "$TMP_ARENA"' EXIT
cat > "$TMP_ARENA/arena_fail.seed" <<'EOF'
namespace arena_fail
pub fn dirty_arena(v: u64) needs [Erase(64)] -> u64 {
    let mut buf: Arena<16>
    let _w: u64 = slice_store_u32_le(buf, 0, v)
    v
}
EOF
check_adv "$TMP_ARENA/arena_fail.seed" E0415

cat > "$TMP_ARENA/arena_ok.seed" <<'EOF'
namespace arena_ok
pub fn bounded_arena(v: u64) needs [Erase(128)] -> u64 {
    let mut buf: Arena<16>
    slice_store_u32_le(buf, 0, v)
    v
}
EOF
TH_ARENA="$("$SEED" thermo "$TMP_ARENA/arena_ok.seed" --strict)"
echo "$TH_ARENA"
echo "$TH_ARENA" | grep -q "fn=bounded_arena erase_bits=128 cap=128 dirty=1"
echo "$TH_ARENA" | grep -q "THERMO_OK"

echo "=== [3/7] Holographic Scale Geometry & Page-Wootters Stratification ==="
"$SEED" check --agent tests/valid/v51_holo_scale.seed
HO_OUT="$("$SEED" holo tests/valid/v51_holo_scale.seed --strict --stratify-out build/v51_holo_strat.seed)"
echo "$HO_OUT"
echo "$HO_OUT" | grep -q "fn=holo_ame3_fold depth=4 branch=3 leaves=27 internal=13 horizon=8"
echo "$HO_OUT" | grep -q "HOLO_STRATIFIED"
"$SEED" check --agent build/v51_holo_strat.seed

echo "=== [4/7] Cross-Backend Parity (Interp / ARM64 / TV / Prove / WASM / WGSL / Lean 4) ==="
for f in tests/valid/v51_landauer_bennett.seed tests/valid/v51_holo_scale.seed; do
  bn="$(basename "$f" .seed)"
  echo "--- $bn ---"
  "$SEED" test "$f"
  "$SEED" test --arm64 "$f"
  "$SEED" emit-arm64 "$f" -o "build/${bn}.o"
  "$SEED" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --strict "build/${bn}.o"
  "$SEED" verify-tv "$f" --arm64 --strict
  "$SEED" prove "$f" --strict
  "$SEED" emit-wasm "$f" -o "build/${bn}.wasm"
  "$SEED" audit-bin --wasm --ring0 --no-path-leaks --strict "build/${bn}.wasm"
  "$SEED" emit-wgsl "$f" -o "build/${bn}.wgsl"
  "$SEED" audit-bin --gpu --strict "build/${bn}.wgsl"
  "$SEED" emit-lean "$f" -o "build/${bn}.lean"
  lean -DwarningAsError=true "build/${bn}.lean"
  "$SEED" audit-lean "build/${bn}.lean" --strict
done

echo "=== [5/7] Standalone Pure-Init Lean 4 Theory (spec/SeedThermoHolo.lean) ==="
lean -DwarningAsError=true spec/SeedThermoHolo.lean
test ! -e spec/SeedThermoHolo.olean
"$SEED" audit-lean spec/SeedThermoHolo.lean --strict

echo "=== [6/7] Bidirectional Lens & Formatter Roundtrip ==="
for f in tests/valid/v51_landauer_bennett.seed tests/valid/v51_holo_scale.seed; do
  bn="$(basename "$f" .seed)"
  "$SEED" fmt "$f" -o "build/${bn}_fmt.seed"
  "$SEED" fmt "build/${bn}_fmt.seed" --check
  "$SEED" lens to-sdag "$f" -o "build/${bn}.sdgc" --col --with-decls
  "$SEED" lens to-seed "build/${bn}.sdgc" -o "build/${bn}_rt.seed"
  "$SEED" check --agent "build/${bn}_rt.seed"
done

echo "=== [7/7] Zero Compiler alpha-MDL Clones & MCP (17 Tools) ==="
"$SEED" mdl --scan compiler --strict
bash tests/test_pkg_mcp.sh

echo "TEST_V51_PASS"
