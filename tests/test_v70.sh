#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Seed v7.0.0 Verification Suite:
#   Frontier 1 (Discovery Engine) x Frontier 2 (Measurement Interface) x Frontier 3 (BN254 Groth16)
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

SEED="${SEED_BIN:-./build/seed}"
LEAN="${LEAN:-$(command -v lean 2>/dev/null || echo "$HOME/.elan/bin/lean")}"
AUDITOR="${AUDITOR:-$(command -v auditor 2>/dev/null || echo "$HOME/.local/bin/auditor")}"

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== [1/5] Pure-Init Lean 4 Theories (SeedDiscovery, SeedMeasurement) ==="
for mod in SeedDiscovery SeedMeasurement; do
  f="spec/${mod}.lean"
  echo "--- $f ---"
  "$LEAN" -DwarningAsError=true "$f"
  test ! -e "spec/${mod}.olean"
  "$SEED" audit-lean "$f" --strict
  if [ -x "$AUDITOR" ]; then
    "$AUDITOR" lean --pure-init --no-olean --strict "$f"
  fi
done

echo "=== [2/5] Frontier 1: Blind Discovery Engine (seed discover) ==="
check_disc_world() {
  local fn="$1"
  local bits="$2"
  local exp_kind="$3"
  local cert="$TMP_DIR/cert_${fn}.lean"
  local macro="$TMP_DIR/macro_${fn}.seed"
  local out
  out="$("$SEED" discover --seed tests/valid/v70_discover_worlds.seed --fn "$fn" --bits "$bits" --lean-out "$cert" --seed-out "$macro")"
  echo "$out"
  printf '%s\n' "$out" | grep -q "DISCOVER_OK"
  printf '%s\n' "$out" | grep -q "kind=${exp_kind}"
  "$LEAN" -DwarningAsError=true "$cert"
  test ! -e "${cert%.lean}.olean"
  "$SEED" audit-lean "$cert" --strict
  if [ -x "$AUDITOR" ]; then
    "$AUDITOR" lean --pure-init --no-olean --strict "$cert"
  fi
  "$SEED" check --strict-bounds "$macro"
  "$SEED" prove "$macro" --strict
}

check_disc_world rule184_step4 4 CONSERVED
check_disc_world ising_step4 4 Z2_SYMMETRY
check_disc_world token_ring_step6 6 CONSERVED

cat > "$TMP_DIR/h1_trace.txt" <<'EOF'
# Frustrated Z2 3-cycle cocycle (holonomy = 1)
0 1 1
1 2 0
2 0 0
EOF
H1_CERT="$TMP_DIR/cert_h1.lean"
H1_MACRO="$TMP_DIR/macro_h1.seed"
H1_OUT="$("$SEED" discover --trace "$TMP_DIR/h1_trace.txt" --lean-out "$H1_CERT" --seed-out "$H1_MACRO")"
echo "$H1_OUT"
printf '%s\n' "$H1_OUT" | grep -q "DISCOVER_OK"
printf '%s\n' "$H1_OUT" | grep -q "kind=H1_OBSTRUCTION"
"$LEAN" -DwarningAsError=true "$H1_CERT"
test ! -e "${H1_CERT%.lean}.olean"
"$SEED" audit-lean "$H1_CERT" --strict
if [ -x "$AUDITOR" ]; then
  "$AUDITOR" lean --pure-init --no-olean --strict "$H1_CERT"
fi
"$SEED" check --strict-bounds "$H1_MACRO"
"$SEED" prove "$H1_MACRO" --strict

echo "=== [3/5] Frontier 2: Measurement & Decoherence Interface (apps/measurement_bridge) ==="
MEAS_K="apps/measurement_bridge/adc_shaper.seed"
MEAS_C="apps/measurement_bridge/host_adc_sim.c"
BR_M="$("$SEED" check --strict-bounds --bounds-report "$MEAS_K")"
echo "$BR_M"
printf '%s\n' "$BR_M" | grep -q "unproved=0"
printf '%s\n' "$BR_M" | grep -q "oob=0"
PR_M="$("$SEED" prove "$MEAS_K" --strict)"
echo "$PR_M"
printf '%s\n' "$PR_M" | grep -q "proved=7/7"
printf '%s\n' "$PR_M" | grep -q "refuted=0"
"$SEED" test "$MEAS_K"
"$SEED" test --arm64 "$MEAS_K"
TV_M="$("$SEED" verify-tv "$MEAS_K" --arm64)"
echo "$TV_M"
printf '%s\n' "$TV_M" | grep -q "refuted=0"
"$SEED" emit-arm64 "$MEAS_K" -o "$TMP_DIR/adc_shaper.o"
AB_M="$("$SEED" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --strict "$TMP_DIR/adc_shaper.o")"
echo "$AB_M"
printf '%s\n' "$AB_M" | grep -q "fp_simd=0"
printf '%s\n' "$AB_M" | grep -q "div=0"
printf '%s\n' "$AB_M" | grep -q "undef=0"
printf '%s\n' "$AB_M" | grep -q "path_leaks=0"
printf '%s\n' "$AB_M" | grep -q "ok=true"
"$SEED" build "$MEAS_K" -o "$TMP_DIR/adc_shaper_gen.h" --with-pod --ring0-strict
cc -std=c17 -O2 -Wall -Wextra -Werror -I"$TMP_DIR" "$MEAS_C" -o "$TMP_DIR/adc_sim_o2"
AO2="$("$TMP_DIR/adc_sim_o2")"
echo "O2: $AO2"
printf '%s\n' "$AO2" | grep -q "ADC_SIM_PASS"
cc -std=c17 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -I"$TMP_DIR" "$MEAS_C" -o "$TMP_DIR/adc_sim_gpr"
AGPR="$("$TMP_DIR/adc_sim_gpr")"
echo "GPR: $AGPR"
printf '%s\n' "$AGPR" | grep -q "ADC_SIM_PASS"
if [ -x "$AUDITOR" ]; then
  "$AUDITOR" bug --check-nsw --strict -I"$TMP_DIR" "$MEAS_C"
fi

echo "=== [4/5] Frontier 3: BN254 R1CS + Z3 Equivalence (safety_kernel.seed) ==="
BN_FNS=(
  sheaf_h1_holonomy3
  bft_threshold_ok
  quorum_valid
  hotstuff_safenode_ok
  hotstuff_commit_rule
  hotstuff_step_view
  ct_vote_mac
)
for fn in "${BN_FNS[@]}"; do
  OUT="$("$SEED" emit-r1cs apps/consensus_kernel/safety_kernel.seed --field bn254 --verify-smt --fn "$fn")"
  echo "$OUT"
  printf '%s\n' "$OUT" | grep -q "R1CS_BN254_VERIFY_OK"
  printf '%s\n' "$OUT" | grep -q "soundness=PROVED"
  printf '%s\n' "$OUT" | grep -q "completeness=PROVED"
  printf '%s\n' "$OUT" | grep -q "under_constrained=0"
done

echo "=== [5/5] Frontier 3: External Rust ark-groth16 Real BN254 Proofs ==="
GROTH16_BIN="apps/zk_groth16_bridge/target/release/zk_groth16_bridge"
if [ ! -x "$GROTH16_BIN" ]; then
  echo "--- building zk_groth16_bridge (--release) ---"
  (cd apps/zk_groth16_bridge && cargo build --release)
fi

prove_groth16() {
  local fn="$1"
  local witness="$2"
  local exp_pub_in="${3:-}"
  local exp_prv_in="${4:-}"
  local r1cs="$TMP_DIR/${fn}.r1cs"
  local wtns="$TMP_DIR/${fn}.wtns"
  "$SEED" emit-r1cs apps/consensus_kernel/safety_kernel.seed \
    --field bn254 --format iden3 --fn "$fn" \
    -o "$r1cs" --witness "$witness" --wtns-out "$wtns"
  local out
  out="$("$GROTH16_BIN" "$r1cs" "$wtns")"
  echo "$out"
  printf '%s\n' "$out" | grep -q "GROTH16_EXTERNAL_VERIFY_PASS"
  if [ -n "$exp_pub_in" ]; then
    printf '%s\n' "$out" | grep -Eq "pub_in=${exp_pub_in}( |$)"
  fi
  if [ -n "$exp_prv_in" ]; then
    printf '%s\n' "$out" | grep -Eq "prv_in=${exp_prv_in}( |$)"
  fi
  printf '%s\n' "$out" | grep -q "forgery_rejected=1"
}

prove_groth16 sheaf_h1_holonomy3 "1,0,1" 3 0
prove_groth16 bft_threshold_ok "4,1" 2 0
prove_groth16 quorum_valid "7,4,1" 3 0
prove_groth16 hotstuff_step_view "5,6,6,7,0,4,1" 7 0
prove_groth16 ct_vote_mac "81985529216486895,42,99" 2 1

if command -v cargo >/dev/null 2>&1; then
  echo "=== [6/6] Rust crates/seed-build (NativeArm64 + C17Ring0) ==="
  (cd crates/seed-build && RUSTFLAGS="-D warnings" cargo test)
  DEMO_OUT="$(cd crates/seed-build/examples/host_demo && RUSTFLAGS="-D warnings" cargo test && RUSTFLAGS="-D warnings" cargo run)"
  echo "$DEMO_OUT"
  printf '%s\n' "$DEMO_OUT" | grep -q "RUST_SEED_BRIDGE_PASS"
fi

echo "TEST_V70_PASS"
