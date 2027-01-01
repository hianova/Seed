#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Seed v4.0.0 Five-Pillar Integration Verification
set -euo pipefail

SEED="${SEED_BIN:-./build/seed}"
LEAN="${LEAN:-$(command -v lean 2>/dev/null || echo "$HOME/.elan/bin/lean")}"
AUDITOR="${AUDITOR:-$(command -v auditor 2>/dev/null || echo ../nature/Auditor/build/auditor)}"

mkdir -p build

echo "=== v4.0 Step 0: Pure-Init Lean 4 Specifications (5 pillars) ==="
LEAN_SPECS=(
  spec/SeedEvidence.lean
  spec/SeedCausal.lean
  spec/SeedReversible.lean
  spec/SeedEquivSSOT.lean
  spec/SeedBasisLift.lean
)
printf '%s\n' "${LEAN_SPECS[@]}" | xargs -P 8 -n 1 "$LEAN" -DwarningAsError=true
"$AUDITOR" lean --pure-init --no-olean --strict "${LEAN_SPECS[@]}"
for f in "${LEAN_SPECS[@]}"; do
  "$SEED" audit-lean "$f" --strict
done

echo "=== v4.0 Pillar 1: Constructive Evidence (B4 Bilattice) ==="
"$SEED" check --agent std/core/evidence.seed
"$SEED" test std/core/evidence.seed
"$SEED" prove std/core/evidence.seed --strict
"$SEED" emit-wasm std/core/evidence.seed -o build/v40_evidence.wasm
"$AUDITOR" wasm build/v40_evidence.wasm --ring0 --no-path-leaks --strict

EV_LOGIC="$("$SEED" evidence std/core/logic.seed --strict)"
echo "$EV_LOGIC"
echo "$EV_LOGIC" | grep -q "EVIDENCE_SUMMARY.*F=0.*BOT=0.*TOP=0"

EV_CORE="$("$SEED" evidence std/core/evidence.seed)"
echo "$EV_CORE"
echo "$EV_CORE" | grep -q "EVIDENCE_SUMMARY.*F=0.*TOP=0"

echo "=== v4.0 Pillar 2: Clockless Causal Poset / Wavefront Analysis ==="
"$SEED" check --agent tests/valid/v40_causal_poset.seed
"$SEED" test tests/valid/v40_causal_poset.seed
"$SEED" prove tests/valid/v40_causal_poset.seed --strict
CAUSAL_OUT="$("$SEED" causal tests/valid/v40_causal_poset.seed --dot build/v40_causal.dot --strict)"
echo "$CAUSAL_OUT"
echo "$CAUSAL_OUT" | grep -q "CAUSAL_FN fn=galois_walsh_4lane .*max_width=4"
echo "$CAUSAL_OUT" | grep -q "CAUSAL_FN fn=observe_serialized .*max_width=1 .*barriers=4"
test -s build/v40_causal.dot

echo "=== v4.0 Pillar 3: Bidirectional Reversible Adjoint / Inverse Compiler ==="
"$SEED" check --agent tests/valid/v40_reversible_bijections.seed
"$SEED" test tests/valid/v40_reversible_bijections.seed

REV_ARX="$("$SEED" rev tests/valid/v40_reversible_bijections.seed --fn arx_mix -o build/v40_arx_inv.seed --prove)"
echo "$REV_ARX"
echo "$REV_ARX" | grep -q "proved=1"
"$SEED" test build/v40_arx_inv.seed

REV_FEISTEL="$("$SEED" rev tests/valid/v40_reversible_bijections.seed --fn feistel_round -o build/v40_feistel_inv.seed --prove)"
echo "$REV_FEISTEL"
echo "$REV_FEISTEL" | grep -q "proved=1"
"$SEED" test build/v40_feistel_inv.seed

set +e
REV_LOSSY="$("$SEED" rev tests/valid/v40_reversible_bijections.seed --fn lossy_byte 2>&1)"
REV_LOSSY_RC=$?
set -e
echo "lossy_byte rc=$REV_LOSSY_RC msg=$REV_LOSSY"
if [ "$REV_LOSSY_RC" -ne 2 ]; then
  echo "FAIL: expected lossy_byte exit code 2, got $REV_LOSSY_RC"
  exit 1
fi

echo "=== v4.0 Pillar 4: Equivalence-Class SSOT & Multi-Profile Cost Projection ==="
"$SEED" check --agent tests/valid/v40_equiv_ssot.seed
"$SEED" test tests/valid/v40_equiv_ssot.seed

PROJ_ALL="$("$SEED" project tests/valid/v40_equiv_ssot.seed --profile all --verify-smt)"
echo "$PROJ_ALL"
if echo "$PROJ_ALL" | grep -q "PROJECT_FAIL"; then
  echo "FAIL: project reported SMT failure"
  exit 1
fi
echo "$PROJ_ALL" | grep -q "PROJECT_OK profile=all"
echo "$PROJ_ALL" | grep -q "smt_proved=18"
COST_LINE="$(echo "$PROJ_ALL" | grep "PROJECT_OK profile=all" | head -n 1)"
COSTS="$(echo "$COST_LINE" | sed -n 's/.*cost=\([^ ]*\).*/\1/p')"
C_GPR="$(echo "$COSTS" | cut -d/ -f1)"
C_WASM="$(echo "$COSTS" | cut -d/ -f2)"
C_GPU="$(echo "$COSTS" | cut -d/ -f3)"
if [ -z "$C_GPR" ] || [ -z "$C_WASM" ] || [ -z "$C_GPU" ]; then
  echo "FAIL: could not parse gpr/wasm/gpu costs from: $COST_LINE"
  exit 1
fi
if [ "$C_GPR" = "$C_WASM" ] || [ "$C_WASM" = "$C_GPU" ] || [ "$C_GPR" = "$C_GPU" ]; then
  echo "FAIL: expected distinct costs across profiles, got gpr=$C_GPR wasm=$C_WASM gpu=$C_GPU"
  exit 1
fi

"$SEED" project tests/valid/v40_equiv_ssot.seed --profile gpr -o build/v40_proj_gpr.seed --verify-smt
"$SEED" project tests/valid/v40_equiv_ssot.seed --profile wasm -o build/v40_proj_wasm.seed --verify-smt
if cmp -s build/v40_proj_gpr.seed build/v40_proj_wasm.seed; then
  echo "FAIL: gpr and wasm projections are identical"
  exit 1
fi
"$SEED" check --agent build/v40_proj_gpr.seed
"$SEED" test build/v40_proj_gpr.seed
"$SEED" check --agent build/v40_proj_wasm.seed
"$SEED" test build/v40_proj_wasm.seed

echo "=== v4.0 Pillar 5: Obstruction-Driven Automatic Basis Discovery ==="
check_basis() {
  local in_seed="$1"
  local prop="$2"
  local out_seed="$3"
  local out_lean="$4"
  local out
  out="$("$SEED" basis "$in_seed" --prop "$prop" -o "$out_seed" --lean-cert "$out_lean")"
  echo "$out"
  echo "$out" | grep -q "BASIS_OBSTRUCTION"
  echo "$out" | grep -q "BASIS_LIFT_OK"
  echo "$out" | grep -q "anti_vacuity=SAT"
  set +e
  local prove_out
  prove_out="$("$SEED" prove "$out_seed" --strict 2>&1)"
  set -e
  echo "$prove_out" | grep -q "PROVE_OK prop=$prop .*status=PROVED"
  "$LEAN" -DwarningAsError=true "$out_lean"
  "$AUDITOR" lean --pure-init --no-olean --strict "$out_lean"
  "$SEED" audit-lean "$out_lean" --strict
}

check_basis tests/cegar/v40_basis_obstruction.seed xor_parity_coupled build/v40_basis_parity.seed build/v40_basis_parity.lean
check_basis build/v40_basis_parity.seed diagonal_sum_coupled build/v40_basis_diag.seed build/v40_basis_diag.lean
check_basis build/v40_basis_diag.seed bounded_norm_coupled build/v40_basis_norm.seed build/v40_basis_norm.lean
"$SEED" prove build/v40_basis_norm.seed --strict

echo "V40_ALL_5_PILLARS_PASS"
