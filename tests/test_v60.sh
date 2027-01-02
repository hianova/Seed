#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Seed v6.0.0 Verification Suite:
#   Core Slimdown x Skill+CLI x Bidirectional R1CS x Exact Geom x Reversible CRDT x Policy Sheaf
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

SEED="${SEED_BIN:-./build/seed}"
LEAN="${LEAN:-$(command -v lean 2>/dev/null || echo "$HOME/.elan/bin/lean")}"
AUDITOR="${AUDITOR:-$(command -v auditor 2>/dev/null || echo "$HOME/.local/bin/auditor")}"

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== [1/7] Pure-Init Lean 4 Theories (4 new v6.0 modules) ==="
for mod in SeedArithCircuit SeedExactGeom SeedReversibleCRDT SeedPolicySheaf; do
  f="spec/${mod}.lean"
  echo "--- $f ---"
  "$LEAN" -DwarningAsError=true "$f"
  test ! -e "spec/${mod}.olean"
  "$SEED" audit-lean "$f" --strict
  if [ -x "$AUDITOR" ]; then
    "$AUDITOR" lean --pure-init --no-olean --strict "$f"
  fi
done

echo "=== [2/7] Bidirectional R1CS Circuit Projection (18/18 Z3 QF_BV PROVED) ==="
CONSENSUS_R1CS_FNS=(
  sheaf_h1_holonomy3
  hotstuff_safenode_ok
  bft_threshold_ok
  hotstuff_commit_rule
  valid_validator_mask
  quorum_count
  quorum_valid
  quorum_intersection_count
  sheaf_equivocation_mask
  hotstuff_step_view
  ct_vote_mac
)
for fn in "${CONSENSUS_R1CS_FNS[@]}"; do
  OUT="$("$SEED" emit-r1cs apps/consensus_kernel/safety_kernel.seed --fn "$fn" --verify-smt)"
  echo "$OUT"
  printf '%s\n' "$OUT" | grep -q "R1CS_VERIFY_OK"
  printf '%s\n' "$OUT" | grep -q "soundness=PROVED"
  printf '%s\n' "$OUT" | grep -q "completeness=PROVED"
  printf '%s\n' "$OUT" | grep -q "under_constrained=0"
done

V60_R1CS_FNS=(
  r1cs_add_mul_mix
  r1cs_shift_rotate
  r1cs_select_branch
  r1cs_sheaf_h1_holonomy3
  r1cs_bft_threshold_ok
  r1cs_quorum_valid
  r1cs_safenode_helper
)
for fn in "${V60_R1CS_FNS[@]}"; do
  OUT="$("$SEED" emit-r1cs tests/valid/v60_r1cs_circuit.seed --fn "$fn" --verify-smt)"
  echo "$OUT"
  printf '%s\n' "$OUT" | grep -q "R1CS_VERIFY_OK"
  printf '%s\n' "$OUT" | grep -q "soundness=PROVED"
  printf '%s\n' "$OUT" | grep -q "completeness=PROVED"
  printf '%s\n' "$OUT" | grep -q "under_constrained=0"
done

EMIT_OUT="$("$SEED" emit-r1cs apps/consensus_kernel/safety_kernel.seed --fn sheaf_h1_holonomy3 -o "$TMP_DIR/holonomy3.r1cs")"
echo "$EMIT_OUT"
test -s "$TMP_DIR/holonomy3.r1cs"
head -n 1 "$TMP_DIR/holonomy3.r1cs" | grep -q "^R1CS v1 fn=sheaf_h1_holonomy3 "

"$SEED" check --strict-bounds --bounds-report tests/valid/v60_r1cs_circuit.seed
"$SEED" test tests/valid/v60_r1cs_circuit.seed
"$SEED" test --arm64 tests/valid/v60_r1cs_circuit.seed
"$SEED" prove tests/valid/v60_r1cs_circuit.seed --strict

echo "=== [3/7] Exact Geometry Kernel (apps/exact_geom) ==="
GEOM_K="apps/exact_geom/geom_kernel.seed"
GEOM_C="apps/exact_geom/host_geom_test.c"
BR_G="$("$SEED" check --strict-bounds --bounds-report "$GEOM_K")"
echo "$BR_G"
printf '%s\n' "$BR_G" | grep -q "unproved=0"
printf '%s\n' "$BR_G" | grep -q "oob=0"
"$SEED" test "$GEOM_K"
"$SEED" test --arm64 "$GEOM_K"
PR_G="$("$SEED" prove "$GEOM_K" --strict)"
echo "$PR_G"
printf '%s\n' "$PR_G" | grep -q "refuted=0"
printf '%s\n' "$PR_G" | grep -q "skipped=0"
"$SEED" rev "$GEOM_K" --fn verlet_pos_step --prove
"$SEED" rev "$GEOM_K" --fn verlet_vel_step --prove
"$SEED" thermo "$GEOM_K" --prove --strict
TV_G="$("$SEED" verify-tv "$GEOM_K" --arm64)"
echo "$TV_G"
printf '%s\n' "$TV_G" | grep -q "refuted=0"
"$SEED" emit-arm64 "$GEOM_K" -o "$TMP_DIR/geom_kernel.o"
AB_G="$("$SEED" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --strict "$TMP_DIR/geom_kernel.o")"
echo "$AB_G"
printf '%s\n' "$AB_G" | grep -q "fp_simd=0"
printf '%s\n' "$AB_G" | grep -q "div=0"
printf '%s\n' "$AB_G" | grep -q "undef=0"
printf '%s\n' "$AB_G" | grep -q "ok=true"
"$SEED" build "$GEOM_K" -o "$TMP_DIR/geom_kernel_gen.h" --with-pod --ring0-strict
cc -std=c17 -O2 -Wall -Wextra -Werror -I"$TMP_DIR" "$GEOM_C" -o "$TMP_DIR/geom_o2"
GO2="$("$TMP_DIR/geom_o2")"
echo "O2: $GO2"
printf '%s\n' "$GO2" | grep -q "GEOM_SIM_PASS"
cc -std=c17 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -I"$TMP_DIR" "$GEOM_C" -o "$TMP_DIR/geom_gpr"
GGPR="$("$TMP_DIR/geom_gpr")"
echo "GPR: $GGPR"
printf '%s\n' "$GGPR" | grep -q "GEOM_SIM_PASS"

echo "=== [4/7] Reversible Delta / Zero-Tombstone CRDT (apps/rev_crdt) ==="
CRDT_K="apps/rev_crdt/crdt_kernel.seed"
CRDT_C="apps/rev_crdt/host_crdt_sim.c"
BR_C="$("$SEED" check --strict-bounds --bounds-report "$CRDT_K")"
echo "$BR_C"
printf '%s\n' "$BR_C" | grep -q "unproved=0"
printf '%s\n' "$BR_C" | grep -q "oob=0"
"$SEED" test "$CRDT_K"
"$SEED" test --arm64 "$CRDT_K"
PR_C="$("$SEED" prove "$CRDT_K" --strict)"
echo "$PR_C"
printf '%s\n' "$PR_C" | grep -q "refuted=0"
printf '%s\n' "$PR_C" | grep -q "skipped=0"
TH_C="$("$SEED" thermo "$CRDT_K" --prove --strict)"
echo "$TH_C"
printf '%s\n' "$TH_C" | grep -q "reversible=9"
printf '%s\n' "$TH_C" | grep -q "UNCOMPUTE_PROVED fn=delta_apply_with_check"
"$SEED" rev "$CRDT_K" --fn delta_seal_tag --prove
"$SEED" causal "$CRDT_K"
TV_C="$("$SEED" verify-tv "$CRDT_K" --arm64)"
echo "$TV_C"
printf '%s\n' "$TV_C" | grep -q "refuted=0"
"$SEED" emit-arm64 "$CRDT_K" -o "$TMP_DIR/crdt_kernel.o"
AB_C="$("$SEED" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --strict "$TMP_DIR/crdt_kernel.o")"
echo "$AB_C"
printf '%s\n' "$AB_C" | grep -q "fp_simd=0"
printf '%s\n' "$AB_C" | grep -q "div=0"
printf '%s\n' "$AB_C" | grep -q "undef=0"
printf '%s\n' "$AB_C" | grep -q "ok=true"
"$SEED" build "$CRDT_K" -o "$TMP_DIR/crdt_kernel_gen.h" --with-pod --ring0-strict
cc -std=c17 -O2 -Wall -Wextra -Werror -I"$TMP_DIR" "$CRDT_C" -o "$TMP_DIR/crdt_o2"
CO2="$("$TMP_DIR/crdt_o2")"
echo "O2: $CO2"
printf '%s\n' "$CO2" | grep -q "CRDT_SIM_PASS"
cc -std=c17 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -I"$TMP_DIR" "$CRDT_C" -o "$TMP_DIR/crdt_gpr"
CGPR="$("$TMP_DIR/crdt_gpr")"
echo "GPR: $CGPR"
printf '%s\n' "$CGPR" | grep -q "CRDT_SIM_PASS"

echo "=== [5/7] Policy Sheaf (H^1) x Info-Flow Capability Arbiter (apps/policy_sheaf) ==="
ARB_K="apps/policy_sheaf/arbiter_kernel.seed"
ARB_C="apps/policy_sheaf/host_arbiter_test.c"
BR_A="$("$SEED" check --strict-bounds --bounds-report "$ARB_K")"
echo "$BR_A"
printf '%s\n' "$BR_A" | grep -q "unproved=0"
printf '%s\n' "$BR_A" | grep -q "oob=0"
"$SEED" test "$ARB_K"
"$SEED" test --arm64 "$ARB_K"
PR_A="$("$SEED" prove "$ARB_K" --strict)"
echo "$PR_A"
printf '%s\n' "$PR_A" | grep -q "refuted=0"
printf '%s\n' "$PR_A" | grep -q "skipped=0"
TV_A="$("$SEED" verify-tv "$ARB_K" --arm64)"
echo "$TV_A"
printf '%s\n' "$TV_A" | grep -q "refuted=0"
"$SEED" emit-arm64 "$ARB_K" -o "$TMP_DIR/arbiter_kernel.o"
AB_A="$("$SEED" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --strict "$TMP_DIR/arbiter_kernel.o")"
echo "$AB_A"
printf '%s\n' "$AB_A" | grep -q "fp_simd=0"
printf '%s\n' "$AB_A" | grep -q "div=0"
printf '%s\n' "$AB_A" | grep -q "undef=0"
printf '%s\n' "$AB_A" | grep -q "ok=true"
AB_CT="$("$SEED" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --branchless --fn ct_cap_eval --strict "$TMP_DIR/arbiter_kernel.o")"
echo "$AB_CT"
printf '%s\n' "$AB_CT" | grep -q "cond_br=0"
printf '%s\n' "$AB_CT" | grep -q "ok=true"
"$SEED" build "$ARB_K" -o "$TMP_DIR/arbiter_kernel_gen.h" --with-pod --ring0-strict
grep -q "seed_zeroize_u64(" "$TMP_DIR/arbiter_kernel_gen.h"
cc -std=c17 -O2 -Wall -Wextra -Werror -I"$TMP_DIR" "$ARB_C" -o "$TMP_DIR/arbiter_o2"
AO2="$("$TMP_DIR/arbiter_o2")"
echo "O2: $AO2"
printf '%s\n' "$AO2" | grep -q "ARBITER_SIM_PASS"
cc -std=c17 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -I"$TMP_DIR" "$ARB_C" -o "$TMP_DIR/arbiter_gpr"
AGPR="$("$TMP_DIR/arbiter_gpr")"
echo "GPR: $AGPR"
printf '%s\n' "$AGPR" | grep -q "ARBITER_SIM_PASS"

echo "=== [6/7] Auditor Bug (NSW) & Constant-Time Verification ==="
if [ -x "$AUDITOR" ]; then
  "$AUDITOR" bug --check-nsw --strict -I"$TMP_DIR" "$GEOM_C"
  "$AUDITOR" bug --check-nsw --strict -I"$TMP_DIR" "$CRDT_C"
  "$AUDITOR" bug --check-nsw --strict -I"$TMP_DIR" "$ARB_C"
  printf '#include "arbiter_kernel_gen.h"\nuint64_t exp_ct_cap_eval(uint64_t c, uint64_t r, uint64_t p) { return seed_fn_ct_cap_eval(c, r, p); }\n' > "$TMP_DIR/ct_cap_wrap.c"
  "$AUDITOR" ct --fn exp_ct_cap_eval --o3 --strict "$TMP_DIR/ct_cap_wrap.c"
else
  echo "SKIP: auditor binary not found at $AUDITOR"
fi

echo "=== [7/7] Zero Compiler alpha-MDL Clones & Slimdown Hygiene ==="
"$SEED" mdl --scan compiler --strict
for gone in seed_vcs.c seed_mcp.c seed_pkg.c seed_lsp.c seed_emit_wgsl.c seed_emit_ts.c; do
  test ! -e "compiler/$gone"
done

echo "TEST_V60_PASS"
