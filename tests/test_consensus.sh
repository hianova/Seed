#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Consensus Time Iron Laws x Clockless BFT Safety Kernel Verification Suite
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

SEED="${SEED_BIN:-./build/seed}"
LEAN="${LEAN:-$(command -v lean 2>/dev/null || echo "$HOME/.elan/bin/lean")}"
AUDITOR="${AUDITOR:-$(command -v auditor 2>/dev/null || echo "$HOME/.local/bin/auditor")}"
KERNEL="apps/consensus_kernel/safety_kernel.seed"
SIM_C="apps/consensus_kernel/host_pacemaker_sim.c"

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== [1/7] Pure-Init Lean 4 Theory (spec/SeedConsensusTime.lean) ==="
"$LEAN" -DwarningAsError=true spec/SeedConsensusTime.lean
test ! -e spec/SeedConsensusTime.olean
"$SEED" audit-lean spec/SeedConsensusTime.lean --strict
if [ -x "$AUDITOR" ]; then
  "$AUDITOR" lean --pure-init --no-olean --strict spec/SeedConsensusTime.lean
fi

echo "=== [2/7] Proof-Carrying Static Bounds (--strict-bounds --bounds-report) ==="
BR_OUT="$("$SEED" check --strict-bounds --bounds-report "$KERNEL")"
echo "$BR_OUT"
printf '%s\n' "$BR_OUT" | grep -q "unproved=0"
printf '%s\n' "$BR_OUT" | grep -q "oob=0"

echo "=== [3/7] Interpreter & Zero-Clang ARM64 Unit Tests ==="
"$SEED" test "$KERNEL"
"$SEED" test --arm64 "$KERNEL"

echo "=== [4/7] Universal SMT Proofs & Translation Validation ==="
PR_OUT="$("$SEED" prove "$KERNEL" --strict)"
echo "$PR_OUT"
printf '%s\n' "$PR_OUT" | grep -q "refuted=0"
printf '%s\n' "$PR_OUT" | grep -q "skipped=0"
TV_OUT="$("$SEED" verify-tv "$KERNEL" --arm64)"
echo "$TV_OUT"
printf '%s\n' "$TV_OUT" | grep -q "refuted=0"

echo "=== [5/7] Zero-Clang ARM64 Mach-O Audit & Secret<u64> Branchless Check ==="
"$SEED" emit-arm64 "$KERNEL" -o "$TMP_DIR/consensus_kernel.o"
AB_ALL="$("$SEED" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --strict "$TMP_DIR/consensus_kernel.o")"
echo "$AB_ALL"
printf '%s\n' "$AB_ALL" | grep -q "fp_simd=0"
printf '%s\n' "$AB_ALL" | grep -q "div=0"
printf '%s\n' "$AB_ALL" | grep -q "undef=0"
printf '%s\n' "$AB_ALL" | grep -q "ok=true"

AB_CT="$("$SEED" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --branchless --fn ct_vote_mac --strict "$TMP_DIR/consensus_kernel.o")"
echo "$AB_CT"
printf '%s\n' "$AB_CT" | grep -q "cond_br=0"
printf '%s\n' "$AB_CT" | grep -q "ok=true"

echo "=== [6/7] Ring-0 C17 Header & External Pacemaker Fault-Injection Simulator ==="
"$SEED" build "$KERNEL" -o "$TMP_DIR/consensus_kernel_gen.h" --with-pod --ring0-strict
grep -q "seed_zeroize_u64(" "$TMP_DIR/consensus_kernel_gen.h"

cc -std=c17 -O2 -Wall -Wextra -Werror -I"$TMP_DIR" "$SIM_C" -o "$TMP_DIR/pacemaker_o2"
SIM_O2="$("$TMP_DIR/pacemaker_o2")"
echo "O2: $SIM_O2"
printf '%s\n' "$SIM_O2" | grep -q "CONSENSUS_SIM_PASS"

cc -std=c17 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -I"$TMP_DIR" "$SIM_C" -o "$TMP_DIR/pacemaker_gpr"
SIM_GPR="$("$TMP_DIR/pacemaker_gpr")"
echo "GPR: $SIM_GPR"
printf '%s\n' "$SIM_GPR" | grep -q "CONSENSUS_SIM_PASS"

echo "=== [7/7] Auditor Bug & Constant-Time Verification ==="
if [ -x "$AUDITOR" ]; then
  "$AUDITOR" bug --check-nsw --strict -I"$TMP_DIR" "$SIM_C"
  printf '#include "consensus_kernel_gen.h"\nuint64_t exp_ct_vote_mac(uint64_t k, uint64_t v, uint64_t b) { return seed_fn_ct_vote_mac(k, v, b); }\n' > "$TMP_DIR/ct_wrap.c"
  "$AUDITOR" ct --fn exp_ct_vote_mac --o3 --strict "$TMP_DIR/ct_wrap.c"
else
  echo "SKIP: auditor binary not found at $AUDITOR"
fi

echo "TEST_CONSENSUS_PASS"
