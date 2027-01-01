#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SEED="$ROOT/build/seed"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

echo "=== v0.5 Test 1: New Adversarial Security Gates (E0203, E0202, E0206) ==="
OUT16=$("$SEED" check --agent "$ROOT/tests/adversarial/16_secret_index.seed" || true)
echo "$OUT16"
echo "$OUT16" | grep -q "E0203"

OUT17=$("$SEED" check --agent "$ROOT/tests/adversarial/17_secret_leak.seed" || true)
echo "$OUT17"
echo "$OUT17" | grep -q "E0203"

OUT18=$("$SEED" check --agent "$ROOT/tests/adversarial/18_gpu_lane_let_barrier.seed" || true)
echo "$OUT18"
echo "$OUT18" | grep -q "E0202"

cat > "$WORK/gpu_secret.seed" <<'EOF'
namespace adv_gpu_sec
pub fn bad_gpu_sec(s: Secret<u64>) needs [Gpu] -> u64 {
    select(s != 0, 1, 0)
}
EOF
OUT_GPU=$("$SEED" check --agent "$WORK/gpu_secret.seed" || true)
echo "$OUT_GPU"
echo "$OUT_GPU" | grep -q "E0206"

echo "=== v0.5 Test 2: seed audit-lean Anti-Proof-Hacking Jail (E0801/E0802/E0803) ==="
cat > "$WORK/bad_meta.lean" <<'EOF'
elab "fake" : command => pure ()
axiom fake_zero_eq_one : 0 = 1
EOF
OUT_E801=$("$SEED" audit-lean "$WORK/bad_meta.lean" --strict || true)
echo "$OUT_E801"
echo "$OUT_E801" | grep -q "E0801"

cat > "$WORK/bad_shadow.lean" <<'EOF'
notation "0" => 1
instance : Add Nat := ⟨fun _ _ => 0⟩
inductive BadTree where
  | mk : List BadTree → BadTree
EOF
OUT_E802=$("$SEED" audit-lean "$WORK/bad_shadow.lean" --strict || true)
echo "$OUT_E802"
echo "$OUT_E802" | grep -q "E0802"

python3 - "$WORK/bad_bloat.lean" <<'PY'
import sys
with open(sys.argv[1], "w") as f:
    f.write("theorem t : True := by trivial\n")
    f.write("def pad : Nat := " + " ".join(["x"] * 30) + "\n")
PY
OUT_E803=$("$SEED" audit-lean "$WORK/bad_bloat.lean" --strict || true)
echo "$OUT_E803"
echo "$OUT_E803" | grep -q "E0803"

echo "=== v0.5 Test 3: 12/12 Bidirectional SDGC <-> .seed Roundtrip ==="
COUNT=0
for f in \
  "$ROOT/tests/valid/core_kernel.seed" \
  "$ROOT/tests/legacy/math_ring0.seed" \
  "$ROOT/tests/legacy/superpos.seed" \
  "$ROOT/tests/legacy/jet2.seed" \
  "$ROOT/tests/legacy/searu.seed" \
  "$ROOT/tests/legacy/lifting_fwht.seed" \
  "$ROOT/tests/legacy/info_unitary.seed" \
  "$ROOT/tests/legacy/sound_epistemic.seed" \
  "$ROOT/tests/legacy/bloom_spatial.seed" \
  "$ROOT/tests/legacy/luna1849_ledger.seed" \
  "$ROOT/examples/riemann/riemann_siegel.seed" \
  "$ROOT/selfhost/seed_mini.seed"
do
  base="$(basename "$f" .seed)"
  "$SEED" lens to-sdag "$f" -o "$WORK/$base.sdgc" --col --with-decls >/dev/null
  "$SEED" lens to-seed "$WORK/$base.sdgc" -o "$WORK/${base}_rt.seed"
  A1=$("$SEED" check --agent "$f" | grep -oE 'abi=0x[0-9A-Fa-f]+')
  A2=$("$SEED" check --agent "$WORK/${base}_rt.seed" | grep -oE 'abi=0x[0-9A-Fa-f]+')
  if [ "$A1" != "$A2" ]; then
    echo "FAIL roundtrip $base: $A1 != $A2" >&2
    exit 1
  fi
  COUNT=$((COUNT + 1))
done
echo "ROUNDTRIP_OK count=$COUNT/12"

echo "=== v0.5 Test 4: seed mdl Single & Pair ==="
"$SEED" mdl "$ROOT/tests/legacy/info_unitary.seed" | grep -q "MDL file="
"$SEED" mdl "$ROOT/tests/legacy/info_unitary.seed" "$ROOT/tests/legacy/lifting_fwht.seed" | grep -q "MDL_PAIR"

echo "V05_ALL_CHECKS_PASS"
