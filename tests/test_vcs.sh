#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SEED="${SEED_BIN:-$ROOT/build/seed}"
AUD="$(command -v auditor 2>/dev/null || true)"
if [ -z "$AUD" ] && [ -x "$ROOT/../nature/Auditor/build/auditor" ]; then
  AUD="$ROOT/../nature/Auditor/build/auditor"
fi
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
REPO="$WORK/.seed"

echo "=== VCS TEST: Init ==="
"$SEED" vcs init --repo "$REPO"

# Base file
cat > "$WORK/base.seed" <<'EOF'
namespace demo_vcs

pub cell64 Ledger64 {
    player: i64
    corp: i64
    epoch: u64
    flags: u64
    pad: Vector<u8, 32>
}

pub fn f0(x: i64) -> i64 {
    x wrap+ 1
}

pub fn helper(x: Scaled<i64, -24>) -> Scaled<i64, -24> {
    x wrap+ 1
}
EOF

"$SEED" vcs snap "$WORK/base.seed" --repo "$REPO" --agent base --change base

# --- Scenario 1: Disjoint concurrent edits in same namespace ---
echo "=== Scenario 1: Disjoint concurrent edits ==="
cat > "$WORK/s1_a.seed" <<'EOF'
namespace demo_vcs
pub cell64 Ledger64 {
    player: i64
    corp: i64
    epoch: u64
    flags: u64
    pad: Vector<u8, 32>
}
pub fn f0(x: i64) -> i64 { x wrap+ 1 }
pub fn helper(x: Scaled<i64, -24>) -> Scaled<i64, -24> { x wrap+ 1 }
pub fn f_alpha(x: i64) -> i64 { x wrap* 2 }
EOF

cat > "$WORK/s1_b.seed" <<'EOF'
namespace demo_vcs
pub cell64 Ledger64 {
    player: i64
    corp: i64
    epoch: u64
    flags: u64
    pad: Vector<u8, 32>
}
pub fn f0(x: i64) -> i64 { x wrap+ 1 }
pub fn helper(x: Scaled<i64, -24>) -> Scaled<i64, -24> { x wrap+ 1 }
pub fn f_beta(x: i64) -> i64 { x wrap+ 42 }
EOF

"$SEED" vcs snap "$WORK/s1_a.seed" --repo "$REPO" --agent agentA --change s1_a --base base --no-head
"$SEED" vcs snap "$WORK/s1_b.seed" --repo "$REPO" --agent agentB --change s1_b --base base --no-head
OUT1=$("$SEED" vcs merge s1_a s1_b --repo "$REPO" --strict)
echo "$OUT1"
echo "$OUT1" | grep -q "conflicts=0"

# --- Scenario 2: L0 COSMETIC vs L1 IMPL ---
echo "=== Scenario 2: L0 COSMETIC invariance & merge ==="
cat > "$WORK/s2_cosmetic.seed" <<'EOF'
namespace demo_vcs

// Reformatted, renamed parameter, moved down many lines!













pub cell64 Ledger64 {
    player: i64
    corp: i64
    epoch: u64
    flags: u64
    pad: Vector<u8, 32>
}

pub fn f0(renamed_arg: i64) -> i64 {
    // comment inside body
    renamed_arg wrap+ 1
}

pub fn helper(val_renamed: Scaled<i64, -24>) -> Scaled<i64, -24> {
    val_renamed wrap+ 1
}
EOF

"$SEED" vcs snap "$WORK/s2_cosmetic.seed" --repo "$REPO" --agent fmt --change s2_cos --base base --no-head
DIFF_COS=$("$SEED" vcs diff base s2_cos --repo "$REPO")
echo "$DIFF_COS"
echo "$DIFF_COS" | grep -q "DIFF_CLEAN"

cat > "$WORK/s2_impl.seed" <<'EOF'
namespace demo_vcs
pub cell64 Ledger64 {
    player: i64
    corp: i64
    epoch: u64
    flags: u64
    pad: Vector<u8, 32>
}
pub fn f0(x: i64) -> i64 { x wrap+ 9 }
pub fn helper(x: Scaled<i64, -24>) -> Scaled<i64, -24> { x wrap+ 1 }
EOF

"$SEED" vcs snap "$WORK/s2_impl.seed" --repo "$REPO" --agent opt --change s2_imp --base base --no-head
OUT2=$("$SEED" vcs merge s2_cos s2_imp --repo "$REPO" --strict)
echo "$OUT2"
echo "$OUT2" | grep -q "conflicts=0"

# --- Scenario 3: Silent semantic conflict (E0205 caught at merge gate!) ---
echo "=== Scenario 3: Silent semantic conflict E0205 ==="
cat > "$WORK/s3_a.seed" <<'EOF'
namespace demo_vcs
pub cell64 Ledger64 {
    player: i64
    corp: i64
    epoch: u64
    flags: u64
    pad: Vector<u8, 32>
}
pub fn f0(x: i64) -> i64 { x wrap+ 1 }
pub fn helper(x: Scaled<i64, -24>) -> Scaled<i64, -36> { rescale(x, -36) }
EOF

cat > "$WORK/s3_b.seed" <<'EOF'
namespace demo_vcs
pub cell64 Ledger64 {
    player: i64
    corp: i64
    epoch: u64
    flags: u64
    pad: Vector<u8, 32>
}
pub fn f0(x: i64) -> i64 { x wrap+ 1 }
pub fn helper(x: Scaled<i64, -24>) -> Scaled<i64, -24> { x wrap+ 1 }
pub fn caller(x: Scaled<i64, -24>) -> Scaled<i64, -24> { helper(x) wrap+ x }
EOF

"$SEED" vcs snap "$WORK/s3_a.seed" --repo "$REPO" --agent agA --change s3_a --base base --no-head
"$SEED" vcs snap "$WORK/s3_b.seed" --repo "$REPO" --agent agB --change s3_b --base base --no-head
if OUT3=$("$SEED" vcs merge s3_a s3_b --repo "$REPO"); then
  echo "FAIL: silent E0205 merge should have been rejected!" >&2; exit 1
fi
echo "$OUT3"
echo "$OUT3" | grep -q "E0205"

# --- Scenario 4: Kan-Pin ABI protection (E0701) ---
echo "=== Scenario 4: Kan-Pin ABI block E0701 ==="
"$SEED" vcs pin Ledger64 --repo "$REPO"
cat > "$WORK/s4_bad_abi.seed" <<'EOF'
namespace demo_vcs
pub cell64 Ledger64 {
    player: i64
    corp: i64
    extra: u64
    epoch: u64
    pad: Vector<u8, 32>
}
pub fn f0(x: i64) -> i64 { x wrap+ 1 }
pub fn helper(x: Scaled<i64, -24>) -> Scaled<i64, -24> { x wrap+ 1 }
EOF
if OUT4=$("$SEED" vcs snap "$WORK/s4_bad_abi.seed" --repo "$REPO" --agent rogue --change s4_bad --base HEAD); then
  echo "FAIL: Kan-Pin violation should have been rejected!" >&2; exit 1
fi
echo "$OUT4"
echo "$OUT4" | grep -q "E0701"

# --- Scenario 5: Tombstone negative memory (E0702) ---
echo "=== Scenario 5: Tombstone negative memory E0702 ==="
cat > "$WORK/s5_bad.seed" <<'EOF'
namespace demo_vcs
pub fn bad_fn(a: i64, b: i64) -> i64 {
    (a ^ b) wrap+ 777
}
EOF
"$SEED" vcs refute "$WORK/s5_bad.seed" --fn bad_fn --code E0205 --repo "$REPO"

cat > "$WORK/s5_isomorphic.seed" <<'EOF'
namespace demo_vcs
// Renamed params + blank lines, identical canonical skeleton!


pub fn bad_fn(x_renamed: i64, y_renamed: i64) -> i64 {
    (x_renamed ^ y_renamed) wrap+ 777
}
EOF
if OUT5=$("$SEED" vcs snap "$WORK/s5_isomorphic.seed" --repo "$REPO" --agent amnesiac --change s5_iso --base base --no-head); then
  echo "FAIL: Tombstone isomorphic resubmission should have been rejected!" >&2; exit 1
fi
echo "$OUT5"
echo "$OUT5" | grep -q "E0702"

# --- Scenario 6: L1 Superposition -> --resolve=mdl -> undo ---
echo "=== Scenario 6: Superpos -> MDL resolve -> undo ==="
cat > "$WORK/s6_heavy.seed" <<'EOF'
namespace demo_vcs
pub cell64 Ledger64 {
    player: i64
    corp: i64
    epoch: u64
    flags: u64
    pad: Vector<u8, 32>
}
pub fn f0(x: i64) needs [Magic(4)] -> i64 {
    if x > 0 { x wrap+ 2 } else { x wrap+ 2 }
}
pub fn helper(x: Scaled<i64, -24>) -> Scaled<i64, -24> { x wrap+ 1 }
EOF

cat > "$WORK/s6_lean.seed" <<'EOF'
namespace demo_vcs
pub cell64 Ledger64 {
    player: i64
    corp: i64
    epoch: u64
    flags: u64
    pad: Vector<u8, 32>
}
pub fn f0(x: i64) needs [Magic(4)] -> i64 {
    x wrap+ 2
}
pub fn helper(x: Scaled<i64, -24>) -> Scaled<i64, -24> { x wrap+ 1 }
EOF

"$SEED" vcs snap "$WORK/s6_heavy.seed" --repo "$REPO" --agent heavy --change s6_h --base base --no-head
"$SEED" vcs snap "$WORK/s6_lean.seed" --repo "$REPO" --agent lean --change s6_l --base base --no-head
OUT6_SUP=$("$SEED" vcs merge s6_h s6_l --repo "$REPO")
echo "$OUT6_SUP"
echo "$OUT6_SUP" | grep -q "SUPERPOS f0"
set +e
"$SEED" vcs merge s6_h s6_l --repo "$REPO" --strict >/dev/null
RC_STRICT=$?
set -e
test "$RC_STRICT" -eq 3

OUT6_MDL=$("$SEED" vcs merge s6_h s6_l --repo "$REPO" --resolve=mdl)
echo "$OUT6_MDL"
echo "$OUT6_MDL" | grep -q "MDL_PICK f0"
echo "$OUT6_MDL" | grep -q "magic=0"

"$SEED" vcs undo --repo "$REPO"
"$SEED" vcs log --limit 5 --repo "$REPO"

# --- Scenario 7: export-git lossless roundtrip ---
echo "=== Scenario 7: export-git roundtrip ==="
"$SEED" vcs merge s1_a s1_b --repo "$REPO" --strict >/dev/null
"$SEED" vcs export-git "$WORK/exported.seed" --repo "$REPO"
"$SEED" check --agent "$WORK/exported.seed"
"$SEED" build "$WORK/exported.seed" -o "$WORK/exported.h" --with-pod
"$SEED" emit-wasm "$WORK/exported.seed" -o "$WORK/exported.wasm"
if [ -n "$AUD" ] && [ -x "$AUD" ]; then
  "$AUD" wasm "$WORK/exported.wasm" --ring0 --no-path-leaks --strict
else
  echo "SKIP: auditor not found (skipping wasm strict gate in test_vcs.sh)"
fi

# --- Scenario 8: Bidirectional SDGC <-> .seed roundtrip & zero-text .sdat ---
echo "=== Scenario 8: SDGC <-> .seed roundtrip & zero-text .sdat ==="
"$SEED" lens to-sdag "$ROOT/std/jet2.seed" -o "$WORK/jet2.sdag" --col --with-decls
"$SEED" lens to-seed "$WORK/jet2.sdag" -o "$WORK/jet2_rt.seed"
ABI_ORIG=$("$SEED" check --agent "$ROOT/std/jet2.seed" | grep -oE 'abi=0x[0-9A-Fa-f]+')
ABI_RT=$("$SEED" check --agent "$WORK/jet2_rt.seed" | grep -oE 'abi=0x[0-9A-Fa-f]+')
echo "jet2 orig=$ABI_ORIG rt=$ABI_RT"
test -n "$ABI_ORIG" && test "$ABI_ORIG" = "$ABI_RT"

python3 - "$REPO" <<'PY'
import glob, struct, sys
repo = sys.argv[1]
atoms = glob.glob(f"{repo}/store/atoms/*.sdat")
assert len(atoms) > 0, "no .sdat atoms found"
for p in atoms:
    with open(p, "rb") as f:
        hdr = f.read(80)
    magic, ver, kind, flags = struct.unpack_from("<IBBB", hdr, 0)
    sdgc_bytes, src_bytes = struct.unpack_from("<II", hdr, 56)
    assert src_bytes == 0, f"{p}: expected src_bytes=0, got {src_bytes}"
    assert sdgc_bytes > 0, f"{p}: expected sdgc_bytes>0, got {sdgc_bytes}"
print(f"ZERO_TEXT_VERIFIED atoms={len(atoms)} src_bytes=0")
PY

# --- Scenario 9: Single-function incremental put & rm ---
echo "=== Scenario 9: incremental put & rm ==="
cat > "$WORK/patch_f_gamma.seed" <<'EOF'
namespace demo_vcs
pub fn f_gamma(x: i64) -> i64 {
    x wrap+ 99
}
EOF
OUT9_PUT=$("$SEED" vcs put "$WORK/patch_f_gamma.seed" --repo "$REPO" --agent inc --change s9_put)
echo "$OUT9_PUT"
echo "$OUT9_PUT" | grep -q "PUT op="
echo "$OUT9_PUT" | grep -q "patched=1"

OUT9_RM=$("$SEED" vcs rm f_gamma --repo "$REPO" --agent inc --change s9_rm)
echo "$OUT9_RM"
echo "$OUT9_RM" | grep -q "RM f_gamma"

"$SEED" vcs pin Ledger64 --repo "$REPO"
if OUT9_PIN=$("$SEED" vcs rm Ledger64 --repo "$REPO" --agent rogue --change s9_bad); then
  echo "FAIL: rm on Kan-Pinned Ledger64 should fail with E0701!" >&2; exit 1
fi
echo "$OUT9_PIN"
echo "$OUT9_PIN" | grep -q "E0701"

# --- Scenario 10: SUPERPOS wavefunction auto-collapse + Tombstone ---
echo "=== Scenario 10: SUPERPOS wavefunction auto-collapse ==="
REPO10="$WORK/repo10/.seed"
"$SEED" vcs init --repo "$REPO10"
cat > "$WORK/s10_base.seed" <<'EOF'
namespace col_ns
pub fn helper(x: Scaled<i64, -24>) -> Scaled<i64, -24> { x wrap+ 1 }
EOF
"$SEED" vcs snap "$WORK/s10_base.seed" --repo "$REPO10" --agent base --change c_base

cat > "$WORK/s10_bad.seed" <<'EOF'
namespace col_ns
pub fn helper(x: Scaled<i64, -24>) -> Scaled<i64, -36> { rescale(x, -36) }
EOF
cat > "$WORK/s10_good.seed" <<'EOF'
namespace col_ns
pub fn helper(x: Scaled<i64, -24>) -> Scaled<i64, -24> { x wrap+ 5 }
pub fn caller(x: Scaled<i64, -24>) -> Scaled<i64, -24> { helper(x) wrap+ x }
EOF
"$SEED" vcs snap "$WORK/s10_bad.seed" --repo "$REPO10" --agent agA --change c_bad --base c_base --no-head
"$SEED" vcs snap "$WORK/s10_good.seed" --repo "$REPO10" --agent agB --change c_good --base c_base --no-head
OUT10=$("$SEED" vcs merge c_bad c_good --repo "$REPO10" --strict)
echo "$OUT10"
echo "$OUT10" | grep -q "COLLAPSE helper"
echo "$OUT10" | grep -q "conflicts=0"
TB_CNT=$(find "$REPO10/store/tombstones" -name '*.sdtb' 2>/dev/null | wc -l | tr -d ' ')
echo "tombstones=$TB_CNT"
test "$TB_CNT" -ge 1

# --- Scenario 11: Diamond dual-parent BFS LCA ---
echo "=== Scenario 11: Diamond dual-parent BFS LCA ==="
REPO11="$WORK/repo11/.seed"
"$SEED" vcs init --repo "$REPO11"
cat > "$WORK/d_base.seed" <<'EOF'
namespace dia_ns
pub fn f_alpha(x: i64) -> i64 { x wrap+ 1 }
pub fn f_beta(x: i64) -> i64 { x wrap+ 2 }
EOF
"$SEED" vcs snap "$WORK/d_base.seed" --repo "$REPO11" --agent base --change d_base
cat > "$WORK/d_a.seed" <<'EOF'
namespace dia_ns
pub fn f_alpha(x: i64) -> i64 { x wrap+ 10 }
EOF
cat > "$WORK/d_b.seed" <<'EOF'
namespace dia_ns
pub fn f_beta(x: i64) -> i64 { x wrap+ 20 }
EOF
"$SEED" vcs put "$WORK/d_a.seed" --repo "$REPO11" --agent agA --change d_a --base d_base --no-head
"$SEED" vcs put "$WORK/d_b.seed" --repo "$REPO11" --agent agB --change d_b --base d_base --no-head
"$SEED" vcs merge d_a d_b --repo "$REPO11" --strict
cat > "$WORK/d_c.seed" <<'EOF'
namespace dia_ns
pub fn f_beta(x: i64) -> i64 { x wrap+ 30 }
EOF
"$SEED" vcs put "$WORK/d_c.seed" --repo "$REPO11" --agent agC --change d_c --base d_b --no-head
OUT11=$("$SEED" vcs merge HEAD d_c --repo "$REPO11" --strict)
echo "$OUT11"
echo "$OUT11" | grep -q "conflicts=0"

# --- Scenario 12: Multi-Namespace Root Manifest ---
echo "=== Scenario 12: Multi-Namespace Root Manifest ==="
REPO12="$WORK/repo12/.seed"
"$SEED" vcs init --repo "$REPO12"
cat > "$WORK/lib_math.seed" <<'EOF'
namespace lib_math
pub fn scale_add(x: Scaled<i64, -24>) -> Scaled<i64, -24> { x wrap+ 1 }
EOF
cat > "$WORK/app_ledger.seed" <<'EOF'
namespace app_ledger
pub fn run_calc(x: Scaled<i64, -24>) -> Scaled<i64, -24> { scale_add(x) wrap+ x }
EOF
"$SEED" vcs snap "$WORK/lib_math.seed" --repo "$REPO12" --agent lib --change lib_v1 --no-head
"$SEED" vcs snap "$WORK/app_ledger.seed" --repo "$REPO12" --agent app --change app_v1 --no-head
"$SEED" vcs manifest sync --ref lib_v1 --repo "$REPO12"
"$SEED" vcs manifest sync --ref app_v1 --repo "$REPO12"
"$SEED" vcs manifest link app_ledger lib_math --repo "$REPO12"

# L1 impl edit -> MANIFEST_SKIP
cat > "$WORK/lib_math_l1.seed" <<'EOF'
namespace lib_math
pub fn scale_add(x: Scaled<i64, -24>) -> Scaled<i64, -24> { x wrap+ 2 }
EOF
"$SEED" vcs snap "$WORK/lib_math_l1.seed" --repo "$REPO12" --agent lib --change lib_v2 --base lib_v1 --no-head
"$SEED" vcs manifest sync --ref lib_v2 --repo "$REPO12"
OUT12_SKIP=$("$SEED" vcs manifest check --repo "$REPO12")
echo "$OUT12_SKIP"
echo "$OUT12_SKIP" | grep -q "MANIFEST_SKIP"

# L2 Scaled return break -> MANIFEST_FAIL + E0205
cat > "$WORK/lib_math_l2.seed" <<'EOF'
namespace lib_math
pub fn scale_add(x: Scaled<i64, -24>) -> Scaled<i64, -36> { rescale(x, -36) }
EOF
"$SEED" vcs snap "$WORK/lib_math_l2.seed" --repo "$REPO12" --agent lib --change lib_v3 --base lib_v2 --no-head
"$SEED" vcs manifest sync --ref lib_v3 --repo "$REPO12"
if OUT12_FAIL=$("$SEED" vcs manifest check --repo "$REPO12"); then
  echo "FAIL: Manifest L2 breaking change should fail!" >&2; exit 1
fi
echo "$OUT12_FAIL"
echo "$OUT12_FAIL" | grep -q "E0205"
echo "$OUT12_FAIL" | grep -q "MANIFEST_FAIL"

# --- Scenario 13: Cross-namespace Manifest cycle detection (E0501 H^1 obstruction) ---
echo "=== Scenario 13: Manifest dependency cycle E0501 ==="
"$SEED" vcs manifest link lib_math app_ledger --repo "$REPO12"
if OUT13=$("$SEED" vcs manifest check --repo "$REPO12"); then
  echo "FAIL: Cyclic manifest dependency should fail with E0501!" >&2; exit 1
fi
echo "$OUT13"
echo "$OUT13" | grep -q "E0501"

echo "VCS_ALL_13_SCENARIOS_PASS"
