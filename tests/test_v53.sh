#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Seed v5.3.0 Architectural Convergence Verification Suite:
#   1. Pure-Init Convergence Theory (spec/SeedConvergence.lean) & Agent Card Split
#   2. Decoupled Scale(L) Shared-Body Emission (ARM64 --exec & C17 forward prototypes)
#   3. Secret<T> Deterministic Epilogue Zeroization (ARM64 + C17 + CT + TV)
#   4. Ring-0 Direct-Product Vector Audit Decoupling (--ring-vec vs --pure-gpr)
#   5. Compositional DAG-Branch ARM64 TV (tests/valid/v53_tv_dag.seed)
#   6. Zero Compiler alpha-MDL Clones
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

SEED="${SEED_BIN:-./build/seed}"
LEAN="${LEAN:-$(command -v lean 2>/dev/null || echo "$HOME/.elan/bin/lean")}"
AUDITOR="${AUDITOR:-$(command -v auditor 2>/dev/null || echo "$HOME/.local/bin/auditor")}"
CORPUS_DIR="${SEED_SHOWDOWN_V52_DIR:-$ROOT/../seed_showdown_v52}/corpus"

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== [1/6] Pure-Init Lean 4 Theory (spec/SeedConvergence.lean) & Agent Card Split ==="
"$LEAN" -DwarningAsError=true spec/SeedConvergence.lean
test ! -e spec/SeedConvergence.olean
"$SEED" audit-lean spec/SeedConvergence.lean --strict
if [ -x "$AUDITOR" ]; then
  "$AUDITOR" lean --pure-init --no-olean --strict spec/SeedConvergence.lean
fi

CARD_BYTES="$(wc -c < spec/agent_card.md | tr -d '[:space:]')"
echo "AGENT_CARD_BYTES=$CARD_BYTES (limit=4200)"
test "$CARD_BYTES" -le 4200
test -s spec/agent_card_math.md

echo "=== [2/6] Decoupled Scale(L) Shared-Body Emission (ARM64 --exec & C17) ==="
EMIT_OUT="$("$SEED" emit-arm64 bench/showdown_v52/json_holo_seed.seed --exec --fn main -o "$TMP_DIR/seed_json_exec")"
echo "$EMIT_OUT"
JSON_BYTES="$(wc -c < "$TMP_DIR/seed_json_exec" | tr -d '[:space:]')"
JSON_INSNS="$(printf '%s\n' "$EMIT_OUT" | sed -n 's/.*insns=\([0-9][0-9]*\).*/\1/p')"
echo "SEED_JSON_EXEC bytes=$JSON_BYTES insns=$JSON_INSNS (limits: <25000 B, <3500 insns)"
test "$JSON_BYTES" -lt 25000
test -n "$JSON_INSNS"
test "$JSON_INSNS" -lt 3500

codesign --verify --verbose "$TMP_DIR/seed_json_exec"
"$SEED" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --strict "$TMP_DIR/seed_json_exec"

# Shared-body C17 forward prototypes compile cleanly under -Wall -Wextra -Werror
"$SEED" build bench/showdown_v52/json_holo_seed.seed -o "$TMP_DIR/json_gen.h" --with-pod
printf '#define SEED_ENABLE_HOST_IO 1\n#include "json_gen.h"\nint main(void) { return (int)seed_fn_main(); }\n' > "$TMP_DIR/json_c17.c"
cc -std=c17 -O2 -Wall -Wextra -Werror -I"$TMP_DIR" "$TMP_DIR/json_c17.c" -o "$TMP_DIR/json_c17"

if [ -f "$CORPUS_DIR/nested_64k.json" ] && [ -f "$CORPUS_DIR/evil_depth64.json" ]; then
  GOT_ARM64="$("$TMP_DIR/seed_json_exec" < "$CORPUS_DIR/nested_64k.json")"
  GOT_C17="$("$TMP_DIR/json_c17" < "$CORPUS_DIR/nested_64k.json")"
  WANT_JSON="o=502 a=751 s=3339 n=1752 b=501 u=166 sum=277783"
  echo "JSON_ARM64=$GOT_ARM64"
  echo "JSON_C17=$GOT_C17"
  test "$GOT_ARM64" = "$WANT_JSON"
  test "$GOT_C17" = "$WANT_JSON"

  set +e
  EVIL_OUT="$("$TMP_DIR/seed_json_exec" < "$CORPUS_DIR/evil_depth64.json")"
  EVIL_RC=$?
  set -e
  echo "JSON_EVIL=$EVIL_OUT rc=$EVIL_RC"
  test "$EVIL_OUT" = "ERR=DEPTH"
  test "$EVIL_RC" -eq 1
else
  echo "NOTE: external corpus not found at $CORPUS_DIR; verifying inline JSON parity"
  GOT_INLINE="$(printf '{"a":[1,2,3],"b":true,"c":null}' | "$TMP_DIR/seed_json_exec")"
  echo "JSON_INLINE=$GOT_INLINE"
  test "$GOT_INLINE" = "o=1 a=1 s=3 n=3 b=1 u=1 sum=6"
fi

echo "=== [3/6] Secret<T> Deterministic Epilogue Zeroization (ARM64 + C17 + TV) ==="
"$SEED" emit-arm64 bench/showdown_v52/chacha20_seed.seed -o "$TMP_DIR/chacha.o"
DISASM="$(objdump -d --disassemble-symbols=_chacha_secret_mix "$TMP_DIR/chacha.o")"
echo "$DISASM"
printf '%s\n' "$DISASM" | grep -qE "mov[[:space:]]+x9,[[:space:]]+xzr"
printf '%s\n' "$DISASM" | grep -qE "mov[[:space:]]+x15,[[:space:]]+xzr"
printf '%s\n' "$DISASM" | grep -qE "str[[:space:]]+xzr,[[:space:]]+\[sp"

AB_SEC="$("$SEED" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --branchless --fn chacha_secret_mix --strict "$TMP_DIR/chacha.o")"
echo "$AB_SEC"
printf '%s\n' "$AB_SEC" | grep -q "cond_br=0"
printf '%s\n' "$AB_SEC" | grep -q "ok=true"

"$SEED" verify-tv bench/showdown_v52/chacha20_seed.seed --arm64

"$SEED" build bench/showdown_v52/chacha20_seed.seed -o "$TMP_DIR/chacha_gen.h" --with-pod
grep -q "seed_zeroize_u64(" "$TMP_DIR/chacha_gen.h"
printf '#include "chacha_gen.h"\nuint64_t exp_chacha_secret_mix(uint64_t a, uint64_t b, uint64_t f) { return seed_fn_chacha_secret_mix(a, b, f); }\n' > "$TMP_DIR/chacha_ct.c"
cc -std=c17 -O2 -Wall -Wextra -Werror -I"$TMP_DIR" -c "$TMP_DIR/chacha_ct.c" -o "$TMP_DIR/chacha_ct.o"
if [ -x "$AUDITOR" ]; then
  "$AUDITOR" bug --check-nsw --strict "$TMP_DIR/chacha_ct.c"
  "$AUDITOR" ct --fn exp_chacha_secret_mix --o3 --strict "$TMP_DIR/chacha_ct.c"
fi

echo "=== [4/6] audit-bin --ring-vec vs --pure-gpr Direct-Product Ring R^k Decoupling ==="
cat > "$TMP_DIR/ring_vec.s" <<'EOF'
.text
.globl _ring_int_vec
_ring_int_vec:
    ldr q0, [x0]
    ldr q1, [x1]
    add v0.2d, v0.2d, v1.2d
    eor v0.16b, v0.16b, v1.16b
    shl v0.4s, v0.4s, #7
    ushr v0.4s, v0.4s, #3
    str q0, [x0]
    ret

.globl _fp_decoh
_fp_decoh:
    fadd v0.2d, v0.2d, v1.2d
    fdiv d0, d0, d1
    ret
EOF
cc -target arm64-apple-macos14 -c "$TMP_DIR/ring_vec.s" -o "$TMP_DIR/ring_vec.o"
RV_OK="$("$SEED" audit-bin --arm64 --ring-vec --fn ring_int_vec --strict "$TMP_DIR/ring_vec.o")"
echo "$RV_OK"
printf '%s\n' "$RV_OK" | grep -q "fp_ops=0 int_vec=7"
printf '%s\n' "$RV_OK" | grep -q "ok=true"

set +e
PG_FAIL="$("$SEED" audit-bin --arm64 --pure-gpr --fn ring_int_vec --strict "$TMP_DIR/ring_vec.o")"
PG_RC=$?
FP_FAIL="$("$SEED" audit-bin --arm64 --ring-vec --fn fp_decoh --strict "$TMP_DIR/ring_vec.o")"
FP_RC=$?
set -e
echo "$PG_FAIL (rc=$PG_RC)"
echo "$FP_FAIL (rc=$FP_RC)"
test "$PG_RC" -ne 0
test "$FP_RC" -ne 0
printf '%s\n' "$FP_FAIL" | grep -q "fp_ops=2"

echo "=== [5/6] Compositional DAG-Branch ARM64 TV (tests/valid/v53_tv_dag.seed) ==="
"$SEED" check --agent tests/valid/v53_tv_dag.seed
"$SEED" test tests/valid/v53_tv_dag.seed
"$SEED" test --arm64 tests/valid/v53_tv_dag.seed
"$SEED" verify-tv tests/valid/v53_tv_dag.seed --arm64 --strict

echo "=== [6/6] Zero Compiler alpha-MDL Clones ==="
MDL_OUT="$("$SEED" mdl --scan compiler --strict)"
echo "$MDL_OUT"
printf '%s\n' "$MDL_OUT" | grep -q "clones=0"

echo "TEST_V53_PASS"
