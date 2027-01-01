#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
SEED="${SEED_BIN:-./build/seed}"
LEAN_BIN="${LEAN:-$(command -v lean 2>/dev/null || echo "$HOME/.elan/bin/lean")}"
AUDITOR_BIN="${AUDITOR:-../nature/Auditor/build/auditor}"

mkdir -p build

echo "=== [Track 1a] seed cegar guard: 25_false_property_int64_min.seed ==="
OUT_1A="$("$SEED" cegar guard tests/adversarial_prove/25_false_property_int64_min.seed \
    -o build/v31_abs_fixed.seed --lean-cert build/v31_abs_cegar_cert.lean)"
echo "$OUT_1A"
echo "$OUT_1A" | grep -q "CEGAR_GUARD_OK"
echo "$OUT_1A" | grep -q "anti_vacuity=SAT"
"$SEED" check --agent build/v31_abs_fixed.seed
"$SEED" test build/v31_abs_fixed.seed
"$SEED" prove build/v31_abs_fixed.seed --strict
"$LEAN_BIN" -DwarningAsError=true build/v31_abs_cegar_cert.lean
"$AUDITOR_BIN" lean --pure-init --no-olean --strict build/v31_abs_cegar_cert.lean
"$SEED" audit-lean build/v31_abs_cegar_cert.lean --strict

echo "=== [Track 1b] seed cegar guard: multi-scar chained repair ==="
OUT_1B1="$("$SEED" cegar guard tests/cegar/v31_cegar_multi_scar.seed \
    --prop bounded_sum_no_overflow \
    -o build/v31_sum_fixed.seed --lean-cert build/v31_sum_cegar_cert.lean)"
echo "$OUT_1B1"
echo "$OUT_1B1" | grep -q "CEGAR_GUARD_OK"
"$LEAN_BIN" -DwarningAsError=true build/v31_sum_cegar_cert.lean
"$AUDITOR_BIN" lean --pure-init --no-olean --strict build/v31_sum_cegar_cert.lean
"$SEED" audit-lean build/v31_sum_cegar_cert.lean --strict

OUT_1B2="$("$SEED" cegar guard build/v31_sum_fixed.seed \
    --prop adelic_crt_p0_coherent_add \
    -o build/v31_both_fixed.seed --lean-cert build/v31_crt_cegar_cert.lean)"
echo "$OUT_1B2"
echo "$OUT_1B2" | grep -q "CEGAR_GUARD_OK"
"$SEED" check --agent build/v31_both_fixed.seed
"$SEED" test build/v31_both_fixed.seed
"$SEED" prove build/v31_both_fixed.seed --strict
"$LEAN_BIN" -DwarningAsError=true build/v31_crt_cegar_cert.lean
"$AUDITOR_BIN" lean --pure-init --no-olean --strict build/v31_crt_cegar_cert.lean
"$SEED" audit-lean build/v31_crt_cegar_cert.lean --strict

echo "=== [Track 2] seed cegar synth: riemann_synth.smath + E-Graph + WASM TV ==="
OUT_2="$("$SEED" cegar synth poc/riemann_synth.smath \
    -o build/v31_synth.seed --lean-cert build/v31_synth_cert.lean \
    --egraph --verify-tv --check-lean)"
echo "$OUT_2"
echo "$OUT_2" | grep -q "CEGAR_SYNTH_OK"
"$AUDITOR_BIN" lean --pure-init --no-olean --strict build/v31_synth_cert.lean

echo "=== [Track 3] seed cegar lean: Anti-Lobotomy + Twin .seed Refutation ==="
OUT_3A="$("$SEED" cegar lean spec/SeedDecoherence.lean --candidate spec/SeedDecoherence.lean)"
echo "$OUT_3A"
echo "$OUT_3A" | grep -q "CEGAR_LEAN_OK"

cp spec/SeedDecoherence.lean build/v31_tampered.lean
sed -i.bak 's/0 < scale \* err/0 <= scale * err/' build/v31_tampered.lean
rm -f build/v31_tampered.lean.bak
OUT_3B="$("$SEED" cegar lean spec/SeedDecoherence.lean --candidate build/v31_tampered.lean 2>&1 || true)"
echo "$OUT_3B"
echo "$OUT_3B" | grep -q "CEGAR_LEAN_FAIL stage=audit code=E0804"

OUT_3C="$("$SEED" cegar lean spec/SeedDecoherence.lean --candidate spec/SeedDecoherence.lean \
    --seed tests/adversarial_prove/25_false_property_int64_min.seed 2>&1 || true)"
echo "$OUT_3C"
echo "$OUT_3C" | grep -q "CEGAR_LEAN_FAIL stage=prove code=REFUTED"
echo "$OUT_3C" | grep -q "0x8000000000000000"

echo "=== [MCP] seed_cegar_guard + seed_cegar_lean JSON-RPC 2.0 ==="
MCP_OUT="$(printf '%s\n' \
  '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}' \
  '{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{}}' \
  '{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"seed_cegar_guard","arguments":{"path":"tests/adversarial_prove/25_false_property_int64_min.seed"}}}' \
  '{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"seed_cegar_lean","arguments":{"challenge_path":"spec/SeedDecoherence.lean","candidate_path":"build/v31_tampered.lean"}}}' \
  '{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"seed_cegar_lean","arguments":{"challenge_path":"spec/SeedDecoherence.lean","candidate_path":"spec/SeedDecoherence.lean"}}}' \
  | "$SEED" mcp)"
echo "$MCP_OUT" | grep -q '"version":"3.1.0"'
echo "$MCP_OUT" | grep -q '"seed_cegar_guard"'
echo "$MCP_OUT" | grep -q '"seed_cegar_lean"'
echo "$MCP_OUT" | grep -q 'CEGAR_GUARD_OK'
echo "$MCP_OUT" | grep -q 'E0804'
echo "$MCP_OUT" | grep -q 'CEGAR_LEAN_OK'

echo "V31_CEGAR_ALL_CHECKS_PASS"
