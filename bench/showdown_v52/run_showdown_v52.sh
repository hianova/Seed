#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Reproducible runner for the Seed v5.2.0 Multi-Language Showdown
# (ChaCha20 x BLAKE3 x JSON x ripgrep vs C / Rust / TypeScript / Seed v5.2.0)
# All external clones and harnesses live outside Seed/ in ../seed_showdown_v52/.
set -euo pipefail

SEED_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
EXT_ROOT="${SEED_SHOWDOWN_V52_DIR:-$SEED_ROOT/../seed_showdown_v52}"

if [[ ! -d "$EXT_ROOT/repos" ]]; then
    echo "ERROR: $EXT_ROOT/repos not found. See bench/SHOWDOWN_V52_REPORT.md for clone list." >&2
    exit 1
fi

echo "== [1/5] Check, test, and verify v5.2.0 exclusive proofs =="
for f in chacha20_seed blake3_holo_seed json_holo_seed grep_zero_c_seed; do
    "$SEED_ROOT/build/seed" check --agent "$SEED_ROOT/bench/showdown_v52/${f}.seed"
    "$SEED_ROOT/build/seed" test "$SEED_ROOT/bench/showdown_v52/${f}.seed"
done
"$SEED_ROOT/build/seed" thermo "$SEED_ROOT/bench/showdown_v52/chacha20_seed.seed" --prove --strict
"$SEED_ROOT/build/seed" rev "$SEED_ROOT/bench/showdown_v52/chacha20_seed.seed" --fn chacha_arx_bij --prove
"$SEED_ROOT/build/seed" verify-tv "$SEED_ROOT/bench/showdown_v52/chacha20_seed.seed" --arm64
"$SEED_ROOT/build/seed" holo "$SEED_ROOT/bench/showdown_v52/blake3_holo_seed.seed" --strict
"$SEED_ROOT/build/seed" holo "$SEED_ROOT/bench/showdown_v52/json_holo_seed.seed" --strict

echo "== [2/5] Emit C17 headers, Zero-Clang ARM64 --exec, and Zero-C seedc_stage3 binary =="
"$SEED_ROOT/build/seed" build "$SEED_ROOT/bench/showdown_v52/chacha20_seed.seed" -o "$EXT_ROOT/out/chacha20_gen.h" --with-pod
"$SEED_ROOT/build/seed" build "$SEED_ROOT/bench/showdown_v52/blake3_holo_seed.seed" -o "$EXT_ROOT/out/blake3_gen.h" --with-pod
"$SEED_ROOT/build/seed" build "$SEED_ROOT/bench/showdown_v52/json_holo_seed.seed" -o "$EXT_ROOT/out/json_gen.h" --with-pod
"$SEED_ROOT/build/seed" build "$SEED_ROOT/bench/showdown_v52/grep_zero_c_seed.seed" -o "$EXT_ROOT/out/grep_gen.h" --with-pod

"$SEED_ROOT/build/seed" emit-arm64 "$SEED_ROOT/bench/showdown_v52/chacha20_seed.seed" --exec --fn main -o "$EXT_ROOT/out/seed_chacha20_exec"
"$SEED_ROOT/build/seed" emit-arm64 "$SEED_ROOT/bench/showdown_v52/chacha20_seed.seed" -o "$EXT_ROOT/out/seed_chacha20.o"
"$SEED_ROOT/build/seed" emit-arm64 "$SEED_ROOT/bench/showdown_v52/blake3_holo_seed.seed" --exec --fn main -o "$EXT_ROOT/out/seed_blake3_exec"
"$SEED_ROOT/build/seed" emit-arm64 "$SEED_ROOT/bench/showdown_v52/json_holo_seed.seed" --exec --fn main -o "$EXT_ROOT/out/seed_json_exec"
"$SEED_ROOT/build/seed" emit-arm64 "$SEED_ROOT/bench/showdown_v52/grep_zero_c_seed.seed" --exec --fn main -o "$EXT_ROOT/out/seed_grep_exec"
"$SEED_ROOT/build/seedc_stage3" < "$SEED_ROOT/bench/showdown_v52/grep_zero_c_seed.seed" > "$EXT_ROOT/out/seed_grep_zero_c"
chmod +x "$EXT_ROOT/out/seed_grep_zero_c"

echo "== [3/5] Verify codesign & native audit-bin --strict =="
for b in seed_chacha20_exec seed_blake3_exec seed_json_exec seed_grep_exec seed_grep_zero_c; do
    codesign --verify --verbose "$EXT_ROOT/out/$b"
    "$SEED_ROOT/build/seed" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --strict "$EXT_ROOT/out/$b"
done
"$SEED_ROOT/build/seed" audit-bin --arm64 --pure-gpr --zero-undef --no-path-leaks --branchless --fn chacha_secret_mix --strict "$EXT_ROOT/out/seed_chacha20.o"

echo "== [4/5] Rebuild Seed C17 harness & run C / Rust / Bun / Node / Seed benchmarks =="
clang -std=c17 -O2 -Wno-unused-parameter -Wno-unused-variable -Wno-unused-function \
    -I"$EXT_ROOT/out" "$EXT_ROOT/harness/bench_seed_c17_v52.c" -o "$EXT_ROOT/out/bench_seed_c17_v52"
"$EXT_ROOT/out/bench_c_v52"
"$EXT_ROOT/harness/bench_rust_v52/target/release/bench_rust_v52"
"$EXT_ROOT/out/bench_seed_c17_v52"
bun "$EXT_ROOT/harness/bench_ts_v52.ts"
bun build "$EXT_ROOT/harness/bench_ts_v52.ts" --target=node --outfile="$EXT_ROOT/out/bench_ts_node.mjs" >/dev/null
node "$EXT_ROOT/out/bench_ts_node.mjs"

echo "== [5/5] Verify cross-language CLI parity (BLAKE3, JSON, ripgrep, evil_depth64) =="
for n in 0 1 1024 1025 65536; do
    echo "SEED_EXEC_BLAKE3_${n}=$("$EXT_ROOT/out/seed_blake3_exec" < "$EXT_ROOT/corpus/blake3_${n}.bin")"
done
echo "SEED_EXEC_JSON=$("$EXT_ROOT/out/seed_json_exec" < "$EXT_ROOT/corpus/nested_64k.json")"
set +e
EVIL_OUT="$("$EXT_ROOT/out/seed_json_exec" < "$EXT_ROOT/corpus/evil_depth64.json")"
EVIL_RC=$?
set -e
echo "SEED_EXEC_EVIL_JSON=$EVIL_OUT rc=$EVIL_RC"
test "$EVIL_RC" -eq 1
echo "GREP_ZERO_C=$("$EXT_ROOT/out/seed_grep_zero_c" < "$EXT_ROOT/corpus/search_corpus.txt")"
echo "GREP_EXEC=$("$EXT_ROOT/out/seed_grep_exec" < "$EXT_ROOT/corpus/search_corpus.txt")"
echo "RG_COUNT=$("$EXT_ROOT/repos/ripgrep/target/release/rg" -c slice_load_u32_le "$EXT_ROOT/corpus/search_corpus.txt")"
echo "SHOWDOWN_V52_RUN_COMPLETE"
