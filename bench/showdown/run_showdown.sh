#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Reproducible runner for the Seed v0.7 vs Original/Rust/Blood/TS/Python showdown.
# External clones and third-party harnesses live outside Seed/ in ../seed_showdown/.
set -euo pipefail

SEED_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
EXT_ROOT="${SEED_SHOWDOWN_DIR:-$SEED_ROOT/../seed_showdown}"

if [[ ! -d "$EXT_ROOT/repos" ]]; then
    echo "ERROR: $EXT_ROOT/repos not found. See bench/SHOWDOWN_REPORT.md for clone list." >&2
    exit 1
fi

echo "== [1/5] Check & test all 4 pure .seed engines =="
for f in lz4_seed mp4_h264_seed zlib_inflate_seed png_seed; do
    "$SEED_ROOT/build/seed" check --agent "$SEED_ROOT/bench/showdown/${f}.seed"
    "$SEED_ROOT/build/seed" test "$SEED_ROOT/bench/showdown/${f}.seed"
    "$SEED_ROOT/build/seed" build "$SEED_ROOT/bench/showdown/${f}.seed" -o "$EXT_ROOT/out/${f}_gen.h" --with-pod
done

echo "== [2/5] Rebuild Seed harness & run C/Rust/TS/Py/Seed benchmarks =="
clang -std=c17 -O2 -Wno-unused-variable "$EXT_ROOT/harness/bench_seed.c" -o "$EXT_ROOT/out/bench_seed"
"$EXT_ROOT/out/bench_c"
"$EXT_ROOT/harness/bench_rust/target/release/bench_rust"
bun "$EXT_ROOT/harness/bench_ts.ts"
bun build "$EXT_ROOT/harness/bench_ts.ts" --target=node --outfile="$EXT_ROOT/out/bench_ts_node.mjs" > /dev/null
node "$EXT_ROOT/out/bench_ts_node.mjs"
python3 "$EXT_ROOT/harness/bench_py.py"
"$EXT_ROOT/out/bench_seed"
"$EXT_ROOT/out/check_c_dec"
"$EXT_ROOT/harness/bench_rust/target/release/bench_rust" | grep RS_LZ4_FLEX
echo "SHOWDOWN_RUN_COMPLETE"
