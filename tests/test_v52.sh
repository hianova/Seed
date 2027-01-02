#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Seed v5.2.0 Prerequisites Acceptance Suite (legacy bootstrap retired in v7.0.0)
set -euo pipefail

SEED_BIN="${SEED_BIN:-./build/seed}"
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== [Gate 1/2] v5.2.0 prerequisites across all backends ==="
"$SEED_BIN" check tests/valid/v52_selfhost_prereqs.seed
"$SEED_BIN" test tests/valid/v52_selfhost_prereqs.seed
"$SEED_BIN" test --arm64 tests/valid/v52_selfhost_prereqs.seed
"$SEED_BIN" verify-tv tests/valid/v52_selfhost_prereqs.seed --arm64
"$SEED_BIN" prove tests/valid/v52_selfhost_prereqs.seed --strict
"$SEED_BIN" emit-wasm tests/valid/v52_selfhost_prereqs.seed -o "$TMP_DIR/p.wasm"
"$SEED_BIN" audit-bin --wasm --ring0 --no-path-leaks --strict "$TMP_DIR/p.wasm"
"$SEED_BIN" emit-lean tests/valid/v52_selfhost_prereqs.seed -o "$TMP_DIR/p.lean"
test -s "$TMP_DIR/p.lean"

echo "=== [Gate 2/2] MDL zero-clone gate ==="
"$SEED_BIN" mdl --scan compiler --strict

echo "TEST_V52_PASS"
