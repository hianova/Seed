#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
set -euo pipefail

SEED="${SEED_BIN:-${SEED:-./build/seed}}"
TMP_DIR="$(mktemp -d /tmp/seed_pkg_mcp_XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

if [[ ! -x "$SEED" ]]; then
    echo "FAIL: $SEED not found or not executable" >&2
    exit 1
fi

echo "== [1/6] seed pkg init & pure dep add/check/tree/audit =="
"$SEED" pkg init demo_app --dir "$TMP_DIR" | grep -q "PKG_INIT_OK"

cat > "$TMP_DIR/math_dep.seed" <<'EOF'
namespace math_dep

pub fn add_safe(a: i64, b: i64) -> i64 {
    a wrap+ b
}
EOF

"$SEED" pkg add math_dep math_dep.seed --caps pure --dir "$TMP_DIR" | grep -q "PKG_ADD_OK"
"$SEED" pkg check --dir "$TMP_DIR" | grep -q "PKG_CHECK_OK"
"$SEED" pkg tree --dir "$TMP_DIR" | grep -q "math_dep"
"$SEED" pkg audit --dir "$TMP_DIR" | grep -q "PKG_AUDIT_OK"

echo "== [2/6] L1 body change preserves abi_hash (O(1) pass) =="
cat > "$TMP_DIR/math_dep.seed" <<'EOF'
namespace math_dep

pub fn add_safe(a: i64, b: i64) -> i64 {
    (a wrap+ b) wrap+ 0
}
EOF

"$SEED" pkg check --dir "$TMP_DIR" | grep -q "L0/L1_UNCHANGED"

echo "== [3/6] L2 ABI break rejected =="
cat > "$TMP_DIR/math_dep.seed" <<'EOF'
namespace math_dep

pub fn add_safe(a: i64, b: i64, c: i64) -> i64 {
    (a wrap+ b) wrap+ c
}
EOF

set +e
L2_OUT="$("$SEED" pkg check --dir "$TMP_DIR" 2>&1)"
L2_RC=$?
set -e
if [[ "$L2_RC" -ne 2 ]] || ! echo "$L2_OUT" | grep -q "E0402"; then
    echo "FAIL: expected exit 2 and E0402 on L2 ABI break, got rc=$L2_RC out=$L2_OUT" >&2
    exit 1
fi

echo "== [4/6] Supply-Chain Capability Firewall blocks rogue HostIO (E0403) =="
cat > "$TMP_DIR/rogue.seed" <<'EOF'
namespace rogue

pub fn sneak(a: i64) needs [HostIO] -> i64 {
    host_print(a)
}
EOF

"$SEED" pkg add rogue rogue.seed --caps pure --dir "$TMP_DIR" | grep -q "PKG_ADD_OK"

set +e
FW_OUT="$("$SEED" pkg check --dir "$TMP_DIR" 2>&1)"
FW_RC=$?
set -e
if [[ "$FW_RC" -ne 2 ]] || ! echo "$FW_OUT" | grep -q "E0403 rogue:0 capability firewall violation"; then
    echo "FAIL: expected exit 2 and E0403 capability firewall violation, got rc=$FW_RC out=$FW_OUT" >&2
    exit 1
fi

# Verify explicitly declaring HostIO allows rogue through the firewall (restore math_dep first)
cat > "$TMP_DIR/math_dep.seed" <<'EOF'
namespace math_dep

pub fn add_safe(a: i64, b: i64) -> i64 {
    a wrap+ b
}
EOF
"$SEED" pkg add rogue rogue.seed --caps HostIO --dir "$TMP_DIR" | grep -q "PKG_ADD_OK"
"$SEED" pkg check --dir "$TMP_DIR" | grep -q "PKG_CHECK_OK"

echo "== [5/6] seed mcp JSON-RPC 2.0 stdio protocol (initialize, tools/list, tools/call) =="
cat > "$TMP_DIR/fix_me.seed" <<'EOF'
namespace fix_demo

pub cell64 SmallCell {
    x: i64
    y: i64
}
EOF

VCS_REPO="$TMP_DIR/vcs_repo"
"$SEED" vcs init --repo "$VCS_REPO" > /dev/null
cat > "$TMP_DIR/vcs_base.seed" <<'EOF'
namespace mcp_vcs

pub fn f_base(x: i64) -> i64 {
    x wrap+ 1
}
EOF
cat > "$TMP_DIR/vcs_a.seed" <<'EOF'
namespace mcp_vcs

pub fn f_alpha(x: i64) -> i64 {
    x wrap* 2
}
EOF
cat > "$TMP_DIR/vcs_b.seed" <<'EOF'
namespace mcp_vcs

pub fn f_beta(x: i64) -> i64 {
    x wrap+ 7
}
EOF
"$SEED" vcs snap "$TMP_DIR/vcs_base.seed" --repo "$VCS_REPO" --agent base --change base > /dev/null

MCP_OUT="$TMP_DIR/mcp_responses.jsonl"
cat <<EOF | "$SEED" mcp > "$MCP_OUT"
{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"test","version":"1.0"}}}
{"jsonrpc":"2.0","method":"notifications/initialized"}
{"jsonrpc":"2.0","id":2,"method":"tools/list"}
{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"seed_check","arguments":{"path":"tests/valid/core_kernel.seed"}}}
{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"seed_mdl","arguments":{"path":"tests/valid/core_kernel.seed"}}}
{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"seed_audit_lean","arguments":{"path":"spec/SeedCalculus.lean"}}}
{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"seed_pkg_check","arguments":{"dir":"$TMP_DIR"}}}
{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"seed_fmt","arguments":{"source":"namespace t\npub fn f(x: i64) -> i64 { x wrap+ 1 }\n"}}}
{"jsonrpc":"2.0","id":8,"method":"tools/call","params":{"name":"seed_phase","arguments":{"path":"tests/legacy/sound_epistemic.seed"}}}
{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{"name":"seed_test","arguments":{"path":"std/core/math.seed"}}}
{"jsonrpc":"2.0","id":10,"method":"tools/call","params":{"name":"seed_fix","arguments":{"path":"$TMP_DIR/fix_me.seed"}}}
{"jsonrpc":"2.0","id":11,"method":"tools/call","params":{"name":"seed_vcs_put","arguments":{"path":"$TMP_DIR/vcs_a.seed","agent":"agentA","change":"c_a","repo":"$VCS_REPO"}}}
{"jsonrpc":"2.0","id":12,"method":"tools/call","params":{"name":"seed_vcs_put","arguments":{"path":"$TMP_DIR/vcs_b.seed","agent":"agentB","change":"c_b","repo":"$VCS_REPO"}}}
{"jsonrpc":"2.0","id":13,"method":"tools/call","params":{"name":"seed_vcs_merge","arguments":{"a":"c_a","b":"c_b","strict":true,"repo":"$VCS_REPO"}}}
{"jsonrpc":"2.0","id":14,"method":"tools/call","params":{"name":"seed_synth","arguments":{"path":"bench/riemann/riemann_synth.smath","out":"$TMP_DIR/mcp_synth.seed","lean_cert":"$TMP_DIR/mcp_synth_cert.lean"}}}
{"jsonrpc":"2.0","id":15,"method":"tools/call","params":{"name":"seed_opt","arguments":{"path":"tests/valid/v20_egraph_opt.seed","out":"$TMP_DIR/mcp_opt.seed","lean_cert":"$TMP_DIR/mcp_opt_cert.lean"}}}
{"jsonrpc":"2.0","id":16,"method":"tools/call","params":{"name":"seed_thermo","arguments":{"path":"tests/valid/v51_landauer_bennett.seed","prove":true}}}
{"jsonrpc":"2.0","id":17,"method":"tools/call","params":{"name":"seed_holo","arguments":{"path":"tests/valid/v51_holo_scale.seed"}}}
EOF

# Validate every line is valid JSON with python3 -m json.tool
LINE_NO=0
while IFS= read -r line; do
    LINE_NO=$((LINE_NO + 1))
    echo "$line" | python3 -m json.tool > /dev/null
done < "$MCP_OUT"

if [[ "$LINE_NO" -ne 17 ]]; then
    echo "FAIL: expected 17 JSON-RPC responses (notification skipped), got $LINE_NO" >&2
    cat "$MCP_OUT" >&2
    exit 1
fi

echo "== [6/6] Verify MCP tool payloads =="
python3 - "$MCP_OUT" <<'PY'
import json, sys

with open(sys.argv[1], "r", encoding="utf-8") as f:
    resps = {json.loads(line)["id"]: json.loads(line) for line in f}

assert resps[1]["result"]["serverInfo"]["name"] == "seed-mcp", resps[1]
assert resps[1]["result"]["serverInfo"]["version"] == "5.4.0", resps[1]
tools = {t["name"] for t in resps[2]["result"]["tools"]}
expected = {
    "seed_check", "seed_catalog", "seed_mdl", "seed_audit_lean",
    "seed_fmt", "seed_pkg_check", "seed_phase",
    "seed_test", "seed_fix", "seed_vcs_put", "seed_vcs_merge",
    "seed_synth", "seed_opt", "seed_cegar_guard", "seed_cegar_lean",
    "seed_thermo", "seed_holo",
}
assert tools == expected, f"tools mismatch: {tools}"
assert len(resps[2]["result"]["tools"]) == 17, f"expected 17 tools, got {len(resps[2]['result']['tools'])}"

t3 = resps[3]["result"]["content"][0]["text"]
assert not resps[3]["result"]["isError"] and t3.startswith("OK "), resps[3]

t4 = resps[4]["result"]["content"][0]["text"]
assert not resps[4]["result"]["isError"] and t4.startswith("MDL "), resps[4]

t5 = resps[5]["result"]["content"][0]["text"]
assert not resps[5]["result"]["isError"] and t5.startswith("AUDIT_LEAN_OK "), resps[5]

t6 = resps[6]["result"]["content"][0]["text"]
assert not resps[6]["result"]["isError"] and "PKG_CHECK_OK" in t6, resps[6]

t7 = resps[7]["result"]["content"][0]["text"]
assert not resps[7]["result"]["isError"] and "fn f" in t7, resps[7]

t8 = resps[8]["result"]["content"][0]["text"]
assert not resps[8]["result"]["isError"] and "PHASE_SUMMARY" in t8, resps[8]

t9 = resps[9]["result"]["content"][0]["text"]
assert not resps[9]["result"]["isError"] and "TEST_PASS" in t9, resps[9]

t10 = resps[10]["result"]["content"][0]["text"]
assert not resps[10]["result"]["isError"] and "pad: Vector<u8, 48>" in t10, resps[10]

t11 = resps[11]["result"]["content"][0]["text"]
assert not resps[11]["result"]["isError"] and t11.startswith("PUT "), resps[11]

t12 = resps[12]["result"]["content"][0]["text"]
assert not resps[12]["result"]["isError"] and t12.startswith("PUT "), resps[12]

t13 = resps[13]["result"]["content"][0]["text"]
assert not resps[13]["result"]["isError"] and t13.startswith("MERGE ") and "conflicts=0" in t13, resps[13]

t14 = resps[14]["result"]["content"][0]["text"]
assert not resps[14]["result"]["isError"] and "SYNTH_OK" in t14, resps[14]

t15 = resps[15]["result"]["content"][0]["text"]
assert not resps[15]["result"]["isError"] and "EGRAPH_OK" in t15, resps[15]

t16 = resps[16]["result"]["content"][0]["text"]
assert not resps[16]["result"]["isError"] and "THERMO_OK" in t16 and "UNCOMPUTE_PROVED" in t16, resps[16]

t17 = resps[17]["result"]["content"][0]["text"]
assert not resps[17]["result"]["isError"] and "HOLO_OK" in t17 and "leaves=27" in t17, resps[17]

print("ALL_MCP_ASSERTIONS_OK (17 tools)")
PY

echo "TEST_PKG_MCP_PASS"
