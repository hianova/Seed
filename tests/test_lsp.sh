#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SEED="${SEED_BIN:-$ROOT/build/seed}"

python3 - "$SEED" <<'PY'
import json
import subprocess
import sys

seed_bin = sys.argv[1]
proc = subprocess.Popen(
    [seed_bin, "lsp"],
    stdin=subprocess.PIPE,
    stdout=subprocess.PIPE,
    stderr=subprocess.PIPE,
)

def send(msg):
    body = json.dumps(msg).encode("utf-8")
    header = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii")
    proc.stdin.write(header + body)
    proc.stdin.flush()

def recv():
    content_len = 0
    while True:
        line = proc.stdout.readline()
        if not line:
            raise RuntimeError("LSP EOF before header end")
        if line in (b"\r\n", b"\n"):
            break
        if line.lower().startswith(b"content-length:"):
            content_len = int(line.split(b":", 1)[1].strip())
    raw = proc.stdout.read(content_len)
    return json.loads(raw.decode("utf-8"))

uri = "file:///tmp/lsp_demo.seed"
valid_src = """namespace lsp_demo

struct Pair {
    a: u64,
    b: u64,
}

pub fn add_mix(x: u64, y: u64) -> u64 {
    let z = x wrap+ y
    z ^ 7
}
"""
invalid_src = """namespace lsp_demo

pub fn bad_div(x: u64) -> u64 {
    x / 2
}
"""

# 1. initialize
send({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"processId": None, "capabilities": {}}})
init_resp = recv()
caps = init_resp["result"]["capabilities"]
assert caps["textDocumentSync"] == 1, caps
assert caps["hoverProvider"] is True, caps
assert caps["documentSymbolProvider"] is True, caps
assert caps["documentFormattingProvider"] is True, caps
send({"jsonrpc": "2.0", "method": "initialized", "params": {}})

# 2. didOpen valid -> 0 diagnostics
send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": uri, "languageId": "seed", "version": 1, "text": valid_src}}})
d1 = recv()
assert d1["method"] == "textDocument/publishDiagnostics"
assert len(d1["params"]["diagnostics"]) == 0, d1

# 3. didChange invalid (/) -> E0101
send({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {"textDocument": {"uri": uri, "version": 2}, "contentChanges": [{"text": invalid_src}]}})
d2 = recv()
codes = [d["code"] for d in d2["params"]["diagnostics"]]
assert "E0101" in codes, d2

# 4. didChange back to valid -> 0 diagnostics
send({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {"textDocument": {"uri": uri, "version": 3}, "contentChanges": [{"text": valid_src}]}})
d3 = recv()
assert len(d3["params"]["diagnostics"]) == 0, d3

# 5. hover on `add_mix` (line 7, char 9)
send({"jsonrpc": "2.0", "id": 2, "method": "textDocument/hover", "params": {"textDocument": {"uri": uri}, "position": {"line": 7, "character": 9}}})
h = recv()
hval = h["result"]["contents"]["value"]
assert "add_mix" in hval and "phase:" in hval and "abi:" in hval, h

# 6. documentSymbol -> Pair and add_mix
send({"jsonrpc": "2.0", "id": 3, "method": "textDocument/documentSymbol", "params": {"textDocument": {"uri": uri}}})
syms = recv()["result"]
names = {s["name"] for s in syms}
assert "Pair" in names and "add_mix" in names, syms

# 7. formatting -> non-empty TextEdit that re-parses cleanly
send({"jsonrpc": "2.0", "id": 4, "method": "textDocument/formatting", "params": {"textDocument": {"uri": uri}, "options": {"tabSize": 4, "insertSpaces": True}}})
edits = recv()["result"]
assert len(edits) == 1 and "add_mix" in edits[0]["newText"], edits

formatted = edits[0]["newText"]
send({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {"textDocument": {"uri": uri, "version": 4}, "contentChanges": [{"text": formatted}]}})
d4 = recv()
assert len(d4["params"]["diagnostics"]) == 0, d4

# 8. shutdown + exit
send({"jsonrpc": "2.0", "id": 5, "method": "shutdown", "params": None})
sh = recv()
assert sh["result"] is None, sh
send({"jsonrpc": "2.0", "method": "exit"})
rc = proc.wait(timeout=5)
assert rc == 0, f"expected exit 0, got {rc}"
print("LSP_ALL_CHECKS_PASS")
PY
