# Seed (v2.0.0)

**Seed** is a representation-erased, superposition-first, zero-heap, zero-float (Layer 0/1) **proof-carrying mathematical projection compiler** with a three-fiber binary SSOT (`SDAG`), **zero-float automatic fixed-point & shift synthesis (`seed synth`)**, **bounded zero-heap `SDAG` E-Graph optimization (`seed opt --egraph`, `MDL × Phase`)**, **finite Adelic CRT/RNS carry-free arithmetic (`std/core/adelic_crt.seed`)**, **built-in function-level semantic version control (`SDAG-V` / `seed vcs`)**, **standalone package/tooling ecosystem (`fmt`, `test`, `run`, `pkg` Capability Firewall, 13-tool stdio JSON-RPC `mcp`)**, daily Zero-Lean builds, and on-demand zero-`.olean` Pure-`Init` Lean 4 verification.

## Architecture

- [`spec/`](spec/) — Frozen specs (**22 reserved keywords**, unchanged since v0.1):
  - [`spec/seed_grammar.ebnf`](spec/seed_grammar.ebnf) (`Seed v1.0.0`, LL(1)/PEG, constrained-decoding ready)
  - [`spec/agent_card.md`](spec/agent_card.md) (`4,798 B` / `634 words` / `58 lines`, **`< 1,500 tokens`** fixed KV-cache prefix, v2.0.0 `synth`, `opt --egraph`, `adelic_crt`, 13 MCP tools)
  - [`spec/sdag_format.md`](spec/sdag_format.md) (`SDGR` / `SDGC` three-fiber DAG, `76` opcodes in 16 B `seed_skel_node_t`, v0.4–v1.0 extensions, and `## v2.0`)
  - [`spec/v1_api_freeze.md`](spec/v1_api_freeze.md) — Frozen Seed v1.0.0 API/ABI contracts + v2.0.0 additive extensions
  - [`spec/SeedCalculus.lean`](spec/SeedCalculus.lean) (**60** Pure-`Init` Lean 4 theorems/declarations, `30,864 B`, `514 B/thm`, `0 .olean`, passes `lean -DwarningAsError=true`, `auditor lean --pure-init --no-olean --strict`, and `seed audit-lean --strict`)
- [`compiler/`](compiler/) — Zero-heap Pure-C17 compiler (`build/seed`: **`644,824 B`**, `build/seed_dogfood`: **`644,832 B`**, `17 .c + 1 .h = 20,091 lines`, **`0` NSW findings across `276` functions**, `0 .olean`):
  - `seed_common.h`, `seed_sdag.c`, `seed_lens.c`, `seed_air.c`, `seed_diag.c`, `seed_emit_c17.c`, `seed_emit_lean.c`, `seed_emit_wasm.c`, `seed_emit_wgsl.c`, `seed_mdl.c`, `seed_audit_lean.c`, `seed_vcs.c`, `seed_runner.c`, `seed_pkg.c`, `seed_mcp.c`, `seed_synth.c`, `seed_egraph.c`, `seed_cli.c`
  - **v2.0.0 Proof-Carrying Mathematical Projection** (0 new keywords, 16 B `seed_skel_node_t` unchanged, 0 heap):
    - **Pillar 1 — `seed synth` ([`seed_synth.c`](compiler/seed_synth.c))**: zero-float 256-bit dyadic ($Q_{96}$) affine error + overflow solver mapping declarative `.smath` specs ([`poc/riemann_synth.smath`](poc/riemann_synth.smath)) to Ring-0 `.seed` Horner/shift kernels and Pure-`Init` Lean 4 error/overflow certs (`by omega`). **PoC-3** auto-synthesizes all 4 Riemann-Siegel kernels (`C0`, `atanh`, `cos`, `sin` + auto-scale `Q36` `exp`), passes `auditor asm --ring0-gate` (`1,784 insns`, `max_stack=176 B`, `fp_simd=0`, `div=0`, `indirect_br=0`, `ok=true`), `build/riemann_synth_cert.lean` (`theorems=10`, `3,486 B`, `violations=0`), and certifies **`10,000 / 10,000`** zeros (`DIFF=1`, `0 missed, 0 spurious`).
    - **Pillar 2 — `seed opt --egraph` ([`seed_egraph.c`](compiler/seed_egraph.c))**: bounded zero-heap static E-Graph (`4096` nodes / `2048` classes) over pure SDAG subexpressions with joint `INFO × Phase` cost extraction, `pod_abi_hash` invariance, and Pure-`Init` Lean 4 equivalence certificates (`build/v20_egraph_cert.lean`: `theorems=6`, `2,041 B`, `violations=0`). On [`tests/valid/v20_egraph_opt.seed`](tests/valid/v20_egraph_opt.seed): `EGRAPH_OK rewrites=5 sdgc=1160->1105 nl=6->4 abi_preserved=1` (`LINEAR_POD=3`).
    - **Pillar 3 — Finite Adelic CRT ([`std/core/adelic_crt.seed`](std/core/adelic_crt.seed))**: 4 pairwise-coprime shift-reducible prime slices ($p_0=2^{31}-1, p_1=2^{31}-19, p_2=2^{31}-61, p_3=2^{31}-69$, ~124-bit carry-free ring ops in `cell64 AdelicVal64`), zero-division Garner reconstruction (`needs [Observe]`), **`build/adelic_crt.wasm`** (`2,652 B`, `imp=0`, `pages=4/4`, Bun verified 120-bit multiply), and `needs [Gpu]` WGSL (`auditor gpu --strict`: `vetos=0 warns=0`).
    - **13 MCP Tools**: `seed mcp` (`serverInfo.version = "2.0.0"`) adds `seed_synth` and `seed_opt` (`ALL_MCP_ASSERTIONS_OK (13 tools)`).
  - **v1.0.0 Release Hardening** (0 new keywords, 16 B `seed_skel_node_t` unchanged, `72 → 76` opcodes):
    - **Batch Slice Ops & `HostIO`**: `slice_copy`, `slice_load_u32_le`, `slice_load_u64_le`, `slice_store_u32_le` (bounds-checked pure GPR, `E0304`/`E0203`), plus Layer-2 `host_stdin_read` / `host_stdout_write` (`SEED_EFF_HOST_IO`, guarded by `#ifdef SEED_ENABLE_HOST_IO`, `E0403` outside `needs [HostIO]`).
    - **Static Caps & `E0603`**: `SEED_MAX_TOKS=32768`, `SEED_MAX_SKEL=16384`, `SEED_MAX_SLOTS=8192`, `SEED_MAX_SYMS=65536`, `SEED_MAX_FNS=512`, `SEED_MAX_TYPES=256`, `locals <= 64` (hard diagnostic `E0603` on overflow, zero silent truncation).
    - **`--ring0-strict` & `--lib`**: `match` lowers to `if / else if / else` chains (zero `switch`, `indirect_br=0` on all 4 showdown engines + `v10_slice_io` under `-fno-jump-tables -fno-stack-protector -mgeneral-regs-only`); `seed build --lib <out.a>` archives non-static `seed_abi_<fn>` wrappers.
    - **3-Region WASM 1.0 ABI**: 4-page (`256 KiB`) memory (`[0x00000..0x30000)` Slice buffers, `[0x30000..0x3C000)` Arena stack `$sp`, `[0x3C000..0x40000)` value-struct ring `$rp`), scalar modules stay 0-global `pages=1/4`; `auditor wasm --ring0 --no-path-leaks --strict` passes (`files=5 ok=true violations=0 imp=0 pages=4/4`, `v10_wasm_arena_struct=2,070 B`, `lz4_seed=4,195 B`, `mp4_h264_seed=5,713 B`, `zlib_inflate_seed=9,433 B`, `png_seed=11,802 B`) + 10/10 scalar & all 5 live Bun smoke tests pass.
    - **Lean 4 v1.0 Projection**: `seed emit-lean` supports `step ... where`, `Slice`/`Arena`, and all 4 batch slice opcodes (`10/10` stress sweep + `v10_lean_proj.lean` `3,058 B`, `pure_init=true`, `0` violations).
    - **11 MCP Tools**: `seed mcp` (`serverInfo.version = "1.0.0"`) adds `seed_test`, `seed_fix`, `seed_vcs_put`, `seed_vcs_merge` (zero heap, zero shell; `ALL_MCP_ASSERTIONS_OK (11 tools)`).
  - **v0.2–v0.8 Foundations**: `step(MAX [, limit]) i [where cond]`, iterative `SEED_OP_BLOCK` unroll (`E0602`), `Slice<T>`/`Arena<N>` (`E0304`/`E0601`), `seed phase` (`E0413`), top-level `provide "path.seed"`, exhaustive `match` (`E0201`/`E0208`), `fmt`/`test`/`run`/`pkg`, `emit-wgsl`, `mdl`, `audit-lean` (`E0801..E0803`), `seed vcs` zero-text `SDAT`/`SDNS`/`SDOP`/`SDTB`/`SDMF`, `Scaled` (`E0205`), `Fin<N>` (`E0302`), signed `>>` ban (`E0303`), `Superpos` fusion.
- [`std/`](std/) — Ring-0 standard library (domain-named `std/core/`: `math.seed`, `crypto.seed`, `transform.seed`, `logic.seed`, `spatial.seed`; plus `math_ring0.seed`, `superpos.seed`, `pod.seed`, `seed_ring0_stdlib.h`, `jet2.seed`, `searu.seed`, `lifting_fwht.seed`, `info_unitary.seed`, `sound_epistemic.seed`, `bloom_spatial.seed`).
- [`apps/`](apps/) — Standalone multi-module dogfood apps (`apps/ledger_engine/`, `apps/sdag_decoder_seed/sdag_verify.seed`, `apps/stream_codec/codec.seed`).
- [`poc/`](poc/) — Verification proofs of concept (`riemann_siegel.seed` certifying first **10,000** critical-line zeros, `unified_sdag_codec.seed`, `luna1849_ledger.seed`, `gpu_warp_safe.wgsl`).
- [`selfhost/`](selfhost/) — 3-stage self-hosting fixed point (Stage 3 SHA-256 === Stage 4 SHA-256: `2911197abf3ad8aa4bd16acf2381506f2dd9a039bf4ea20ccc46b6c1dd76b847`) + `sdag_codec.seed` (`SDAG_PARITY_PASS files=14 checks=140`, `build/seed_dogfood` bit-exact `.sdgc` SHA-256 parity).
- [`bench/SHOWDOWN_REPORT.md`](bench/SHOWDOWN_REPORT.md) — **v1.0 Showdown** (vs. C/Rust/Node `fflate`/Bun `fflate`/`pypng`):
  - `lz4_seed`: **`456.54 MB/s`** compress / **`725.90 MB/s`** decompress (`2.09×` / `2.10×` vs. v0.8, `371.2×` / `7.87×` vs. v0.7; `xxh32=0x008557DD`, `fnv=0x3033F522A1F7572C`).
  - `zlib_inflate_seed`: **`413.36 MB/s`** mixed / **`1,085.07 MB/s`** struct (`2.61×` / `2.74×` vs. v0.8; `1.96×` / `3.46×` faster than Node `fflate`, `5.32×` / `10.04×` faster than Bun `fflate`; `interop_streams=10/10`).
  - `mp4_h264_seed`: **`0.21 µs/op`** (`boxes=20`, `1920×1080`).
  - `png_seed`: **`142.76 MB/s`** (`16.4×` faster than `pypng`; `fnv=0x9BF495BE4DD05925`).
  - All 4 engines pass `--ring0-strict` ASM (`indirect_br=0`, `fp_simd=0`, `div=0`, `undef=0`, `path_leaks=0`, `ok=true`) and NSW `findings=0`.
- [`bench/REPORT.md`](bench/REPORT.md), [`bench/AGENT_AB_REPORT.md`](bench/AGENT_AB_REPORT.md), [`bench/VCS_CONCURRENCY_REPORT.md`](bench/VCS_CONCURRENCY_REPORT.md).

## Quickstart & Install

```sh
make all test verify verify-v02 verify-v05 verify-v06 verify-v07 verify-v08 verify-v10 verify-v20 poc selfhost selfhost-sdag
make install PREFIX=/usr/local
```

Daily CLI commands:

```sh
seed check --agent std/core/math.seed
seed test std/core/math.seed
seed run apps/ledger_engine/main.seed
seed fmt --check std/core/math.seed
seed pkg check --dir apps/ledger_engine
seed mcp
seed fix --safe tests/valid/needs_autofix.seed -o build/fixed.seed
seed catalog --compact std/core/transform.seed
seed build tests/valid/v10_slice_io.seed -o build/v10_slice_io.h --with-pod --ring0-strict --lib build/v10_lib.a
seed emit-lean tests/valid/v10_lean_proj.seed -o build/v10_lean_proj.lean
seed emit-wasm tests/valid/v10_wasm_arena_struct.seed -o build/v10_wasm_arena_struct.wasm
seed emit-wgsl std/core/spatial.seed -o build/core_spatial.wgsl
seed lens to-sdag std/jet2.seed -o build/jet2.sdgc --col --with-decls
seed lens to-seed build/jet2.sdgc -o build/jet2_rt.seed
seed vcs init && seed vcs put patch.seed --agent dev --change c1 --no-head
seed vcs merge ch_a ch_b --resolve=mdl --strict
seed mdl std/info_unitary.seed std/lifting_fwht.seed
seed phase selfhost/sdag_codec.seed
seed audit-lean spec/SeedCalculus.lean --strict
```

## License

Released under the [MIT License](LICENSE).
