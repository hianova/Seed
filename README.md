<p align="center">
  <img src="assets/seed-icon.svg" alt="Seed Icon" width="112" height="112" />
</p>

<h1 align="center">Seed (v5.0.0)</h1>

**Seed** is a standalone, representation-erased, superposition-first, zero-heap, zero-float (Layer 0/1) **proof-carrying mathematical projection compiler** with a three-fiber binary SSOT (`SDAG`), **zero-clang Pure-GPR AArch64 backend & signed standalone `MH_EXECUTE` emitter (`emit-arm64 [--exec]`)**, **native binary self-verifier (`audit-bin`)**, **in-memory ARM64→Z3 `QF_BV` translation validator (`verify-tv --arm64`)**, **per-function α-MDL clone scanner (`mdl --scan`)**, **HoTT `Fin<K>` fiber-exhaustive `match` gate (`E0208`)**, **four-layer symbolic number tower** (`Adelic → Galois → Period → GaugeConst`), **native zero-heap CEGAR (`seed cegar`)**, **five meta pillars** (`evidence`, `causal`, `rev`, `project`, `basis`), **zero-clang SDAG interpreter**, **built-in semantic VCS (`SDAG-V` / `seed vcs`)**, **15-tool stdio JSON-RPC `mcp`**, **LSP 3.17**, and zero-`.olean` Pure-`Init` Lean 4 verification (**0 external `../nature` references**).

## Architecture

- [`spec/`](spec/) — Frozen specs (**22 reserved keywords**, unchanged since v0.1) and **7 standalone Pure-`Init` Lean 4 theory modules** (**243** theorems, `0 import / 0 sorry / 0 axiom / 0 .olean`, `0` violations):
  - [`spec/seed_grammar.ebnf`](spec/seed_grammar.ebnf) (`Seed v1.0.0`, LL(1)/PEG, constrained-decoding ready)
  - [`spec/agent_card.md`](spec/agent_card.md) (`5,145 B`, **`< 1,500 tokens`** fixed KV-cache prefix, 22 keywords)
  - [`spec/sdag_format.md`](spec/sdag_format.md) (`SDGR` / `SDGC` three-fiber DAG, `16 B` `seed_skel_node_t`)
  - [`spec/v1_api_freeze.md`](spec/v1_api_freeze.md) — Frozen Seed v1.0.0 API/ABI contracts + additive extensions
  - [`spec/SeedCalculus.lean`](spec/SeedCalculus.lean) (**60** theorems), [`spec/SeedDecoherence.lean`](spec/SeedDecoherence.lean) (**19** theorems), [`spec/SeedEvidence.lean`](spec/SeedEvidence.lean) (**81** theorems), [`spec/SeedCausal.lean`](spec/SeedCausal.lean) (**17** theorems), [`spec/SeedReversible.lean`](spec/SeedReversible.lean) (**14** theorems), [`spec/SeedEquivSSOT.lean`](spec/SeedEquivSSOT.lean) (**40** theorems), [`spec/SeedBasisLift.lean`](spec/SeedBasisLift.lean) (**12** theorems).
- [`compiler/`](compiler/) — Zero-heap Pure-C17 compiler (**27 `.c` + 1 `.h`**, **`35,555` lines**, **`488` functions**, **`0` NSW findings**, **`0` host path leaks**, **`0` cross-file α-MDL clones**, `0 .olean`):
  - **v5.0.0 Zero-Clang Native ARM64 & Full Decoupling**:
    - **`seed emit-arm64` ([`seed_emit_arm64.c`](compiler/seed_emit_arm64.c))**: hand-assembles Pure-GPR AArch64 directly into (a) relocatable Mach-O `.o` (`LD64_OK` linked with Apple `ld64`), (b) Apple Silicon `MAP_JIT` in-process test/run (`seed test --arm64` / `seed run --arm64`), and (c) standalone macOS ARM64 `MH_EXECUTE` (`--exec`, `16,694 B`, embedded FIPS 180-4 SHA-256 `LC_CODE_SIGNATURE`, Darwin `svc #0x80` `read`/`write`/`exit`, verified by `codesign --verify --verbose`: `valid on disk`, `satisfies its Designated Requirement`, `printf 'seed_v5_arm64' | ./build/v50_standalone_exec` → `SEED_V5_ARM64`, `rc=13`).
    - **`seed audit-bin` ([`seed_audit_bin.c`](compiler/seed_audit_bin.c))**: zero-`objdump`, zero-`nm` self-verifier for `--arm64` (`--pure-gpr`, `--zero-undef`, `--no-path-leaks`, `--branchless`, `--fn <name>`), `--wasm` (`--ring0`, `--no-path-leaks`), and `--gpu` (`WarpDRF`). All 12/12 core modules pass `pure-gpr --zero-undef --no-path-leaks --strict`; `logic`, `spatial`, `evidence`, `adelic_crt`, and crypto leaves `gl_add..gl_mul`, `secret_gate`, `ascon_round_x0` pass `--branchless` (`cond_br=0`).
    - **Native ARM64→Z3 `QF_BV` TV ([`seed_smt.c`](compiler/seed_smt.c))**: in-memory Mach-O `.o` parser & lifter proving `SDAG == ARM64` with zero `clang`/`auditor` shell-out (`logic` `14/14`, `v21_syntax_and_sat` `5/5`, `sound_epistemic` `23/26`, `crypto` `12/15`, `spatial` `12/15`, `bloom_spatial` `12/15`, `refuted=0` across all modules).
    - **Per-Function α-MDL Scanner ([`seed_mdl.c`](compiler/seed_mdl.c))**: resets α-IDs per function, computes max(α, raw) 4-shingle MinHash similarity, and indexes `.c`/`.h` vs `.seed` LOC (`clones=0` on `compiler/` after consolidating `seed_project.c`→`seed_egraph.c`, `seed_basis.c`→`seed_cegar.c`, `seed_fn_ret_struct_idx`, and `seed_mcp.c`→`seed_mdl.c`/`seed_audit_lean.c`).
    - **HoTT `Fin<K>` Fiber Exhaustiveness ([`seed_air.c`](compiler/seed_air.c))**: dependent fiber projection over `Fin<K>` omits `_` when all `0..K-1` are covered and rejects gaps/out-of-range arms with `E0208` (no new runtime `enum`/`Result`/`Object` types).
    - **Full Decoupling & External Read-Only Cross-Check**: `grep -rn "\.\./nature" Makefile compiler/ tests/ tools/` returns `0` matches; `AUDITOR="" make verify-all` passes standalone. `seed mcp` exposes `15` zero-heap tools (`serverInfo.version = "5.0.0"`). Read-only `Auditor v4.7.0` cross-checks confirm `bug --check-nsw`: `findings=0`, `asm --no-path-leaks build/obj/*.o`: `path_leaks=0 ok=true`, `asm --pure-gpr --zero-undef --no-path-leaks build/v50_{crypto,logic,evidence,math}.o`: `ok=true`, and `refine --obj --target arm64 --asm --branchless-asm --strict`: `10/10` functions `EQUIVALENT (PROVED)`.
  - **v4.0.0 Five Meta Pillars (Beyond Classical Scaffolding)**:
    - **`seed evidence` ([`seed_evidence.c`](compiler/seed_evidence.c), [`std/core/evidence.seed`](std/core/evidence.seed))**: Belnap-Dunn `B4` bilattice (`{T, F, BOT, TOP}`) fusing interpreter, QF_BV SMT, E-Graph TV, and WASM TV verdicts without collapsing unknowns or conflicts into 1-bit `Bool`.
    - **`seed causal` ([`seed_causal.c`](compiler/seed_causal.c))**: clockless intra-function SDAG causal poset, light-cone depth, exact Dilworth antichain `max_width`, commutable pair count, `Observe`/`HostIO` barrier serialization, and Graphviz `--dot` wavefront export.
    - **`seed rev` ([`seed_rev.c`](compiler/seed_rev.c))**: bidirectional adjoint compiler checking pure bijectivity (1-scalar ARX/affine/XOR/rotate/neg/bnot and 2-scalar Feistel), rejecting lossy/impure ops (`E0501`/`E0502`), synthesizing `<fn>_inv`, and universally proving roundtrip invertibility over all $2^{64}$ inputs.
    - **`seed project` (consolidated into [`seed_egraph.c`](compiler/seed_egraph.c))**: equivalence-class SSOT projecting genuinely distinct cost-optimal ASTs for `gpr`, `wasm`, `gpu`, and `arm64` from a single saturated E-Graph with Z3 equivalence proof (`orig == gpr == wasm == gpu`).
    - **`seed basis` (consolidated into [`seed_cegar.c`](compiler/seed_cegar.c))**: detects 1D axis-aligned `BASIS_OBSTRUCTION`, automatically lifts algebraic bases (parity, diff-eq, wrap-safe diagonal sum, bounded quadratic norm) with strict MDL drop, and proves universal soundness + anti-vacuity + Pure-`Init` Lean 4 certs.
  - **v3.1.0 Native Zero-Heap CEGAR Engine ([`seed_cegar.c`](compiler/seed_cegar.c))**: `seed cegar <guard|synth|lean>` connecting `seed_interp`, exact Z3 `(get-value ...)` scar extraction, 64-bit bitmask stump scoring (`viol_blocked → train_kept → MDL`), 17-point dyadic `synth` probe refinement, and Anti-Lobotomy `E0801..E0804` Lean gate (`15` MCP tools, `serverInfo.version = "3.1.0"`).
  - **v3.0.0 Four-Layer Symbolic Number Tower & Speed Overhaul**:
    - Layer 1 Adelic CRT ([`std/core/adelic_crt.seed`](std/core/adelic_crt.seed)), Layer 2 Galois integer rings ([`std/core/galois.seed`](std/core/galois.seed)), Layer 3 `Period` group cancellation (`E0210`, AIR-lowered to `NOP` on zero exponent), Layer 4 `GaugeConst` behind `needs [Observe]` (`E0414`), executable witness [`examples/decoherence_witness.seed`](examples/decoherence_witness.seed), and `--challenge` signature lock (`E0804`).
    - Zero-clang SDAG interpreter ([`seed_interp.c`](compiler/seed_interp.c), ~`9 ms` `seed test`), batched single-process Z3 `(push)/(pop)` + content-hash TV cache ([`seed_smt.c`](compiler/seed_smt.c)), incremental parallel `build/obj/*.o` `Makefile` (`make fast` `< 1 s`, `make verify-all` ~`80 s`), and 4-worker `fork()` [`tools/seed_diff_fuzz.c`](tools/seed_diff_fuzz.c).
  - **v2.2.0 Verification & Tooling**: universal `QF_BV` property prover (`seed prove`), built-in Translation Validation (`seed verify-tv --asm` across `SDAG == E-Graph == Raw WASM == -O2 ASM`), Lean 4 `struct`/`cell64` projection, zero-glue TypeScript SDK (`emit-ts --wasm-pages 1..16`), pure-C17 LSP 3.17 (`seed lsp`), and 1,200-program 4-backend differential fuzzer (`0` divergences).
  - **v2.0.0 Proof-Carrying Mathematical Projection** (0 new keywords, 16 B `seed_skel_node_t` unchanged, 0 heap):
    - **Pillar 1 — `seed synth` ([`seed_synth.c`](compiler/seed_synth.c))**: zero-float 256-bit dyadic ($Q_{96}$) affine error + overflow solver mapping declarative `.smath` specs ([`examples/riemann/riemann_synth.smath`](examples/riemann/riemann_synth.smath)) to Ring-0 `.seed` Horner/shift kernels and Pure-`Init` Lean 4 error/overflow certs (`by omega`). **PoC-3** auto-synthesizes all 4 Riemann-Siegel kernels (`C0`, `atanh`, `cos`, `sin` + auto-scale `Q36` `exp`), passes `auditor asm --ring0-gate` (`1,784 insns`, `max_stack=176 B`, `fp_simd=0`, `div=0`, `indirect_br=0`, `ok=true`), `build/riemann_synth_cert.lean` (`theorems=10`, `3,486 B`, `violations=0`), and certifies **`10,000 / 10,000`** zeros (`DIFF=1`, `0 missed, 0 spurious`).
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
- [`std/`](std/) — Slimmed Ring-0 standard library: pure domain-named [`std/core/`](std/core/) (`math.seed`, `crypto.seed`, `transform.seed`, `logic.seed`, `spatial.seed`, `adelic_crt.seed`, `galois.seed`, `evidence.seed`) plus [`std/seed_ring0_stdlib.h`](std/seed_ring0_stdlib.h).
- [`apps/`](apps/) — Standalone multi-module dogfood apps (`apps/ledger_engine/`, `apps/sdag_decoder_seed/sdag_verify.seed`, `apps/stream_codec/codec.seed`).
- [`examples/`](examples/) — Standalone executable examples: [`decoherence_witness.seed`](examples/decoherence_witness.seed) and [`riemann/`](examples/riemann/) (`riemann_siegel.seed`, `riemann_synth.smath`, `riemann_synth_bridge.seed`, `riemann_ring0.c`, `riemann_host.c`, `riemann_tables.h`; run with `make poc`).
- [`tests/legacy/`](tests/legacy/) — Historical v0.1–v0.5 regression modules (`math_ring0.seed`, `superpos.seed`, `pod.seed`, `jet2.seed`, `searu.seed`, `lifting_fwht.seed`, `info_unitary.seed`, `sound_epistemic.seed`, `bloom_spatial.seed`, `luna1849_ledger.seed`).
- [`selfhost/`](selfhost/) — Dogfooded binary SDAG codec [`sdag_codec.seed`](selfhost/sdag_codec.seed) (`SDAG_PARITY_PASS files=14 checks=140`, `build/seed_dogfood` bit-exact `.sdgc` SHA-256 parity via `make selfhost-sdag`) plus the minimal 3-stage bootstrap fixed-point harness [`seed_mini.seed`](selfhost/seed_mini.seed) (not the full 27-file compiler; Stage 3 SHA-256 === Stage 4 SHA-256: `2911197abf3ad8aa4bd16acf2381506f2dd9a039bf4ea20ccc46b6c1dd76b847`).
- [`bench/SHOWDOWN_REPORT.md`](bench/SHOWDOWN_REPORT.md) — **v1.0 Showdown** (vs. C/Rust/Node `fflate`/Bun `fflate`/`pypng`):
  - `lz4_seed`: **`456.54 MB/s`** compress / **`725.90 MB/s`** decompress (`2.09×` / `2.10×` vs. v0.8, `371.2×` / `7.87×` vs. v0.7; `xxh32=0x008557DD`, `fnv=0x3033F522A1F7572C`).
  - `zlib_inflate_seed`: **`413.36 MB/s`** mixed / **`1,085.07 MB/s`** struct (`2.61×` / `2.74×` vs. v0.8; `1.96×` / `3.46×` faster than Node `fflate`, `5.32×` / `10.04×` faster than Bun `fflate`; `interop_streams=10/10`).
  - `mp4_h264_seed`: **`0.21 µs/op`** (`boxes=20`, `1920×1080`).
  - `png_seed`: **`142.76 MB/s`** (`16.4×` faster than `pypng`; `fnv=0x9BF495BE4DD05925`).
  - All 4 engines pass `--ring0-strict` ASM (`indirect_br=0`, `fp_simd=0`, `div=0`, `undef=0`, `path_leaks=0`, `ok=true`) and NSW `findings=0`.
- [`bench/REPORT.md`](bench/REPORT.md), [`bench/AGENT_AB_REPORT.md`](bench/AGENT_AB_REPORT.md), [`bench/VCS_CONCURRENCY_REPORT.md`](bench/VCS_CONCURRENCY_REPORT.md).

## Quickstart & Install

```sh
make all           # builds build/seed only (zero extra PoC/example artifacts)
make fast          # inner loop (< 1s): adversarial + zero-clang tests + QF_BV proofs + CEGAR guard
make verify-all    # standalone parallel full suite (v0.1–v5.0 + selfhost + selfhost-sdag, 0 external Auditor)
make poc           # builds and runs examples/riemann verifier (10,000 critical-line zeros)
make fuzz          # 4-worker parallel 1,200-program 4-backend diff fuzz + 100 SMT TV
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
seed lens to-sdag tests/legacy/jet2.seed -o build/jet2.sdgc --col --with-decls
seed lens to-seed build/jet2.sdgc -o build/jet2_rt.seed
seed vcs init && seed vcs put patch.seed --agent dev --change c1 --no-head
seed vcs merge ch_a ch_b --resolve=mdl --strict
seed mdl tests/legacy/info_unitary.seed tests/legacy/lifting_fwht.seed
seed phase selfhost/sdag_codec.seed
seed audit-lean spec/SeedCalculus.lean --strict
```

## License

Released under the [MIT License](LICENSE).
