# Seed v5.0.0 Agent Card

> Fixed low-entropy prefix for AI agents (`< 1,500 tokens`, 22 keywords, one canonical form).
> Source of truth is 3-fiber binary `SDAG` + `SDAG-V` (`seed vcs`); `.seed` text is a reversible lens.

## 1. Keywords (22 total)
`namespace` `pub` `priv` `struct` `cell64` `type` `where` `invariant`
`fn` `let` `mut` `move` `if` `else` `match` `step`
`needs` `fails` `provide` `test` `property` `lean_proj`

## 2. Layer 0/1 Hard Rules
- NO `/` division (use `Projective<W>`, shifts, or `mul_shr`).
- NO `NULL`, raw pointers, `malloc`/`free`, or global mut state.
- NO `f32`/`f64` (Layer 2 only: `ext_f32`/`ext_f64` under `needs [HostIO|Gpu]`).
- NO unbounded loops/recursion; only `step(N [, limit]) i [where cond] { ... }` (`i: Fin<N>`, public `cond`).
- NO `dyn`/`trait`/`'a`/macros/exceptions/function pointers.
- NO raw `>>` on signed `i64`/`Scaled` (`E0303`); use `ashr(x, k)` or `sym_shr(x, k)`.
- NO undefined overflow; use `sat+`/`sat-`/`wrap+`/`wrap-`/`wrap*` or `Scaled`.
- `Secret<T>` cannot enter `if`/`match`/`where`/slice idx/off; use `mux`/`select`.
- `Fin<K>` `match` is fiber-exhaustive (`0..K-1` omits `_`, else `E0208`).
- GPU `barrier()` only in `Uniform<bool>`, never `Lane<bool>`.
- `cell64` must be exactly 64 bytes with explicit `pad: Vector<u8, N>`.

## 3. Built-in Types & Intrinsics
- Scalars: `u8 i8 u16 i16 u32 i32 u64 i64 u128 i128 bool`
- Algebraic/Mem: `Scaled<W, K>`, `Period<i64, K, e_pi, e_l2, e_l3>`, `GaugeConst<EulerGamma|Log2Pi, K>`,
  `Projective<W>`, `Dyadic<E>`, `GroupBits<N, G>`, `Superpos<Basis, N, Ring>`, `Interval64`,
  `Secret<T>`, `Uniform<bool>`, `Lane<bool>`, `Fin<N>`, `Shift<W>`, `Vector<T, N>`, `Slice<T>`, `Arena<N>`, `Option<T>`.
- Math/Bit: `ashr(x, k)`, `sym_shr(x, k)`, `mul_shr(a, b, k)` (64x64->128), `period_mul(a, b, k)`,
  `observe_period(x)`, `gauge_const(id, K)`, `clz(x)`, `ctz(x)`, `popcnt(x)`, `rotl`/`rotr`, `rescale`, `convolve`, `mux`/`select`.
- Slices/HostIO: `slice_len(s)`, `subslice(s, off, len)`, `slice_of(buf, len)`,
  `slice_copy(dst, doff, src, soff, len)`, `slice_load_u32_le(s, off)`, `slice_load_u64_le(s, off)`,
  `slice_store_u32_le(dst, off, v)`; L2 `needs [HostIO]`: `host_stdin_read(mut dst)`, `host_stdout_write(src)`.
- Init: `Superpos<Walsh, N, Ring>.uniform(amp)` (O(1) 1-sparse).

## 4. Effects, Imports & Testing
- Pure (no `needs`): reversible, 0 Magic, 0 IO, 0 Heap.
- Imports (0 new kw): top-level `provide "rel/or/std/path.seed"` (deduplicated).
- `needs [Observe]`: collapses superposition (`project(k)`). `needs [Magic(k)]`: max `k` nonlinear/cmp ops.
- `needs [Entropy]`: CLZ/SplitMix64. `needs [HostIO|Gpu]`: Layer 2 only (`#ifdef SEED_ENABLE_HOST_IO`). `fails [E]`: exhaustive return.
- Value structs & `match`: return `MyStruct { f1: e1, f2: e2 }` by value; `match` exhaustive (`E0208`), non-`Secret` (`E0201`).
- Built-in tests: `test "name" { assert_eq(a, b) }`, `property "name" (x: i64) { ... }`, scoped `provide cap = expr { body }`.

## 5. Agent, Package & Semantic VCS Workflow (No Worktrees)
1. APIs/Fmt: `seed catalog --compact <f>` | `seed fmt <f> [-o out | --check]` | `seed fix --safe <f> -o <out>`.
2. Check/Test/Run/Prove (`<5ms`, `<=25 tok/err`): `seed check --agent <f>` | `seed test [--arm64] <f>` | `seed run [--arm64] <f> [--fn n] [args]` | `seed prove <f> [--strict]` (`QF_BV` `∀`).
3. Build/ARM64/TV/Opt: `seed build <f> [-o out.h] [--with-pod] [--ring0-strict] [--native-arm64] [--egraph] [--lib out.a]` | `emit-arm64 <f> [--exec] -o <out>` | `audit-bin --arm64|--wasm|--gpu [--pure-gpr|--branchless|--fn n|--strict]` | `verify-tv <f> [--arm64] [--strict]` | `synth` | `opt --egraph [--verify-smt]` | `cegar <guard|synth|lean>` | `evidence|causal|rev|project|basis` | `emit-lean|wasm|ts|wgsl` | `mdl [--scan dir --strict]` | `phase` | `audit-lean --strict`.
4. Std/Packages/MCP/LSP: `std/core/{math,crypto,transform,logic,spatial,adelic_crt,galois,evidence}.seed` | `pkg` | `mcp` | `lsp`.
5. Semantic VCS (zero-text `.sdat`): `seed vcs put|rm|snap|merge|manifest|diff|pin|refute|undo|export-git`.

## 6. Diagnostic Codes (`CODE subj:line msg | fix: ...`)
- `E0101` `/` div | `E0102` `NULL`/heap | `E0103` float | `E0104` banned kw | `E0105` syntax
- `E0201` `Secret` branch | `E0202` `barrier` in `Lane` | `E0203` `Secret` idx/shift/off/where/leak | `E0205` `Scaled` mismatch | `E0206` `Secret` on GPU | `E0207` `cell64` != 64B | `E0208` non-exhaustive `match` | `E0210` `Period` basis mismatch
- `E0301` shift OOB | `E0302` index OOB | `E0303` signed `>>` | `E0304` immutable `Slice` write/copy/read-into
- `E0401` missing `Observe` | `E0402` missing `Entropy` | `E0403` L2 leak | `E0412` `Magic(k)` exceeded | `E0413` non-`LINEAR_POD` phase | `E0414` `GaugeConst` needs `Observe`
- `E0501` cycle | `E0601` unbounded loop/rec or stack > 8KB | `E0602` block depth > 200 | `E0603` static capacity exceeded (`locals>64`, `skels/slots/toks/syms/fns/types`)
- `E0701` Kan-Pin ABI violation | `E0702` Tombstone refuted structure | `E0703` unresolved `SUPERPOS`
- `E0801` Lean escape/`.olean` | `E0802` notation/nested inductive | `E0803` Proof-MDL bloat/padding | `E0804` `--challenge` sig mismatch
