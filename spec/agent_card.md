# Seed v5.4.0 Agent Card (Core Profile)

> Fixed Core prefix (22 kw, canonical form). Truth: 3-fiber `SDAG`+`SDAG-V` (`seed vcs`); `.seed` is a reversible lens.
> Specialized algebraic/physics extensions: see `spec/agent_card_math.md`.

## 1. Keywords (22)
`namespace` `pub` `priv` `struct` `cell64` `type` `where` `invariant`
`fn` `let` `mut` `move` `if` `else` `match` `step`
`needs` `fails` `provide` `test` `property` `lean_proj`

## 2. Layer 0/1 Hard Rules
- NO `/` (use shifts, `mul_shr`, `Projective<W>`); NO `NULL`/raw ptr/`malloc`/`free`/global mut; NO `dyn`/`trait`/`'a`/macros/exceptions/fn-ptrs.
- NO `f32`/`f64` (L2 only: `ext_f32`/`ext_f64` under `needs [HostIO|Gpu]`).
- NO unbounded loops/rec: only `step(N[,lim]) i [where cond] {...}` (`i:Fin<N>`, public `cond`).
- NO raw `>>` on signed `i64`/`Scaled` (`E0303`): use `ashr`/`sym_shr`. NO UB overflow: `sat+`/`sat-`/`wrap+`/`wrap-`/`wrap*` or `Scaled`.
- `Secret<T>` banned in `if`/`match`/`where`/slice idx/off (`mux`/`select`); GPU `barrier()` only in `Uniform<bool>`, never `Lane<bool>`.
- `Fin<K>` `match` exhaustive (`0..K-1` omits `_`, else `E0208`); `cell64` exact 64B w/ explicit `pad: Vector<u8,N>`.

## 3. Core Types & Intrinsics
- Scalars: `u8 i8 u16 i16 u32 i32 u64 i64 u128 i128 bool`
- Core/Mem: `Scaled<W,K> Secret<T> Uniform<bool> Lane<bool> Fin<N> Shift<W> Vector<T,N> Slice<T> Arena<N> Option<T> R4`
- Math/Bit: `ashr` `sym_shr` `mul_shr(a,b,k)` `clz` `ctz` `popcnt` `rotl`/`rotr` `rescale` `mux`/`select` `r4_{pack,lane,add,xor,rotl,rotr,shuf,load,store}`
- Slice/HostIO: `slice_len` `subslice` `slice_of` `slice_copy` `slice_load_u32_le`/`u64_le` `slice_store_u32_le`/`u64_le` `pack_u64("<=8B")`; L2 `[HostIO]`: `host_stdin_read(mut dst)` `host_stdout_write(src)` `host_workspace()` (4MiB RW)

## 4. Core Effects, Imports & Testing
- Pure (no `needs`): reversible, 0 Magic/IO/Heap. Imports (0 kw): top-level `provide "path.seed"` (dedup).
- `needs [Observe]` collapse; `[Magic(k)]` <=k nonlinear/cmp; `[Entropy]` CLZ/SplitMix64; `[HostIO|Gpu]` L2 (`SEED_ENABLE_HOST_IO`); `fails [E]` exhaustive.
- `needs [Erase(k)]` <=k Landauer bits (`uncompute(anc)` proves 0; dirty `Arena<N>` drop=`8*N`b).
- `needs [Scale(L)]` bounded/mutual rec on `d:Fin<L>` (`1<=L<=16`, leaves<=65536, stack<=8KB), stratified.
- Value structs `S{f:e}`, exhaustive `match`, `test`/`property` blocks, scoped `provide cap=e{...}`.

## 5. Essential CLI & Semantic VCS (`seed <cmd>`)
1. `catalog --compact` | `fmt [-o|--check]` | `fix --safe -o` | `check --agent [--strict-bounds --bounds-report]` | `test|run [--arm64]` | `prove [--strict]` | `thermo [--prove]` | `holo [--stratify-out]`
2. `build [-o out.h --with-pod --ring0-strict --native-arm64 --egraph --lib out.a]` | `emit-arm64 [--exec --ring-vec] -o` | `audit-bin --arm64|--wasm|--gpu [--pure-gpr|--ring-vec|--branchless|--fn|--strict]` | `verify-tv [--arm64 --strict]` | `opt --egraph [--verify-smt]` | `emit-lean|wasm|ts|wgsl` | `mdl [--scan --strict]` | `audit-lean --strict`
3. Std/Tools/VCS: `std/core/{math,crypto,transform,logic,spatial}.seed` | `pkg|mcp|lsp` | `selfhost/seedc.seed` | `vcs put|rm|snap|merge|manifest|diff|pin|refute|undo|export-git`

## 6. Diagnostic Codes (`CODE subj:line msg | fix: ...`)
- `E0101` `/` div | `E0102` NULL/heap | `E0103` float | `E0104` banned kw | `E0105` syntax
- `E0201` Secret branch | `E0202` Lane barrier | `E0203` Secret idx/shift/off/where/leak | `E0205` Scaled mismatch | `E0206` Secret GPU | `E0207` cell64!=64B | `E0208` match non-exhaustive | `E0210` Period basis
- `E0301` shift OOB | `E0302` idx OOB | `E0303` signed `>>` | `E0304` immut Slice write/copy/read
- `E0401` no Observe | `E0402` no Entropy | `E0403` L2 leak | `E0412` Magic(k) | `E0413` non-LINEAR_POD | `E0414` GaugeConst Observe | `E0415` Erase(k) | `E0416` dirty uncompute
- `E0501` cycle | `E0601` unbounded loop/rec or stack>8KB | `E0602` depth>200 | `E0603` static cap | `E0604` unguarded Scale | `E0605` non-decreasing Scale | `E0606` Scale/Bekenstein
- `E0701` Kan-Pin ABI | `E0702` Tombstone | `E0703` unresolved SUPERPOS
- `E0801` Lean escape/.olean | `E0802` notation/nested ind | `E0803` Proof-MDL bloat | `E0804` --challenge sig
