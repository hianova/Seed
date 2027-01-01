# Seed v1.0.0 Frozen API & ABI Contracts

> Status: **FROZEN (Seed v1.0.0)** — all contracts verified against Stage 1 hardening results (`#24`, `#25`, `#26`, `#27`, `#29`).
> This document freezes the public language, standard library, CLI, C17 ABI, WASM 1.0 linear-memory ABI, Lean 4 projection, MCP tool surface, and diagnostic contracts for Seed v1.0.0.
> Source of truth remains the 3-fiber binary `SDAG` container ([`spec/sdag_format.md`](sdag_format.md)).

## 1. Frozen Language Surface (22 Reserved Keywords)

Total reserved keywords: **22** (strictly `< 25`, unchanged since v0.1):

```text
namespace  pub      priv     struct     cell64   type      where     invariant
fn         let      mut      move       if       else      match     step
needs      fails    provide  test       property lean_proj
```

Grammar specification: [`spec/seed_grammar.ebnf`](seed_grammar.ebnf) (LL(1)/PEG, unambiguous, constrained-decoding ready).
Internal `seed_op_t` count: **76** opcodes (fixed 16-byte `seed_skel_node_t`, unchanged).

Layer 0/1 structural prohibitions (non-representable or statically rejected):
- No `/` division operator (`E0101`).
- No `NULL`/`null`, raw pointers, `malloc`/`free`, or global mutable state (`E0102`).
- No `f32`/`f64` floats in Layer 0/1 (`E0103`; Layer 2 uses `ext_f32`/`ext_f64` under `needs [HostIO|Gpu]`).
- No unbounded loops/recursion (`E0601`); bounded iteration uses `step(N [, limit]) i [where cond] { ... }`.
- No `dyn`/`trait`/`'a` lifetimes/macros/exceptions/function pointers (`E0104`).
- No raw `>>` on signed `i64`/`Scaled` (`E0303`); use `ashr(x, k)` or `sym_shr(x, k)`.
- No undefined-overflow arithmetic; use `sat+`/`sat-`/`wrap+`/`wrap-`/`wrap*` or `Scaled<W, K>`.
- Stack frame `Arena<N>` total capped at `8,192 B` (`E0601`); block depth capped at `200` (`E0602`).

Static compiler capacity caps (overflows emit `E0603` via `seed_add_diag_once()` instead of truncating):

| Constant | Value |
| :--- | ---: |
| `SEED_MAX_SRC` | `262,144` bytes |
| `SEED_MAX_TOKS` | `32,768` |
| `SEED_MAX_SKEL` | `16,384` |
| `SEED_MAX_SLOTS` | `8,192` |
| `SEED_MAX_SYMS` | `65,536` bytes |
| `SEED_MAX_FNS` | `512` |
| `SEED_MAX_TYPES` | `256` |
| `SEED_MAX_FIELDS` | `32` |
| `SEED_MAX_PARAMS` | `16` |
| Locals per function | `64` |

### 1.1 v1.0 Batch Slice & Layer-2 HostIO Intrinsics
- `slice_copy(dst, dst_off, src, src_off, len) -> u64` (`SEED_OP_SLICE_COPY`; forward byte copy, clamped; `E0304` immutable `dst`, `E0203` `Secret` offsets/len).
- `slice_load_u32_le(src, off) -> u64` (`SEED_OP_SLICE_LOAD_U32`; single bounds check `off <= len && len - off >= 4`, `0` on OOB; `E0203` `Secret` `off`).
- `slice_load_u64_le(src, off) -> u64` (`SEED_OP_SLICE_LOAD_U64`; single bounds check `off <= len && len - off >= 8`, `0` on OOB; `E0203` `Secret` `off`).
- `slice_store_u32_le(dst, off, val) -> u64` (`SEED_OP_SLICE_STORE_U32`; single bounds check, returns `4` else `0`; `E0304` immutable `dst`, `E0203` `Secret` `off`).
- `host_stdin_read(mut dst: Slice<u8>) -> u64` (`SEED_OP_CALL`, `flags=1U`, `SEED_EFF_HOST_IO`; `E0403` outside `needs [HostIO]`, `E0304` immutable `dst`).
- `host_stdout_write(src: Slice<u8>) -> u64` (`SEED_OP_CALL`, `flags=1U`, `SEED_EFF_HOST_IO`; `E0403` outside `needs [HostIO]`).

## 2. Standard Library Public APIs (`std/core/*`)

All `std/core/*.seed` modules are pure Layer 0/1 Ring-0 libraries (except `spatial_cull_kernel`, which requires `needs [Gpu]`).

### 2.1 `std/core/math.seed` (`namespace std_core_math`)
- **Cell64**: `MotionState64 { pos, vel, acc, phase, min_pos, max_pos, epoch, flags }` (64 B).
- **Arithmetic**: `add_wrap`, `sub_wrap`, `mul_wrap`, `add_sat`, `sub_sat`, `abs_diff_u64`, `clamp_sym`, `odd_sym_round`, `midpoint_i64`.
- **Scaled & 2-Jet**: `rescale_q24_to_q36`, `rescale_q48_to_q36`, `mix_scaled_q24_q36`, `predict_pos_linear`, `predict_pos_quad`, `step_motion_state`.
- **Roots & Intervals**: `isqrt64`, `interval_contains_zero`, `interval_strict_sign_change`, `interval_pad_lo`, `interval_pad_hi`, `hysteresis_zone`.

### 2.2 `std/core/crypto.seed` (`namespace std_core_crypto`)
- **PRNG & CT helpers**: `splitmix64_next`, `masked_update`, `secret_gate`.
- **Goldilocks Field $F_p$ ($p = 2^{64} - 2^{32} + 1$)**: `gl_is_canonical`, `gl_add`, `gl_sub`, `gl_neg`, `gl_reduce128`, `gl_mul`.
- **Ascon-p[12] (NIST SP 800-232)**: `ascon_round_x0`, `ascon_round_x1`, `ascon_round_x2`, `ascon_round_x3`, `ascon_round_x4`, `ascon_p12`.

### 2.3 `std/core/transform.seed` (`namespace std_core_transform`)
- **Cell64**: `LiftState64 { s0, s1, s2, s3, p_q16, u_q16, epoch, flags }` (64 B).
- **Q16 3-Step Givens Lifting**: `lift3_fwd_x`, `lift3_fwd_y`, `lift3_inv_x`, `lift3_inv_y`, `lift3_roundtrip_x`.
- **Walsh FWHT**: `fwht_double_cancel`, `walsh_uniform_project` (`needs [Observe]`), `walsh_convolve`.
- **Algebraic Rings**: `gauss_mul_re`, `gauss_mul_im`, `gauss_norm2`, `eisen_mul_omega_a`, `eisen_mul_omega_b`, `eisen_norm2`.
- **Coding & Parity**: `parity_recover_2of3`, `coder_renorm_band`, `kt_count_delta_q16`.

### 2.4 `std/core/logic.seed` (`namespace std_core_logic`)
- **Belnap $B_4$**: `b4_k_join`, `b4_k_meet`, `b4_t_and`, `b4_t_or`, `b4_neg`, `b4_conflation`.
- **Discrete $\mathbb{Z}_4$ Cohomology**: `z4_coboundary_face`, `z4_gauge_shift`, `z4_holonomy_obstructed`.
- **Hohfeld $V_4$ & Hume Guard**: `hohfeld_correlative`, `hohfeld_negation`, `hohfeld_dual`, `hohfeld_has_freeze_conflict`, `hume_sort_allowed`.

### 2.5 `std/core/spatial.seed` (`namespace std_core_spatial`)
- **Cell64**: `SpatialObjCell64 { pos_x, pos_y, pos_z, vel_x, vel_y, vel_z, radius_mm, ground_flags }` (64 B).
- **Grounding ID (32-bit packed)**: `ground_id_pack`, `ground_id_domain`, `ground_id_slot`, `ground_id_part`, `ground_id_depth_q8`.
- **Swept Integer CCD**: `ccd_1d_colliding`, `ccd_1d_tunnel`, `ccd_1d_swept_hit`, `ccd_sphere_plane_hit`.
- **Visibility-DAG (32-node)**: `vis_dag_node_mask`, `vis_dag_pick_first`, `vis_dag_remaining_count`, `vis_dag_peel_ready`, `vis_dag_has_cycle_step`.
- **GPU Kernel**: `spatial_cull_kernel` (`needs [Gpu]` -> `seed emit-wgsl`).

## 3. CLI Flags & Commands

Banner: `Seed v1.0.0 (Batch Slice Ops, HostIO, --ring0-strict, --lib, E0603 Caps)`.

```text
seed check --agent <in.seed>
seed fix --safe <in.seed> [-o <out.seed>]
seed fmt <in.seed> [-o <out.seed> | --check]
seed test <in.seed>
seed run <in.seed> [--fn <name>] [int_args...]
seed catalog --compact <in.seed>
seed build <in.seed> [-o <out.h>] [--with-pod] [--ring0-strict] [--lib <out.a>]
seed emit-pod <in.seed> -o <out.mjs>
seed emit-lean <in.seed> -o <out.lean>
seed emit-wasm <in.seed> -o <out.wasm>
seed emit-wgsl <in.seed> -o <out.wgsl>
seed mdl <a.seed> [b.seed]
seed phase <in.seed> [--strict-phase] [--max-betti1 <N>]
seed audit-lean <in.lean> [--strict] [--max-bloat <N>]
seed pkg <init|add|check|tree|audit> [--dir <d>]
seed mcp
seed lens to-sdag <in.seed> -o <out.sdgr|out.sdgc> [--col] [--with-decls]
seed lens to-seed <in.sdag> -o <out.seed>
seed vcs <init|snap|put|rm|diff|merge|pin|refute|log|undo|export-git|manifest> [--repo <dir>]
```

- `--ring0-strict`: invokes `seed_emit_c17_ex(..., ring0_strict=true)` so `match` lowers exclusively to `if / else if / else` statement chains (zero `switch`).
- `--lib <out.a>`: derives `<out.h>` beside `<out.a>` if `-o` is omitted, emits non-static `seed_abi_<fn>` wrappers (skipping tests/properties, `Gpu`, and `HostIO` under `--ring0-strict`), compiles with `-std=c17 -O2 -Wall -Wextra` (plus `-fno-jump-tables -fno-stack-protector` when `--ring0-strict`), archives with `ar rcs <out.a>`, and deletes temporary `.c`/`.o` files.

## 4. C17 ABI (`seed_fn_*` / `seed_abi_*`)

- **Function definitions**: `static inline <ret> seed_fn_<name>(...)` in emitted headers.
- **Static archive wrappers (`--lib`)**: non-static `seed_abi_<fn>(...)` forwarding directly to `seed_fn_<fn>(...)`.
- **POD structs / `cell64`**: `seed_pod_<Name>` (compile-time 64 B assertion for `cell64`).
- **Slice views**: `seed_slice_u8_t`, `seed_slice_u32_t`, `seed_slice_u64_t`, `seed_slice_i64_t`.
- **Pure-GPR batch slice helpers** (NSW-clean, zero UB):
  - `static inline uint64_t seed_slice_copy_u8(seed_slice_u8_t dst, uint64_t dst_off, seed_slice_u8_t src, uint64_t src_off, uint64_t len)`
  - `static inline uint64_t seed_slice_load_u32_le(seed_slice_u8_t src, uint64_t off)`
  - `static inline uint64_t seed_slice_load_u64_le(seed_slice_u8_t src, uint64_t off)`
  - `static inline uint64_t seed_slice_store_u32_le(seed_slice_u8_t dst, uint64_t off, uint64_t val)`
- **HostIO guard**: `<stdio.h>`, `seed_fn_host_stdin_read`, `seed_fn_host_stdout_write`, and all `needs [HostIO]` function definitions are wrapped in `#ifdef SEED_ENABLE_HOST_IO` so Ring-0 headers never include `<stdio.h>`. `seed run` defines `-DSEED_ENABLE_HOST_IO` automatically when any function has `SEED_EFF_HOST_IO`.
- **Strict Ring-0 ASM gate**: compile with `-std=c17 -O2 -ffreestanding -fno-builtin -fno-jump-tables -fno-stack-protector -mgeneral-regs-only` (prevents Clang SIMD vectorization of `seed_slice_copy_u8` into `ldp q0,q1`). Verified `indirect_br=0`, `fp_simd=0`, `div=0`, `undef=0`, `path_leaks=0`, `ok=true` across `v10_slice_io` and all 4 showdown engines.

## 5. WASM 1.0 Linear-Memory ABI (3-Region Layout)

- **Pure-scalar modules**: 0 global section, `pages=1/4` (`64 KiB` min, `256 KiB` max), 0 imports.
- **Memory-using modules** (`ctx.need_slice || ctx.need_struct`): 4-page (`256 KiB`) linear memory partitioned into 3 disjoint regions:

| Region | Address Range | Allocator | Purpose |
| :--- | :--- | :--- | :--- |
| Slice buffers | `[0x00000 .. 0x30000)` (`192 KiB`) | Host-managed | Caller-supplied `Slice<T>` input/output buffers |
| Arena stack | `[0x30000 .. 0x3C000)` (`48 KiB`) | `mut i64` global 0 (`$sp`) | Function-local `Arena<N>` stack with prologue save / epilogue restore (non-aliasing nested calls) |
| Struct ring | `[0x3C000 .. 0x40000)` (`16 KiB`) | `mut i64` global 1 (`$rp`) | Value-struct / `cell64` return ring allocator (wraps on `ptr + asz > 0x40000`) |

- **Slice encoding**: packed `i64 = (ptr & 0xFFFFFFFF) | (len << 32)`.
- **Batch slice ops**: bounds-checked helpers for `SEED_OP_SLICE_COPY`, `SEED_OP_SLICE_LOAD_U32`, `SEED_OP_SLICE_LOAD_U64`, `SEED_OP_SLICE_STORE_U32`.
- **Value structs & control flow**: `SEED_OP_STRUCT_LIT` (stack-evaluated before `struct_alloc`, nested-safe with 2 hidden locals), `SEED_OP_FIELD_GET`, `SEED_OP_FIELD_SET`, `if (result i64)` for call/struct branches, and side-effecting `match` lowering.
- **Audit invariant**: `auditor wasm --ring0 --no-path-leaks --strict` reports `ok=true violations=0 imp=0 f=0 simd=0 ci=0 grow=0 leaks=0`.

## 6. Lean 4 Pure-`Init` Projection

- [`spec/SeedCalculus.lean`](SeedCalculus.lean) freezes **54** Pure-`Init` theorems/declarations (incl. v1.0 `slice_copy_len_le`, `slice_load_u32_bounded`, `arena_frame_disjoint`), `28,995 B`, `536 B/thm`, `0 .olean`.
- `seed emit-lean` supports `step(MAX [, limit]) i [where cond] { ... }`, `Slice<T>`, `Arena<N>`, and all 4 v1.0 batch slice opcodes (`slice_copy`, `slice_load_u32_le`, `slice_load_u64_le`, `slice_store_u32_le`).
- Mandatory verification gate: `lean -DwarningAsError=true`, `auditor lean --pure-init --no-olean --strict`, and `seed audit-lean --strict`.

## 7. MCP Tool Surface (11 Tools, Stdio JSON-RPC 2.0)

`serverInfo.version = "1.0.0"`. Zero heap, zero shell execution (`fork`+`pipe`+`dup2` with strict argument validation rejecting empty, leading `-`, control chars, and shell metacharacters):

| # | Tool | Role |
| ---: | :--- | :--- |
| 1 | `seed_check` | Fast static validation (`<= 25 tok/err`) |
| 2 | `seed_catalog` | Compact API catalog |
| 3 | `seed_mdl` | 3-fiber `SDGC` complexity, `kt_bits`, `alpha_ncd_q16`, `ΔMDL` |
| 4 | `seed_audit_lean` | Lean-Ring0 Jail (`E0801..E0803`) |
| 5 | `seed_fmt` | Canonical `SDGC <-> .seed` formatter |
| 6 | `seed_pkg_check` | `seed.manifest` + `E0403` Capability Firewall check |
| 7 | `seed_phase` | Phase transition metrics & `E0413` gate |
| 8 | `seed_test` | Runs `seed_test_cli_main` on validated `path` |
| 9 | `seed_fix` | Runs `seed_fix_safe_source` in-process on `path` or inline `source` |
| 10 | `seed_vcs_put` | Runs `seed vcs put` (`agent`, `change`, `--no-head`, `repo`) |
| 11 | `seed_vcs_merge` | Runs `seed vcs merge` (`resolve_mdl`, `strict`, `repo`) |

## 8. Diagnostic Codes (`E0101`..`E0803`)

Format: `CODE subj:line msg | fix: ...` (`<= 25` tokens/line in `seed check --agent`).

| Code | Meaning |
| :--- | :--- |
| `E0101` | `/` division operator forbidden |
| `E0102` | `NULL` / raw pointer / heap allocation forbidden |
| `E0103` | `f32`/`f64` float forbidden in Layer 0/1 |
| `E0104` | Banned keyword / construct |
| `E0105` | Syntax error |
| `E0201` | `Secret<T>` inside `if`/`match` branch |
| `E0202` | GPU `barrier()` inside `Lane<bool>` |
| `E0203` | `Secret<T>` index/shift/slice-off/`where`/leak |
| `E0205` | `Scaled<W, K>` exponent mismatch |
| `E0206` | `Secret<T>` on GPU target |
| `E0207` | `cell64` size != 64 bytes |
| `E0208` | Non-exhaustive `match` |
| `E0301` | Shift amount out of bounds |
| `E0302` | Array / `Fin<N>` index out of bounds |
| `E0303` | Raw `>>` on signed `i64`/`Scaled` |
| `E0304` | Write/copy/host-read-into immutable `Slice<T>` |
| `E0401` | Missing `Observe` effect |
| `E0402` | Missing `Entropy` effect |
| `E0403` | Layer 2 (`HostIO`/`Gpu`) capability leak |
| `E0412` | `Magic(k)` budget exceeded |
| `E0413` | Non-`LINEAR_POD` phase under `needs [Magic(0)]` |
| `E0501` | Dependency / call cycle |
| `E0601` | Unbounded loop/recursion or stack `Arena` > 8,192 B |
| `E0602` | Block depth > 200 |
| `E0603` | Static compiler capacity exceeded (`locals > 64`, `skels`/`slots`/`toks`/`syms`/`fns`/`types`) |

## v2.0.0 Additive Extensions (Zero Breaking Changes)

- **22 reserved keywords** and **16 B `seed_skel_node_t`** remain frozen.
- **New CLI subcommands**: `seed synth <spec.smath> -o <out.seed> [--lean-cert <cert.lean>]`, `seed opt <in.seed> -o <out.seed> [--egraph] [--fuel N] [--lean-cert <cert.lean>] [--stats]`, and optional `--egraph` flag on `seed build`.
- **New stdlib module**: `std/core/adelic_crt.seed` (`AdelicVal64` 64 B POD, 4 pairwise-coprime shift-reducible prime slices, ~124-bit carry-free ring ops, `needs [Observe]` Garner reconstruction, `needs [Gpu]` Mersenne lane kernel).
- **MCP Tool Surface**: expanded from `11` → **`13`** tools (`serverInfo.version = "2.0.0"`, adding `seed_synth` and `seed_opt`).
- **Formal Kernel**: `spec/SeedCalculus.lean` expanded from `54` → **`60`** Pure-`Init` declarations (`0 .olean`).
| `E0701` | Kan-Pin ABI violation |
| `E0702` | Tombstone refuted structure |
| `E0703` | Unresolved `SUPERPOS` candidate |
| `E0801` | Lean escape / sibling `.olean` |
| `E0802` | Lean notation / nested inductive |
| `E0803` | Proof-MDL bloat / padding anomaly |
