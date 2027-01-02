# Seed Three-Fiber Binary SSOT Format (`SDAG` v1)

> Grounded in `INFO/Info/ConditionalSheaf.lean`, `INFO/Info/ProofMDL.lean`, and `BLOOM/research/09_format_information_density.md` (`3C`: `BOBR` runtime + `BOBC` archive).

## 1. Dual-Form Container Layout

Seed stores programs as a content-addressed, alpha-invariant three-fiber DAG rather than flat text. Two wire forms encode the exact same semantics:

| Magic (LE u32) | ASCII | Role | Encoding |
| :--- | :--- | :--- | :--- |
| `0x52474453` | `"SDGR"` | `SDAG-R` (Runtime / Hot-Edit) | Fixed-size POD records; zero-parse direct load (`memcpy` / `mmap`) |
| `0x43474453` | `"SDGC"` | `SDAG-C` (Archive / Wire) | Columnar transposed fields + ZigZag LEB128 delta-varint |

### 1.1 Fixed 64-Byte Header (`SDGR` / `SDGC`, naturally aligned, zero implicit padding)

| Offset | Size | Field | Description |
| ---: | ---: | :--- | :--- |
| `0` | `4` | `magic` | `0x52474453` (`SDGR`) or `0x43474453` (`SDGC`) |
| `4` | `2` | `version` | `1` |
| `6` | `2` | `flags` | Bit 0: `FLAG_HAS_SYMTAB` (`0` in stripped Ring-0 builds) |
| `8` | `4` | `skel_count` | Number of `SdSkelNode` records (16 B each in `SDGR`) |
| `12` | `4` | `slot_count` | Number of `SdSlotRec` records (16 B each in `SDGR`) |
| `16` | `4` | `sym_bytes` | Byte length of `SymTable` fiber (`0` when stripped) |
| `20` | `4` | `fn_count` | Number of exported/defined functions |
| `24` | `8` | `skel_hash` | FNV-1a-64 over **only** `Skeleton` fiber (alpha-invariant) |
| `32` | `8` | `slot_hash` | FNV-1a-64 over **only** `Slot` fiber (constraint-invariant) |
| `40` | `8` | `pod_abi_hash` | FNV-1a-64 over exported POD layouts, contracts, and effect caps |
| `48` | `8` | `total_payload_bytes` | Exact byte length following the 64-byte header |
| `56` | `4` | `checksum_crc32` | IEEE CRC-32 of payload (`[64 .. 64 + total_payload_bytes)`) |
| `60` | `4` | `reserved` | Must be `0` |

## 2. Three Physically Separated Fibers

### Fiber 1 — `Skeleton` (`SdSkelNode`, 16 bytes/node in `SDGR`)
Pure structural topology with **De Bruijn indices** for bound variables (`op`, `flags`, `a`, `b`, `c`).
- Renaming identifiers, reformatting whitespace, or editing comments leaves `skel_hash` **bit-for-bit identical**.
- Duplicate subexpressions can be hash-consed into DAG nodes (reducing tree bloat).
- Opcodes cover `CONST`, `BVAR`, `FN_REF`, `ADD_WRAP`, `ADD_SAT`, `SUB_WRAP`, `SUB_SAT`, `MUL_WRAP`, `BAND`, `BOR`, `BXOR`, `SHL`, `SHR`, `CMP_LT`, `CMP_EQ`, `MUX`, `PROJ_LT`, `LIFT3_FWD`, `LIFT3_INV`, `FWHT_STEP`, `SUPERPOS_UNIFORM`, `SUPERPOS_PROJ`, `STEP_LOOP`, `IF_BRANCH`, `OBSERVE`, `ENTROPY`, `RET`, `LET`, `SEQ`.

### Fiber 2 — `Slot / Constraint` (`SdSlotRec`, 16 bytes/record in `SDGR`)
Algebraic metadata attached by index from `Skeleton`:
- `type_kind` (`u8`, `i8`, ..., `Scaled`, `Projective`, `Dyadic`, `GroupBits`, `Superpos`, `Secret`, `Uniform`, `Lane`, `Cell64`)
- `bit_width` (`8 | 16 | 32 | 64 | 128`)
- `scale_exp` (signed `i16` exponent `K` for `raw * 2^K`)
- `basis_ring` (packed `basis:4 | ring:4`)
- `magic_cap` (`u16`, declared `Magic(k)` ceiling)
- `effect_mask` (`u16`: `EFF_OBSERVE | EFF_MAGIC | EFF_ENTROPY | EFF_HOST_IO | EFF_GPU | EFF_SECRET`)
- `aux` (`u32`: `N` length, `cell64` byte offset, or `Fin<N>` bound)

### Fiber 3 — `SymTable` (Variable-length UTF-8 string pool, stripped in Ring-0 outputs)
Length-prefixed UTF-8 strings (`u16 len` + `len` bytes) used **exclusively** by the `.seed <-> SDAG` reversible lens and `seed catalog --compact`.
- **Path-leak guarantee**: `seed emit-c17` and `seed emit-wasm` physically never read `SymTable` into emitted code/data sections, ensuring zero `/Users/` or source-path leaks.

## 3. Content-Addressed Incremental Cut Invariant
Each function exposes a `pod_abi_hash` derived strictly from its exported parameter/return `Slot` records, `cell64` layouts, and `effect_mask`. Modifying a function body without changing its `pod_abi_hash` causes **zero invalidation** of callers and zero re-reads for AI agents.

## 4. `SDAG-C` Columnar Wire Encoding (`"SDGC"`)
To minimize `INF1` MDL, `SDAG-C` transposes all `SdSkelNode` and `SdSlotRec` fields into homogeneous byte/varint streams:
1. 64-byte header (`magic = "SDGC"`).
2. `Skeleton` columns: `op[]` (raw bytes), `flags[]` (raw bytes), `a[]`, `b[]`, `c[]` (ZigZag + LEB128 delta-varint).
3. `Slot` columns: `type_kind[]`, `bit_width[]`, `basis_ring[]`, `scale_exp[]`, `magic_cap[]`, `effect_mask[]`, `aux[]` (ZigZag + LEB128 delta-varint).
4. Optional `SymTable` bytes (omitted if `FLAG_HAS_SYMTAB == 0`).

Decoding `SDGC -> SDGR` is total, bounds-checked, zero-heap, zero-division, and verified bit-exact by SHA-256.

## v0.2 Extended Opcodes (16B `seed_skel_node_t` unchanged)
- `SEED_OP_ARG`: linked-list node for multi-arg calls & array literals (`a=expr`, `b=next`, `c=idx`)
- `SEED_OP_ASHR`: exact two's-complement arithmetic right shift (mandatory on signed `i64`/`Scaled`, `E0303`)
- `SEED_OP_SYM_SHR`: odd-symmetric nearest-integer right shift (`sym_shr(-x, k) == -sym_shr(x, k)`)
- `SEED_OP_MUL_SHR`: exact pure-GPR 64×64→128 multiply-then-shift (`Scaled` exponent tracking `E1+E2+k`)
- `SEED_OP_CLZ`: total leading-zero count (`0 -> 64`)
- `SEED_OP_RESCALE`: compile-time `Scaled<T, E1> -> Scaled<T, E2>` fold (`NOP` / `SHL` / `SYM_SHR`)
- `SEED_OP_CONVOLVE`: Walsh-basis convolution lowered directly to elementwise `wrap*`
- `SEED_OP_FIELD_SET` / `SEED_OP_INDEX_SET`: mutable `cell64` field & `Fin<N>`-bounded `Vector` writes

## v0.3 `SDAG-V` Built-in Semantic Version Control Formats
All multi-agent VCS objects are content-addressed using pure-C17 zero-heap SHA-256-128 (`atom_id`, `ns_hash`, `op_id`) and written atomically via `tmp.<pid>.<seq>` + `rename()`:
- **`SDAT` (`0x54414453`, 80B header + name + src slice)**: line-number-free, `SymTable`-free alpha-invariant function/type/cell64 atom; call nodes bind to callee contract `abi_hash` (no leaf-edit hash cascade).
- **`SDNS` (`0x534E4453`, 40B header + sorted `96B` entries)**: namespace map storing `atom_id`, `abi_hash`, `kan_pin`, `magic_used`, `sdgc_bytes`, and first-class superposition candidate `alt_atom_id`.
- **`SDOP` (`0x504F4453`, 160B fixed record)**: `jj`-style immutable operation log recording `(agent_id, change_id, parent0, parent1, ns_hash, receipt_mask, conflict_cnt, seq)`.
- **`SDTB` (`tombstones.sdtb`, 32B/entry)**: negative memory blocking refuted isomorphic structures (`(sym_hash, bad_skel_hash, fail_code)`) with `E0702`.

## v0.4 Zero-Text Binary SSOT & Root Manifest Extensions
- **`SEED_FLAG_DECLS` (bit 1 in `SDGC` header `flags`)**: preserves `Vector<T, N>` element type (`pad0`) and full declaration metadata so `seed lens to-sdag --col --with-decls` ↔ `seed lens to-seed` is a lossless bidirectional lens (`9/9` modules match exact `abi_hash`).
- **Zero-text `.sdat` atoms**: `src_bytes == 0` (at byte offset `60` of the 80B `seed_vcs_atom_hdr_t`); the payload stores only compressed binary `SDGC` (`sdgc_bytes > 0`) — zero raw `.seed` text persisted on disk.
- **Lock-free content-addressed Tombstones**: `store/tombstones/<sym16>_<skel16>.sdtb` (32B fixed record), eliminating shared-file write contention and written automatically whenever `SUPERPOS` wavefunction auto-collapse eliminates a failing candidate.
- **`SDMF` Multi-Namespace Root Manifest**: fixed 64B `seed_vcs_mf_ns_t` (`ns_name`, `ns_hash`, `op_id`, `abi_hash`) and 64B `seed_vcs_mf_link_t` (`caller_ns`, `callee_ns`, `pinned_abi`, `flags`, `reserved`). When a callee's `abi_hash` is unchanged (L0/L1 edits), `seed vcs manifest check` emits O(1) `MANIFEST_SKIP` without re-verifying callers.

## v0.5 `INFO × SOUND × BLOOM` Extensions & Lean-Ring0 Jail
- **5 New Pure-GPR Opcodes (16B `seed_skel_node_t` unchanged, 60 → 65 ops)**: `SEED_OP_ROTL`, `SEED_OP_ROTR`, `SEED_OP_CTZ`, `SEED_OP_POPCNT`, `SEED_OP_SELECT` (`a=cond, b=true, c=false`, lowered to branchless CT `seed_secret_mux_u64` / WASM `0x1B select` / WGSL `select(b, a, c != 0u)`).
- **`SEED_CMP_UNSIGNED` (`0x04` in `node.flags`)**: distinguishes unsigned `<, <=, >, >=` (e.g. Goldilocks $p = 2^{64} - 2^{32} + 1$) from signed comparisons across C17, Lean 4, and WASM 1.0 (`lt_u`/`gt_u`/`le_u`/`ge_u`).
- **`unfold_rank`**: minimal Kahn topological stratification depth computed over the acyclic call DAG (alongside `E0501` cycle checks in both `seed_air.c` and `seed vcs manifest check`).
- **`seed mdl <a.seed> [b.seed]` (`INFO`)**: zero-heap, zero-float 3-fiber `SDGC` complexity, Q8 `log2` Krichevsky–Trofimov `kt_bits`, α-invariant motif overlap (`alpha_ncd_q16`), and Joint `ΔMDL` factoring estimate.
- **`seed emit-wgsl <in.seed> -o <out.wgsl>` (`BLOOM`)**: zero-extension WebGPU Compute WGSL backend (`@compute @workgroup_size(64, 1, 1)`, `storage`/`uniform`/`workgroup`, `workgroupBarrier()`, `select()`).
- **`seed audit-lean <file.lean> --strict` (`SOUND`)**: Lean-Ring0 Jail blocking `E0801` (meta/kernel escape + sibling `.olean`), `E0802` (notation/instance shadowing + nested inductive), and `E0803` (Proof-MDL padding/bloat anomaly).

## v0.6 Standalone Ecosystem Extensions
- **4 New Opcodes (16B `seed_skel_node_t` unchanged, 65 → 69 ops)**:
  - `SEED_OP_MATCH` (`a=scrutinee, b=arm_list_head, c=line`): exhaustive pattern matching (`E0201` forbids `Secret<T>` scrutinee; `E0208` enforces `_` wildcard or full `bool` coverage).
  - `SEED_OP_MATCH_ARM` (`a=pat_val_or_wildcard_flag, b=body_expr, c=next_arm`; `flags & 1` marks wildcard `_`).
  - `SEED_OP_ASSERT_EQ` (`a=lhs, b=rhs, c=line`): built-in assertion lowered inside `seed_emit_c17_test_runner` for `test` and 64-vector `property` declarations.
  - `SEED_OP_PROVIDE_SCOPE` (`a=cap_sym, b=val_expr, c=body_expr`): scoped capability binding reusing existing keyword `provide`.
- **Top-Level Imports (`provide "path.seed"`)**: zero new keywords; `seed_unit_t` tracks `import_count` / `imports[16][96]`, resolved and deduplicated recursively by `seed_parse_file_with_imports` (searching importing file directory, then repo root) while preserving existing `types`/`fns` ABI hashing.
- **By-Value Struct Construction & Return**: `SEED_OP_STRUCT_LIT` lowers `MyStruct { f1: e1, f2: e2 }` to `(seed_pod_<Name>){ .f1 = ..., .f2 = ... }` with field type checking in `seed_air.c` and C17 return support (`seed_emit_wasm.c` / `seed_emit_lean.c` skip non-scalar struct-return & `test`/`property` functions to keep Ring-0 targets clean).
- **Standalone Tooling (`seed fmt|test|run|pkg|mcp`)**: canonical `SDGC <-> .seed` formatter (`fmt --check`), self-contained C17 test/property runner (`test`) and direct runner (`run`), `seed.manifest` package manager with pinned `abi_hash` + `E0403` Supply-Chain Capability Firewall (`pkg`), and zero-heap stdio JSON-RPC 2.0 MCP server (`mcp`).

## v0.7 Bounded Memory Views, Phase Gate & Self-Hosted SDAG Codec
- **Bounded Memory Views (0 new keywords, 16B `seed_skel_node_t` unchanged)**:
  - Types `SEED_TY_SLICE` (`Slice<T>` for `u8|u32|u64|i64`, fat `{ptr, len}` view) and `SEED_TY_ARENA` (`Arena<N>`, zero-init stack byte array capped by `E0601` at `8,192 B` total per function frame).
  - Opcodes `SEED_OP_SLICE_LEN` (`slice_len(s)`), `SEED_OP_SLICE_SUB` (`subslice(s, off, len)` clamped to valid bounds), `SEED_OP_SLICE_FROM` (`slice_of(buf, len)`).
  - Bounded runtime-limited loops `step(MAX, limit_expr) i { ... }` (`flags=1`, `slot_idx=lim_expr`), rejecting `Secret<T>` bounds (`E0203`) and immutable slice writes (`E0304`).
- **Compiler-Native Phase Transition Gate (`seed phase` & `seed_phase` MCP tool)**:
  - Each `seed_fn_decl_t` computes `(lin_ops, nl_ops, betti1, mu_q16, phase_class)` with zero division (`0=LINEAR_POD`, `1=TRANSITIONAL`, `2=NONLINEAR_NP`), enforcing `E0413` when `needs [Magic(0)]` crosses out of `LINEAR_POD`.
- **Self-Hosted SDAG Codec (`selfhost/sdag_codec.seed`)**:
  - Pure `.seed` ZigZag, LEB128, IEEE CRC-32, FNV-1a-64, LE int r/w, 64B `SdagHdr` `cell64` r/w/verify, and delta-`u32` encode/decode; linked into `build/seed_dogfood` via `-DSEED_USE_SEED_SDAG` with bit-exact `.sdgc` SHA-256 parity.

## v0.8 Bounded Early-Exit, Iterative Blocks & WASM `Slice`/`Arena`
- **Bounded Early-Exit `step(MAX [, limit]) i where <cond> { ... }` (0 new keywords, 16B `seed_skel_node_t` unchanged)**:
  - Reuses `where`: sets `SEED_OP_STEP.flags |= 2U` and wraps `b` in `SEED_OP_ARG(a=where_expr, b=body)`.
  - `seed_air.c` forbids `Secret<T>` inside `where_expr` (`E0203`); `seed_vcs.c` hashes `flags` when non-zero; `seed_lens.c` sets `no_struct_lit = true` during `where` parsing and restores `SEED_OP_BLOCK` arms verbatim in `emit_expr_seed`.
- **Iterative `SEED_OP_BLOCK` Unroll & `E0602`**:
  - `seed_lens.c`, `seed_air.c`, `seed_emit_c17.c`, `seed_emit_wasm.c`, `seed_emit_lean.c`, and `seed_emit_wgsl.c` iterate left-leaning `SEED_OP_BLOCK` chains (depth guard `48U -> 256U`), eliminating silent truncation; `seed_air.c` emits hard diagnostic `E0602` when block depth exceeds `200U`.
- **Side-Effecting `let` RHS & WASM Linear-Memory `Slice`/`Arena`**:
  - `seed_emit_c17.c` lowers side-effecting `match`/`if`/`block`/`provide` `let` RHS via `emit_assign_target_stmt_c` and emits `(void)` casts for `_`-prefixed vars/params.
  - `seed_emit_wasm.c` encodes `Slice<T>` as packed `i64 = (ptr & 0xFFFFFFFF) | (len << 32)` inside 4-page (256 KiB) linear memory (`arena` base `0x38000`) with 4 private helpers (`subslice`, `slice_get`, `slice_set`, `arena_zero`), preserving `min=1, max=4` for scalar modules.

## v1.0 Release Hardening — Batch Slice Ops, HostIO, 3-Region WASM & Lean 4
- **4 New Batch Slice Opcodes (16B `seed_skel_node_t` unchanged, 72 → 76 ops; SDGC/SDGR lossless)**:
  - `SEED_OP_SLICE_COPY` (`a=dst, b=SEED_OP_ARG [dst_off, src, src_off, len], c=line`): bounds-clamped forward copy (`E0304` immutable `dst`, `E0203` `Secret` offset/len).
  - `SEED_OP_SLICE_LOAD_U32` (`a=src, b=off, c=line`): single bounds check (`off <= len && len - off >= 4`), returns `0` on OOB (`E0203` `Secret` `off`).
  - `SEED_OP_SLICE_LOAD_U64` (`a=src, b=off, c=line`): single bounds check (`off <= len && len - off >= 8`), returns `0` on OOB (`E0203` `Secret` `off`).
  - `SEED_OP_SLICE_STORE_U32` (`a=dst, b=off, c=val`): single bounds check, returns `4` else `0` (`E0304` immutable `dst`, `E0203` `Secret` `off`).
- **Layer-2 `HostIO` Builtins**: `host_stdin_read(mut dst: Slice<u8>) -> u64` and `host_stdout_write(src: Slice<u8>) -> u64` encoded as `SEED_OP_CALL` with `flags=1U` and `SEED_EFF_HOST_IO` (`E0403` outside `needs [HostIO]`, `E0304` on immutable `dst`). Guarded in C17 by `#ifdef SEED_ENABLE_HOST_IO`.
- **Raised Static Capacities & Hard `E0603` Gate**: `SEED_MAX_TOKS=32768`, `SEED_MAX_SKEL=16384`, `SEED_MAX_SLOTS=8192`, `SEED_MAX_SYMS=65536`, `SEED_MAX_FNS=512`, `SEED_MAX_TYPES=256`, `local_count <= 64`. Overflows emit hard diagnostic `E0603` via `seed_add_diag_once()` instead of truncating.
- **3-Region WASM 1.0 Linear-Memory ABI**: modules using `Slice`/`Arena`/structs emit 4 pages (256 KiB): `[0x00000..0x30000)` Slice buffers, `[0x30000..0x3C000)` mut `i64` global 0 (`$sp`) Arena stack (save/restore prologue/epilogue), `[0x3C000..0x40000)` mut `i64` global 1 (`$rp`) value-struct ring allocator (wraps on overflow). Pure-scalar modules keep 0 globals and `pages=1/4`.
- **C17 `--ring0-strict` & `--lib` + Lean 4 v1.0 + 11 MCP Tools**:
  - `seed_emit_c17_ex(..., ring0_strict)` lowers `match` to `if / else if / else` chains (zero `switch`, `indirect_br=0` under `-fno-jump-tables -fno-stack-protector -mgeneral-regs-only`).
  - `seed build --lib <out.a>` archives non-static `seed_abi_<fn>` wrappers (excluding tests, `Gpu`, and `HostIO` under `--ring0-strict`).
  - `seed_emit_lean.c` emits Pure-`Init` Lean 4 for `step ... where`, `Slice`/`Arena`, and all 4 batch slice opcodes (`spec/SeedCalculus.lean`: **54** theorems).
  - `seed mcp` exposes **11** zero-heap stdio JSON-RPC 2.0 tools (`serverInfo.version = "1.0.0"`).

## v2.0 Proof-Carrying Mathematical Projection Compiler
- **No new keywords (22 total), 16B `seed_skel_node_t` unchanged, 0 heap**.
- **`seed synth` (`compiler/seed_synth.c`)**: zero-float 256-bit dyadic ($Q_{96}$) affine error + overflow solver mapping declarative `.smath` specs (`cos`, `sin`, `atanh`, `ln1p`, `exp`, `rs_c0`, `poly`) to minimal-MDL Ring-0 `.seed` Horner/shift kernels and Pure-`Init` Lean 4 error/overflow certificates (`by omega`).
- **`seed opt --egraph` (`compiler/seed_egraph.c`)**: bounded zero-heap static E-Graph (`4096` nodes / `2048` classes) over pure SDAG subexpressions with joint `INFO × Phase` cost extraction (converting `mul_wrap(x, 2^k)` → `shl`, cancelling `fwht`, `lift3`, `rotl/rotr`, `xor`, `select`), `pod_abi_hash` invariance, and Pure-`Init` Lean 4 equivalence certificates.
- **Finite Adelic CRT (`std/core/adelic_crt.seed`)**: 4 pairwise-coprime shift-reducible prime slices (`p0=2^31-1`, `p1=2^31-19`, `p2=2^31-61`, `p3=2^31-69`, ~124-bit carry-free ring ops in `cell64 AdelicVal64`), `needs [Gpu]` Mersenne lane kernel, and `needs [Observe]` Garner reconstruction (0 runtime division).
- **`seed mcp`**: **13** zero-heap stdio JSON-RPC 2.0 tools (`serverInfo.version = "2.0.0"`, adding `seed_synth`, `seed_opt`).
- **`spec/SeedCalculus.lean`**: **60** Pure-`Init` declarations (`0 .olean`).

## v5.1 Landauer Erasure Accounting & Bounded Holographic Scale Recursion
- **0 new keywords (22 total), 16B `seed_skel_node_t` / `seed_slot_rec_t` unchanged, 0 heap**.
- **Effect bits**: `SEED_EFF_ERASE` (`1 << 6`, `needs [Erase(k)]`) and `SEED_EFF_SCALE` (`1 << 7`, `needs [Scale(L)]`).
- **Opcode**: `SEED_OP_UNCOMPUTE` (`a=anc_bvar_node, b=0, c=line; flags&1 = static-zero proved`), lowered to 0 runtime instructions in C17/ARM64/WASM/WGSL/Lean and runtime-asserted in `seed_interp.c`.
- **Backward-compatible `SDGC --with-decls` & `abi_hash`**: `fn->erase_cap` and `fn->scale_depth_max` are serialized and hashed **only** when their corresponding effect bit (`SEED_EFF_ERASE` / `SEED_EFF_SCALE`) is set, preserving bit-exact `.sdgc` SHA-256 parity across all v0.1–v5.0 modules.
- **Page–Wootters Stratification**: `seed_air_stratify_scale()` runs lazily before execution/codegen/SMT to lower `Scale(L)` functions into acyclic `f__s0 .. f__s{L-1}` plus a total `Fin<L>` dispatcher `f`, while `check`/`fmt`/`lens`/`vcs`/`mdl` retain the single compact source form.

## v5.2 Zero-C Self-Hosting Prerequisites & Fixed Point
- **0 new keywords (22 total), 16B `seed_skel_node_t` / `seed_slot_rec_t` unchanged, 0 heap**.
- **Raised Static Capacities**: `SEED_MAX_TOKS=65536`, `SEED_MAX_SKEL=32768`, `SEED_MAX_SLOTS=16384`, `SEED_MAX_FNS=1024`, `SEED_MAX_EDGES=2048`, `A64_MAX_INSNS=262144`, `A64_MAX_FN_INSNS=32768`, `A64_MAX_PATCHES=16384`, `g_ab_buf=2097152`.
- **New Intrinsics/Ops**: `SEED_OP_SLICE_STORE_U64` (`slice_store_u64_le`), compile-time `pack_u64("<=8B")` folding, and Layer-2 `host_workspace()` returning a 4 MiB RW `__DATA/__bss` `S_ZEROFILL` `mut Slice<u8>` (`SEED_EFF_HOST_IO`).
- **ARM64 ABI Upgrades**: `mut struct` caller-pointer aliasing (write-back parity), AAPCS64 `>8` register slot stack-arg passing, and 13-load-command `MH_EXECUTE` layout (`__PAGEZERO`, `__TEXT/__text`, 4 MiB `__DATA/__bss`, `__LINKEDIT`, FIPS 180-4 SHA-256 `LC_CODE_SIGNATURE`).
- **Mutual `Scale(L)` Stratification**: `seed_air_stratify_scale()` supports strictly-decreasing mutual peer recursion across same-`L` `Scale(L)` functions (`g(...) -> g__s{tk}(...)`).
- **Zero-C Bootstrap (`selfhost/seedc.seed`)**: pure Seed compiler (`76,369 B`, `118` fns, `0` clang/`ld`/`codesign`/`libc`/heap/float/div) achieving bit-exact `SHA-256(seedc_stage2) === SHA-256(seedc_stage3) = 134b345eeab76c5222455211d0b7cd18ec6b12cf7c235a4bec594d4762208345` (`99,254 B`, `23,662` audited insns) and compiling independent non-quine programs (`arith=305`, `upper=302`, `fnv=320` insns).
