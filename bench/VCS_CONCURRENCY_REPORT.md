# Seed v0.4 `SDAG-V` 4-Agent Concurrent `put` Swarm Report

> Four fresh, isolated subagents (`agent_alpha`, `agent_beta`, `agent_gamma`, `agent_delta`) executed simultaneously against **one shared repository** (`bench/vcs_swarm/.seed`) and **one `namespace`** (`swarm_math`) using **single-declaration `seed vcs put`** patches — **zero `git worktree`**, **zero lock files**, **zero staging area**, and **zero raw `.seed` text stored in `.sdat` atoms**.

## 1. Concurrent Write Phase (All 4 Subagents in Parallel, `seed vcs put`)

Base `swarm_math.seed`: **`253 B`** (`44 words`; merged `exported_merged.seed`: **`499 B`**). Each worker wrote only its single modified declaration without copying `SwarmCell64` or sibling functions:

| Worker | Change Overlay | Patch File Size | Operation | Atoms (`patched / total / new`) | Latency | Result |
| :--- | :--- | ---: | :--- | :--- | ---: | :--- |
| `agent_alpha` | `ch_alpha` | **`136 B`** | Add `clamp_range` | `1 / 4 / 1` | **`1.30 ms`** | `PUT op=03a27ef9191cdbf8` |
| `agent_beta` | `ch_beta` | **`77 B`** | Add `zipf_step` (`clz`) | `1 / 4 / 1` | **`2.30 ms`** | `PUT op=4f68d99608dda4ce` |
| `agent_gamma` | `ch_gamma` | **`135 B`** | `L0 COSMETIC` rename + comment `mix_val` | `1 / 3 / 0` | **`0.87 ms`** | `PUT op=316af87733d1e4dd` |
| `agent_gamma` | `ch_gamma_opt` | **`87 B`** | `L1 IMPL` lean `mix_val` (`x wrap+ 3`) | `1 / 3 / 1` | **`1.17 ms`** | `PUT op=1d2ce68e07460a22` |
| `agent_delta` | `ch_delta` | **`97 B`** | `L1 IMPL` heavier `mix_val` (`(x wrap+ 1) wrap+ 2`) | `1 / 3 / 1` | **`1.30 ms`** | `PUT op=05e713a086481172` |
| `agent_delta` | `ch_delta_bad` | **`129 B`** | Attempted `SwarmCell64` ABI change (`flags` → `extra`) | rejected | `< 1 ms` | **`E0701 SwarmCell64:0 Kan-Pin ABI violation`** |

> Note: An initial `patch_delta.seed` using `if x > 0` (`119 B`) was also cleanly rejected at `put` time with **`E0412 mix_val:15 Magic(k) budget exceeded`** (exit `2`), confirming strict effect-budget enforcement on incremental patches.

- **Patch Payload vs Full-File**: all 6 single-decl patches total **`661 B`** (`77–136 B` each, O(1) per edited function regardless of namespace size) — compared to copying the full file on every write (`snap` in v0.3).
- **Commit Absorption**: **`0`** — `refs/changes/` preserved all 6 distinct refs (`base ch_alpha ch_beta ch_delta ch_gamma ch_gamma_opt`).
- **Zero-Text Content-Addressed Deduplication**: **`9`** unique `.sdat` atoms (**`2,489 B`** total on disk), verified **100% `src_bytes == 0`** (pure compressed `SDGC` binary).

## 2. Semantic Merge & Resolution Phase

| Step | Command | Result | Latency |
| :--- | :--- | :--- | ---: |
| 1 | `diff HEAD ch_gamma` | **`DIFF_CLEAN (0 semantic changes)`** (`L0` cosmetic invariance) | `< 1 ms` |
| 2 | `merge ch_alpha ch_beta --strict` | `atoms=5 conflicts=0` (`ns=db6b2b5aec64a711`) | **`1.84 ms`** |
| 3 | `merge HEAD ch_gamma --strict` | `atoms=5 conflicts=0` (`ns=db6b2b5aec64a711` unchanged!) | **`0.94 ms`** |
| 4 | `merge ch_gamma_opt ch_delta` | `SUPERPOS mix_val {03e7c5784ce3a6de, 6137d7359dfc90a3} L1_IMPL` (exit `0`; `--strict` exit **`3`**) | **`1.52 ms`** |
| 5 | `merge ch_gamma_opt ch_delta --resolve=mdl` | **`MDL_PICK mix_val winner=03e7c5784ce3a6de magic=0 sdgc=150`** (`conflicts=0`) | **`0.81 ms`** |
| 6 | `merge <AB> HEAD --strict` | `atoms=5 conflicts=0` (`ns=0ea95059cbe95878`) | **`1.12 ms`** |

## 3. Lossless Git Projection & Ring-0 WASM Verification

- `seed vcs export-git bench/vcs_swarm/exported_merged.seed` → **`atoms=5 bytes=499`** ([`exported_merged.seed`](vcs_swarm/exported_merged.seed))
- `seed check --agent exported_merged.seed` → **`OK fns=4 types=1 abi=0xC499432EE55FAD74`**
- `auditor wasm build/swarm_merged.wasm --ring0 --no-path-leaks --strict` → **`size=163B imp=0 exp=5 pages=1/4 f=0 simd=0 ci=0 grow=0 leaks=0`**

## 4. Deterministic VCS Suite (`tests/test_vcs.sh` — 12/12 Scenarios)

All **12** scenarios pass (`VCS_ALL_12_SCENARIOS_PASS`), covering S1–S7 plus:
- **S8**: Bidirectional `SDGC <-> .seed` roundtrip (`std/jet2.seed`, `abi=0x3B55E42826A3CE19` identical) and `ZERO_TEXT_VERIFIED atoms=11 src_bytes=0`.
- **S9**: Single-function `seed vcs put` (`patched=1 total=6 new=1`) and `seed vcs rm` (`RM f_gamma`, `E0701` on Kan-Pinned `Ledger64`).
- **S10**: `SUPERPOS` wavefunction auto-collapse (`COLLAPSE helper winner=995fb541f080d6a1 eliminated=7ec7f38e7d81f8ab reason=E0205`, `conflicts=0`, `tombstones=1`).
- **S11**: Diamond dual-parent BFS LCA (`conflicts=0`, `1.02 ms`).
- **S12**: Multi-Namespace Root Manifest (`MANIFEST_SKIP` on L1 edit, `E0205` + `MANIFEST_FAIL` on L2 return break).
