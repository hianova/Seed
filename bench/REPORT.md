# Seed v0.7 Benchmark & Verification Report (`bench/REPORT.md`)

> All metrics below were measured directly on Apple Silicon (`arm64-apple-darwin27.4.0`), `clang 23.1.4`, `lean 4.37.1`, `auditor v4.7.0`, `bun 1.4.2`, zero `.olean` files, zero modifications to `../nature/` or `../game/`.

## 1. What Changed in v0.2

- **Exact Shift Discipline (`E0303`) & Compile-Time `Scaled<T, E>` Algebra (`E0205`)**:
  - Raw `>>` is now strictly banned on signed `i64` and `Scaled<i64, E>` (`E0303` → `ashr(x, k)` / `sym_shr(x, k)`).
  - `E0205` immediately caught **2 real scale bugs** on first compile: `std/jet2.seed:36` (`dt2` shifted by 17 instead of 16 + `0.5`) and `poc/riemann_siegel.seed:123` (untyped `inv6` literal inside `mul_shr`).
  - `Superpos` algebraic fusion lowered `fwht_double_cancel` to **2 insns** (`lsl; ret`), `superpos_uniform_proj` to **1 insn** (`ret`), and `walsh_convolve` to **2 insns** (`mul; ret`) — all proved `[IR+ASM]` on AArch64!
- **Pure `.seed` Ring-0 Engines & PoC-1 Migration**:
  - New engines: `std/jet2.seed` (**69 LOC**), `std/searu.seed` (**50 LOC**), `std/lifting_fwht.seed` (**48 LOC**).
  - `poc/riemann_siegel.seed` expanded from **38 → 134 LOC** (`rs_mid_q24` via `ashr`, `rs_mul_shr_gen`, `rs_iv_pad_lo/hi`, `rs_c0_horner_q48` with `step(11)` + `Vector<i64, 11>`, `rs_atanh_series_q48` with `step(12)` + `Vector<i64, 12>`, `rs_taylor_cos/sin_q48`, `rs_rot_cos/sin_q48`).
  - `poc/riemann_ring0.c` shrunk from **469 → 438 LOC** (duplicated Horner, `atanh`, Taylor, rotation, and `mul_shr` loops deleted; remaining C holds 256-bit `rs_udiv128_64` and outer Euler-Maclaurin/RS/Turing harness).
- **Empirical Agent A/B Benchmark**: see [`AGENT_AB_REPORT.md`](AGENT_AB_REPORT.md) (**6/6 PASS**, Seed produced **`3.54×` smaller code / `-71.7%` output tokens** and **`85` vs `109` ASM insns**, `0` vs `1` `cond_br`).

## 2. PoC-1 — Zero-Float Certified Riemann Critical-Line Zero Verifier

- `auditor bug --check-nsw --strict poc/riemann_ring0.c` → `functions=8 z3_refuted=2 findings=0`
- `auditor asm --ring0-gate --no-path-leaks --strict build/riemann_ring0.o` → `instructions=1758 max_stack=176 undef=0 path_leaks=0 fp_simd=0 div=0 indirect_br=0 ok=true`
- `./build/riemann_verifier 10000` → **`CERTIFIED_ZEROS=10000 / TARGET=10000`, `LAST_T=9877.796875000`, `THETA_OVER_PI_PLUS_1=9999`, `DIFF=1`, `EVALS=631540`, `TURING_CHECK=PASS (0 missed, 0 spurious, 100% on Re(s)=1/2)`**.

## 3. Direct WebAssembly 1.0 Emission (7/7 Modules) & Bun Runtime

All 7 modules passed `auditor wasm --ring0 --no-path-leaks --strict` (`imp=0 f=0 simd=0 ci=0 grow=0 leaks=0`) and executed cleanly in Bun (`tests/test_wasm_bun.mjs`):

| Module | Size | Exports | Status |
| :--- | ---: | ---: | :--- |
| `std_superpos.wasm` | `191 B` | 5 | PASS |
| `luna1849_ledger.wasm` | `196 B` | 5 | PASS (10,000-day conservation `sum === 0`) |
| `std_math.wasm` | `363 B` | 11 | PASS |
| `std_searu.wasm` | `451 B` | 6 | PASS (`splitmix64`, `clz` `zipf_jump`, `kan_mutate`) |
| `std_lifting_fwht.wasm` | `769 B` | 11 | PASS (`fwht` fusion, `rescale`, `lift3`) |
| `std_jet2.wasm` | `835 B` | 7 | PASS (`sym_shr`, `mul_shr`, `step(32)` `isqrt64`) |
| `riemann_siegel.wasm` | `1,067 B` | 15 | PASS (`ashr` midpoint, `sign_change`, `contains_zero`) |

## 4. Formal Verification (`0 .olean`) & Honest Auditor Notes

- `spec/SeedCalculus.lean`: **46 theorems**, Pure-`Init`, `0 .olean`, `lean -DwarningAsError=true`, `auditor lean --pure-init --no-olean --strict` = **`violations=0`**, and `seed audit-lean --strict` = **`AUDIT_LEAN_OK bytes=24686 bytes_per_thm=536 violations=0`**.
- Generated v0.2 Pure-`Init` Lean specs (`jet2`, `searu`, `lifting_fwht`, `riemann`): **4/4** `lean -DwarningAsError=true` & `auditor lean --pure-init --no-olean --strict` = **`violations=0`**.
- Generated v0.5 Pure-`Init` Lean specs (`info_unitary`, `sound_epistemic`, `bloom_spatial`): **3/3** `lean -DwarningAsError=true`, `auditor lean --strict`, & `seed audit-lean --strict` = **`violations=0`**.
- `auditor bug --check-nsw --strict compiler`: **`compiled=15 skipped=0 functions=206 z3_refuted=22 cached=206 findings=0`** (v0.6; `auditor scan -C . --bugs --strict`: **`Seed proved=7 violated=0 na=0 bugs=0`**).
- **`auditor refine --opt O2 --strict` Results**:
  - **AArch64 `[IR+ASM]` PROVED (`EQUIVALENT`)**: `exp_jet2_odd_sym_round` (11 insns), `exp_searu_splitmix64_next` (19 insns), `exp_searu_kan_mutate_word` (3 insns), `exp_searu_adapt_chaos_q8` (9 insns), `exp_fwht_double_cancel` (2 insns), `exp_superpos_uniform_proj` (1 insn), `exp_walsh_convolve` (2 insns), `exp_rescale_q24_to_q36` (2 insns), `exp_rescale_q48_to_q36` (6 insns), `exp_scaled_mix_q24_q36` (2 insns), `exp_rs_mid_q24` (5 insns, now `ashr`), `exp_rs_mask_turn56` (2 insns), `exp_rs_iv_pad_lo` (2 insns), `exp_rs_iv_pad_hi` (2 insns).
  - **IR (`-O2`) PROVED + Honest ARM Decoder Note**: Clang 23 AArch64 folds all tested branchless forms of `lo <= 0 && hi >= 0` into `ccmn`/`ccmp`, which `auditor refine v4.7.0`'s ARM decoder does not yet support. `exp_rs_contains_zero` proved **`EQUIVALENT (PROVED)` at `-O2` IR** AND **`EQUIVALENT (PROVED) [IR+ASM/x86_64, 11 insns]`**; `exp_rs_strict_sign_change` and `exp_jet2_clamp_sym` proved **`EQUIVALENT (PROVED)` at `-O2` IR**.
  - **Honest Z3 BV-Mul Note**: `exp_jet2_predict_j0` (full 64×64→128 32-bit partial-product `mul_shr` + conditional negation) hit Z3's bit-blasting timeout (`17.6 s`, `UNKNOWN`); verified functionally in both C17 and Bun WASM (`std_jet2.wasm`).
- **Adversarial Suite**: **15 / 15** blocked with exact `E0101..E0601` codes (including `14_scale_mismatch.seed` → `E0205` and `15_signed_lshr.seed` → `E0303`).
- **`spec/agent_card.md`**: **`4,194 B` / `607 words` / `55 lines` (`< 1,500 tokens`)**, **22 reserved keywords** (v0.6).

## 5. Seed v0.3 `SDAG-V` Semantic Version Control (`seed vcs`)

- **7/7 deterministic scenarios** ([`tests/test_vcs.sh`](../tests/test_vcs.sh)): `VCS_ALL_7_SCENARIOS_PASS` — disjoint merge (`1.41 ms`), `L0 COSMETIC` invariance (`DIFF_CLEAN`, `0.69 ms`), silent cross-agent `E0205` conflict aborted at merge gate, Kan-Pin `E0701`, Tombstone `E0702` across alpha-renamed isomorphic code, `SUPERPOS` (`--strict` exit `3`) → `--resolve=mdl` → O(1) `undo`, and `export-git` + `auditor wasm` roundtrip.
- **v0.3 4-agent concurrent `snap` swarm**: zero worktrees, zero locks, `0.72–1.63 ms` snaps, `0.71–2.55 ms` merges, `0` commit absorption, `8` deduplicated `.sdat` atoms, `swarm_merged.wasm` (`171 B`).

## 6. Seed v0.4 Direction A Refinement

- **Bidirectional `SDGC <-> .seed` lens** (`SEED_FLAG_DECLS`): `9/9` modules roundtripped `to-sdag --col --with-decls` → `to-seed` → `seed check --agent` with identical `abi_hash`.
- **Zero-text binary `.sdat` atoms**: `src_bytes == 0` verified across all atoms in both `test_vcs.sh` (S8: `11` atoms) and the 4-agent swarm (`9` atoms, `2,489 B` total on disk).
- **12/12 deterministic VCS scenarios** ([`tests/test_vcs.sh`](../tests/test_vcs.sh)): `VCS_ALL_12_SCENARIOS_PASS` — adds S8 (`SDGC <-> .seed` + `src_bytes=0`), S9 (`put`/`rm` + `E0701` on pinned `Ledger64`), S10 (`SUPERPOS` wavefunction auto-collapse `reason=E0205`, `conflicts=0`, `tombstones=1`), S11 (diamond dual-parent BFS LCA, `conflicts=0`, `1.02 ms`), and S12 (`SDMF` Multi-Namespace Root Manifest: `MANIFEST_SKIP` on L1, `E0205` + `MANIFEST_FAIL` on L2).
- **Live 4-agent concurrent `seed vcs put` swarm** ([`VCS_CONCURRENCY_REPORT.md`](VCS_CONCURRENCY_REPORT.md)): single-decl patches `77–136 B` each (`661 B` total for 6 patches vs `253 B` base / `499 B` merged), `0.87–2.30 ms` writes, `0.81–1.84 ms` merges, `0` commit absorption, `export-git` `499 B` → `swarm_merged.wasm` (`163 B`, `imp=0 exp=5 pages=1/4 f=0 simd=0 ci=0 grow=0 leaks=0`).
- **`spec/SeedCalculus.lean`**: expanded 32 → **34** Pure-`Init` theorems (`vcs_superpos_collapse_sound`, `vcs_manifest_abi_skip`), `violations=0`, `0 .olean`.

## 7. Seed v0.5 `INFO × SOUND × BLOOM` Expansion & Lean-Ring0 Jail (`seed audit-lean`)

- **3 New Pure `.seed` Ring-0 Stdlibs**:
  - `std/info_unitary.seed` (**14 fns**, `abi=0xD47D744D2236F09D`, `sdgc=3266`, `kt_bits=651`): Q16 3-step Givens lifting (`orth_lift_roundtrip_x`), `Z[i]`, `Z[ω]` ($\omega^3=1$), `AME(4,6)` parity recovery, `E1/E2/E3` renorm band.
  - `std/sound_epistemic.seed` (**26 fns**, `abi=0xBDE9A2E17C209739`, `sdgc=8733`, `kt_bits=2388`): Belnap $B_4$, Hume firewall, Hohfeld $V_4$, $\mathbb{Z}_4$ $H^1$ holonomy, Goldilocks $F_p$ (`gl_is_canonical`, `gl_add`, `gl_sub`, `gl_neg`, `gl_reduce128`, `gl_mul`), and NIST SP 800-232 12-round `ascon_p12` (subsuming `SOUND` `.icc` with zero new keywords!).
  - `std/bloom_spatial.seed` (**15 fns**, `abi=0xA36D3A087113E880`, `sdgc=3201`, `kt_bits=659`): `BloomObjCell64`, 32-bit Grounding ID, swept integer CCD, 32-node Visibility-DAG (`ctz`/`popcnt`), and Layer-2 GPU kernel `bloom_walsh_cull_kernel`.
- **Enhanced Static Security Gates**: `E0203` caught **2 real secret return leaks** in pre-existing files (`tests/valid/core_kernel.seed:25` `secret_select`, `std/math_ring0.seed:12` `secret_gate`, `selfhost/seed_mini.seed:33` `mux_ct` — all fixed to `-> Secret<i64>`). Adversarial suite expanded **15 → 18** (`16_secret_index`, `17_secret_leak`, `18_gpu_lane_let_barrier`), plus `E0206` GPU-secret block verified in `tests/test_v05.sh`.
- **4th Backend (`seed emit-wgsl`)**: `std/bloom_spatial.seed` → `build/bloom_spatial.wgsl` passed **`auditor gpu --strict`** (`kernels=1 vetos=0 warns=0 max_bank_conflict=1`).
- **Constant-Time (`-O3`) & ASM Refinement**:
  - **`auditor ct --o3 --strict` (`check_asm=true`, `6/6 violations=0`)**: `exp_gl_add`, `exp_gl_sub`, `exp_gl_neg`, `exp_gl_reduce128`, `exp_gl_mul`, `exp_ascon_p12`.
  - **`auditor refine --opt O2 --asm --strict` (`5/5 EQUIVALENT [IR+ASM]`)**: `exp_b4_neg` (`3 insns`), `exp_hohfeld_dual` (`3 insns`), `exp_z4_coboundary_face` (`4 insns`), `exp_gl_is_canonical` (`4 insns`), `exp_bloom_ground_pack` (`5 insns`).
- **10/10 Ring-0 WASM Modules in Bun**: added `std_info_unitary.wasm` (`1,021 B`), `std_sound_epistemic.wasm` (`1,884 B`), `std_bloom_spatial.wasm` (`838 B`) — all passed `auditor wasm --ring0 --no-path-leaks --strict` and Bun runtime tests (`ascon_kat=MATCH`, `gl_mul` exact mod $p$).
- **12/12 Bidirectional `SDGC <-> .seed` Roundtrip & 13/13 VCS Scenarios**: `ROUNDTRIP_OK count=12/12`, `seed mdl` pairwise (`shared_skel=17 alpha_ncd_q16=46327 joint_delta_bits=287`), and VCS **S13** (`E0501` manifest dependency cycle blocked).
- **Lean-Ring0 Jail (`seed audit-lean --strict`)**: blocks `E0801` (`elab`, `axiom`, `.olean`, etc.), `E0802` (`notation`, `instance`, nested `inductive`), and `E0803` (Proof-MDL bloat/padding runs); passes `spec/SeedCalculus.lean` (**46 theorems**, `24,686 B`, `536 B/thm`, `violations=0`) and all 3 generated v0.5 specs (`info_unitary_spec.lean` `4,286 B`, `sound_epistemic_spec.lean` `8,223 B`, `bloom_spatial_spec.lean` `4,244 B`, `violations=0`).

## 8. Seed v0.6 Standalone Ecosystem (`std/core/`, `apps/`, `fmt|test|run|pkg|mcp`)

- **Full Verification Matrix**: `make clean && make all test verify verify-v02 verify-v05 verify-v06 poc selfhost` exited `0` (`39s`).
- **Compiler & Hygiene**: `build/seed` `424,936 B` (`15` `.c` + `1` `.h` = `13,436` lines), `-std=c17 -O2 -Wall -Wextra -Werror`, zero heap (`grep` clean), `auditor bug --check-nsw --strict compiler` (`compiled=15 skipped=0 functions=206 z3_refuted=22 cached=206 findings=0`), `auditor scan -C . --bugs --strict` (`Seed proved=7 violated=0 na=0 bugs=0`), `*.olean` = `0`, `22` reserved keywords unchanged, zero `nature` jargon in `std/core/*.seed`, `nature/{FLOW,INFO,SOUND,BLOOM,Auditor}` `git status -s` clean (`0` edits), `game/` untouched.
- **Standalone Ecosystem (`1,139` lines across `std/core/*.seed` + `apps/*/*`)**:
  - **`seed test` (`19/19` passed)**: `std/core/crypto.seed` (`1/1`), `logic.seed` (`3/3`), `math.seed` (`3/3`), `spatial.seed` (`2/2`), `transform.seed` (`3/3`), `apps/ledger_engine/main.seed` (`4/4`), `apps/sdag_decoder_seed/sdag_verify.seed` (`3/3`).
  - **`seed run apps/ledger_engine/main.seed`**: `4`.
  - **`seed fmt --check` idempotency**: `FMT_IDEMPOTENT_OK` (exit `0`).
  - **`bash tests/test_pkg_mcp.sh`**: `ALL_MCP_ASSERTIONS_OK`, `TEST_PKG_MCP_PASS` (Capability Firewall `E0403` + L2 `E0402` + live stdio JSON-RPC MCP).
  - **`seed pkg check/tree/audit --dir apps/ledger_engine`**: `PKG_CHECK_OK name=ledger_engine deps=3 firewall=PASS`, `PKG_AUDIT_OK` (`types` abi `0xC6BC3CB19752C67C` `pure`, `amm` abi `0x3C741775E641ABE1` `Magic`, `receipt` abi `0xCA584E119B8D9E7A` `pure`).
  - **`build/sdag_verify.wasm`**: `size=1392B imp=0 exp=13 pages=1/4 f=0 simd=0 ci=0 grow=0 leaks=0 ok=true violations=0`.
  - **`build/core_spatial.wgsl`**: `size=3364B`, `files=1 kernels=1 vetos=0 warns=0 max_bank_conflict=1`.
- **Legacy, PoC & Selfhost Fixed Point (Re-verified in v0.6)**:
  - **Adversarial**: `18/18` rejected. **VCS**: `VCS_ALL_13_SCENARIOS_PASS`. **v0.5**: `ROUNDTRIP_OK count=12/12`, `V05_ALL_CHECKS_PASS`, 6× `AUDITOR-CT` `violations=0`, 5× `AUDITOR-REFINE` `EQUIVALENT (PROVED)`.
  - **WASM (Bun, 10 modules)**: `math=363B superpos=191B jet2=835B searu=451B lift=769B rs=1067B ledger=196B info=1021B sound=1884B bloom=838B` (`abi=0xDBFF9D8858803B4E ledger_10000_days_sum=0 ascon_kat=MATCH`).
  - **PoC-1**: `CERTIFIED_ZEROS=10000 / TARGET=10000`, `EVALS=631540 AMBIG_SPLITS=0`, `TURING_CHECK=PASS (0 missed, 0 spurious, 100% on Re(s)=1/2)`.
  - **PoC-2**: `POC2_PASS uniform=1sparse parseval_h8=exact lifting_4096=100% zi_norm=exact searu_replay=exact erase_2of3=3/3 sdag_alpha_inv=0xC064AF80FC1BF91D sdgr=224B sdgc=128B`.
  - **Selfhost**: `STAGE3=STAGE4=2911197abf3ad8aa4bd16acf2381506f2dd9a039bf4ea20ccc46b6c1dd76b847`, `build/seed_stage3.c` `findings=0`.

## 9. Seed v0.7 Bounded Memory Views, Phase Gate & Self-Hosted SDAG Codec

- **Full Verification Matrix**: `make clean && make all test` + `make verify verify-v02 verify-v05 verify-v06 verify-v07 selfhost selfhost-sdag poc` exited `0`.
- **Compiler & Hygiene**:
  - `build/seed` **`458,280 B`** (`15 .c + 1 .h = 14,264 LOC`), zero heap (`CLEAN`), `-std=c17 -O2 -Wall -Wextra -Werror`.
  - `auditor bug --check-nsw --strict compiler`: **`compiled=15 skipped=0 functions=211 z3_refuted=23 cached=211 findings=0`**.
  - `auditor scan -C . --bugs --strict`: **`Seed proved=7 violated=0 na=0 bugs=0`** (`1106.5 ms`).
  - `spec/SeedCalculus.lean`: **`AUDIT_LEAN_OK file=spec/SeedCalculus.lean theorems=50 bytes=26757 bytes_per_thm=535 violations=0`**, `OLEANS=0`.
  - `spec/agent_card.md`: **`4,457 B` / `636 words` / `55 lines` (`< 1,500 tokens`)**, `22` reserved keywords unchanged.
  - `nature/{FLOW,INFO,SOUND,BLOOM,Auditor}` `git status -s`: `0` modified files; `game/` untouched.
- **Two Real Pure `.seed` Systems**:
  - `selfhost/sdag_codec.seed` (`437 LOC`): `TEST_PASS passed=3 failed=0`, **`SDAG_PARITY_PASS files=14 checks=140`**, `build/sdag_codec_audit.c` (`functions=10 z3_refuted=0 cached=0 findings=0`).
  - `apps/stream_codec/codec.seed` (`351 LOC`): `TEST_PASS passed=3 failed=0`, `seed run` → **`87`**.
- **Self-Hosted SDAG Dogfood (`make selfhost-sdag`)**:
  - `build/seed_dogfood` (`-DSEED_USE_SEED_SDAG`): **`458,288 B`**.
  - `SDGC_SOUND_REF = SDGC_SOUND_DOG = 161ef9f8f7f62d0a7fda01a6c98c61e8ea393da3cb080e4498736504c7180560`.
  - `SDGC_CODEC_REF = SDGC_CODEC_DOG = d3af6e718b032b1890dd736d3913557fbf37261a5d3f932da8ef72419b6299e1`.
  - `SEED_BIN=./build/seed_dogfood ./tests/test_vcs.sh`: **`VCS_ALL_13_SCENARIOS_PASS`**.
- **Phase Gate (`seed phase`) & Adversarial / MCP Matrix**:
  - `std/info_unitary.seed`: `fns=14 LINEAR_POD=4 TRANSITIONAL=0 NONLINEAR_NP=10 max_betti1=5 unfold_rank=1`.
  - `std/sound_epistemic.seed`: `fns=26 LINEAR_POD=2 TRANSITIONAL=5 NONLINEAR_NP=19 max_betti1=2 unfold_rank=1`.
  - `selfhost/sdag_codec.seed`: `fns=17 LINEAR_POD=1 TRANSITIONAL=1 NONLINEAR_NP=15 max_betti1=5 unfold_rank=3`.
  - `apps/stream_codec/codec.seed`: `fns=24 LINEAR_POD=2 TRANSITIONAL=1 NONLINEAR_NP=21 max_betti1=16 unfold_rank=2`.
  - Adversarial: **`20/20`** rejected (`19_immutable_slice_write.seed` → `E0304`, `20_phase_linear_violation.seed` → `E0413`).
  - MCP (`tests/test_pkg_mcp.sh`): **`ALL_MCP_ASSERTIONS_OK`**, **`TEST_PKG_MCP_PASS`** (7 native tools incl. `seed_phase`).
  - `selfhost` fixed point: `STAGE3=STAGE4=2911197abf3ad8aa4bd16acf2381506f2dd9a039bf4ea20ccc46b6c1dd76b847`.
