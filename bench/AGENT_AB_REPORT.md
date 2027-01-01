# Seed v0.2 Empirical Agent A/B Benchmark Report

> Six fresh, isolated subagents (identical model, zero peeking across directories) executed the 3 identical Ring-0 tasks defined in [`tasks.md`](tasks.md) using [`harness.sh`](harness.sh). All 6 final submissions were independently re-verified and measured below.

## Results Summary

| Task | Arm | LOC | Words | Bytes | Est. Output Tokens (`B/4`) | ASM Insns | `cond_br` | `auditor` Status |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| **`ledger64`** | **Seed** | **25** | **68** | **399 B** | **~100** | 6 | 0 | `bug=0 asm=ok` |
| `ledger64` | C17 | 32 | 84 | 671 B | ~168 | 6 | 0 | `bug=0 asm=ok` |
| **`ct_kan_ctrl`** | **Seed** | **15** | **66** | **342 B** | **~86** | **14** | 0 | `bug=0 asm=ok ct=0`* |
| `ct_kan_ctrl` | C17 | 43 | 170 | 1,303 B | ~326 | 29 | 0 | `bug=0 asm=ok ct=0`* |
| **`scaled_filter`** | **Seed** | **17** | **65** | **414 B** | **~104** | **65** | **0** | `bug=0 asm=ok` |
| `scaled_filter` | C17 | 67 | 317 | 2,111 B | ~528 | 74 | 1 | `bug=0 asm=ok` |
| **Total (3 tasks)** | **Seed** | **57** | **199** | **1,155 B** | **~290** | **85** | **0** | **6/6 PASS** |
| **Total (3 tasks)** | C17 | 142 | 571 | 4,085 B | ~1,022 | 109 | 1 | **6/6 PASS** |

## Key Quantitative Findings

1. **Output Token Compression**: Seed produced **`3.54×` fewer bytes** (`1,155 B` vs `4,085 B`, **`-71.7%` output tokens**) and **`2.87×` fewer words** (`199` vs `571`) across the same 3 tasks. The gap widened sharply with algebraic complexity:
   - `ledger64`: **`1.68×`** smaller
   - `ct_kan_ctrl`: **`3.81×`** smaller (Seed passed `auditor ct --o3 --strict` without a single hand-written `__asm__` barrier!)
   - `scaled_filter`: **`5.10×`** smaller (native `Scaled`, `rescale`, `sym_shr`, `mul_shr`)
2. **Generated Machine Code Quality**: Across all 3 tasks combined, Seed-generated C17 lowered to **`85` AArch64 instructions with `0` conditional branches**, vs hand-written Ring-0 C17's **`109` instructions with `1` conditional branch** (`-22.0%` total instructions; **`2.07×` fewer** instructions on `ct_kan_ctrl`: `14` vs `29`).
3. **Methodology & Honest Caveat (`*`)**:
   - On Task B (`ct_kan_ctrl`), Attempt 1 of `harness.sh` had a CLI flag typo (`--secret` passed to `auditor ct v4.7.0`, which accepts `--fn <name> --o3 --strict` without `--secret`). Both arms passed compilation, functional tests, `auditor bug`, and `auditor asm` on Attempt 1. After fixing `harness.sh`:
     - `seed_B` passed `auditor ct --o3 --strict` (`verified=1 check_asm=true violations=0`) **with zero edits** to its Attempt-1 `.seed` file.
     - `c17_B` proactively made a 2nd attempt adding extra `ct_value_barrier` calls before passing `auditor ct`.
   - All 6 runs used identical `ab_worker` prompts; `spec/agent_card.md` fits in **`3,117 B` / `444 words` (`~779–1,065 tokens`, `< 1,500` budget)**.

## Submitted Files
- Seed arm: [`runs/seed_A/ledger64.seed`](runs/seed_A/ledger64.seed), [`runs/seed_B/ct_kan_ctrl.seed`](runs/seed_B/ct_kan_ctrl.seed), [`runs/seed_C/scaled_filter.seed`](runs/seed_C/scaled_filter.seed)
- C17 arm: [`runs/c17_A/ledger64.h`](runs/c17_A/ledger64.h), [`runs/c17_B/ct_kan_ctrl.h`](runs/c17_B/ct_kan_ctrl.h), [`runs/c17_C/scaled_filter.h`](runs/c17_C/scaled_filter.h)
