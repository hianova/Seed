# Seed v0.2 Empirical Agent A/B Benchmark Tasks

Three identical Ring-0 tasks evaluated fairly across two arms:
- **Arm 1 (`seed`)**: Agent receives ONLY `spec/agent_card.md` + task spec + `harness.sh seed <task> <file>`.
- **Arm 2 (`c17`)**: Agent receives concise Pure-C17 Ring-0 rules + task spec + `harness.sh c17 <task> <file>`.

## Task A — `ledger64` (Zero-Padding 64B Double-Entry Core)
Implement a 64-byte zero-padding double-entry state type (`Ledger64`) and 3 pure functions:
- `ledger_credit(bal: i64, amt: i64) -> i64` (wrapping/exact add `bal + amt`)
- `ledger_debit(bal: i64, amt: i64) -> i64` (wrapping/exact sub `bal - amt`)
- `ledger_sum(a: i64, b: i64) -> i64` (returns `a + b`, must stay `0` across 10,000 transfers)
- `ledger_fee_q8(amt: u64) -> u64` (returns `amt >> 8`, zero hardware division!)
**Gate**: exact 64B struct size + 10,000-day conservation (`sum == 0`) + zero div/FPU/heap + `auditor bug --check-nsw --strict`.

## Task B — `ct_kan_ctrl` (Constant-Time `Secret` Schmitt Controller + Kan Pin)
Implement 3 Ring-0 functions (no branch on secret, no division, no FPU, no heap):
- `ct_select(secret_cond: Secret<i64>/uint64_t, val: i64/uint64_t) -> i64/uint64_t` (returns `val` if `secret_cond != 0`, else `0`, strictly constant-time!)
- `kan_project(req: u64, cur: u64, lock: u64) -> u64` (returns `(req & ~lock) | (cur & lock)`)
- `schmitt_zone(x: i64, lo: i64, hi: i64) -> i64` (returns `0` if `x < lo`, `2` if `x > hi`, else `1`)
**Gate**: functional vectors + `auditor ct --o3 --strict` on `ct_select` + `auditor asm --ring0-gate --strict` + `auditor bug --check-nsw --strict`.

## Task C — `scaled_filter` (Mixed Q24 × Q36 Filter + Odd-Symmetric Rounding)
Implement 3 pure-integer Ring-0 functions (zero float/double, zero division, zero NSW UB):
- `mix_q24_q36(a_q24: Scaled<i64, -24>, b_q36: Scaled<i64, -36>) -> Scaled<i64, -36>` (returns `(a_q24 << 12) + b_q36`)
- `round_sym(x: i64, sh: u64) -> i64` (odd-symmetric nearest-integer right shift: `round_sym(-x, sh) == -round_sym(x, sh)`)
- `lift_shear_fwd(x: i64, y: i64, p_q16: i64) -> i64` (returns `x + ((p_q16 * y) >> 16)` with exact signed 64×64→128 widen, matching `mul_shr(p_q16, y, 16)`)
- `lift_shear_inv(x1: i64, y: i64, p_q16: i64) -> i64` (exact inverse: `lift_shear_inv(lift_shear_fwd(x, y, p), y, p) == x`)
**Gate**: bit-exact test vectors (incl. negative `x`, `y`, `p`, and 1,000 lossless lifting roundtrips) + `auditor bug --check-nsw --strict` + `auditor asm --ring0-gate --strict`.
