#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
AUD="${AUDITOR:-$(command -v auditor 2>/dev/null || echo "$ROOT/../nature/Auditor/build/auditor")}"
SEED_BIN="$ROOT/build/seed"

ARM="${1:?usage: harness.sh <seed|c17> <ledger64|ct_kan_ctrl|scaled_filter> <file>}"
TASK="${2:?missing task}"
SRC="${3:?missing file}"

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

if [[ "$ARM" == "seed" ]]; then
  "$SEED_BIN" check --agent "$SRC"
  "$SEED_BIN" build "$SRC" -o "$WORK/gen.h" --with-pod
  HDR="$WORK/gen.h"
  PREFIX="seed_fn_"
  CT_FLAG="-DSEED_REFINE_MODE"
elif [[ "$ARM" == "c17" ]]; then
  HDR="$SRC"
  PREFIX=""
  CT_FLAG=""
else
  echo "FAIL: unknown arm $ARM" >&2; exit 2
fi

case "$TASK" in
  ledger64)
    cat > "$WORK/driver.c" <<EOF
#include <stdint.h>
#include <stdio.h>
#include "$HDR"
#if defined(SEED_GEN_POD_ABI_HASH)
_Static_assert(sizeof(seed_pod_Ledger64) == 64U, "Ledger64 must be 64B");
#else
_Static_assert(sizeof(Ledger64) == 64U, "Ledger64 must be 64B");
#endif
int main(void) {
    int64_t p = 1000000, c = -1000000;
    for (int64_t d = 1; d <= 10000; ++d) {
        int64_t amt = (d * 37) & 1023;
        p = (int64_t)${PREFIX}ledger_credit((uint64_t)p, (uint64_t)amt);
        c = (int64_t)${PREFIX}ledger_debit((uint64_t)c, (uint64_t)amt);
        if ((int64_t)${PREFIX}ledger_sum((uint64_t)p, (uint64_t)c) != 0) return 1;
    }
    if ((uint64_t)${PREFIX}ledger_fee_q8(UINT64_C(5120)) != UINT64_C(20)) return 2;
    puts("HARNESS_PASS ledger64");
    return 0;
}
EOF
    clang -std=c17 -O2 -Wall -Wextra -Werror "$WORK/driver.c" -o "$WORK/driver"
    "$WORK/driver"
    cat > "$WORK/ring0.c" <<EOF
#include <stdint.h>
#include "$HDR"
uint64_t exp_c(uint64_t a, uint64_t b) { return (uint64_t)${PREFIX}ledger_credit(a, b); }
uint64_t exp_d(uint64_t a, uint64_t b) { return (uint64_t)${PREFIX}ledger_debit(a, b); }
uint64_t exp_f(uint64_t a) { return (uint64_t)${PREFIX}ledger_fee_q8(a); }
EOF
    clang -std=c17 -O2 -Wall -Wextra -Werror -ffreestanding -fno-builtin -mgeneral-regs-only -c "$WORK/ring0.c" -o "$WORK/ring0.o"
    "$AUD" bug --check-nsw --strict "$WORK/ring0.c"
    "$AUD" asm --ring0-gate --no-path-leaks --strict "$WORK/ring0.o"
    ;;

  ct_kan_ctrl)
    cat > "$WORK/driver.c" <<EOF
#include <stdint.h>
#include <stdio.h>
#include "$HDR"
int main(void) {
    if ((uint64_t)${PREFIX}ct_select(0, UINT64_C(99)) != UINT64_C(0)) return 1;
    if ((uint64_t)${PREFIX}ct_select(1, UINT64_C(99)) != UINT64_C(99)) return 2;
    if ((uint64_t)${PREFIX}kan_project(UINT64_C(0xFFFF), UINT64_C(0x00AA), UINT64_C(0x00FF)) != UINT64_C(0xFFAA)) return 3;
    if ((int64_t)${PREFIX}schmitt_zone(5, 10, 20) != 0) return 4;
    if ((int64_t)${PREFIX}schmitt_zone(15, 10, 20) != 1) return 5;
    if ((int64_t)${PREFIX}schmitt_zone(25, 10, 20) != 2) return 6;
    puts("HARNESS_PASS ct_kan_ctrl");
    return 0;
}
EOF
    clang -std=c17 -O2 -Wall -Wextra -Werror "$WORK/driver.c" -o "$WORK/driver"
    "$WORK/driver"
    cat > "$WORK/ring0.c" <<EOF
#include <stdint.h>
#include "$HDR"
uint64_t exp_ct(uint64_t secret_cond, uint64_t val) { return (uint64_t)${PREFIX}ct_select(secret_cond, val); }
uint64_t exp_kan(uint64_t req, uint64_t cur, uint64_t lock) { return (uint64_t)${PREFIX}kan_project(req, cur, lock); }
uint64_t exp_sch(uint64_t x, uint64_t lo, uint64_t hi) { return (uint64_t)${PREFIX}schmitt_zone(x, lo, hi); }
EOF
    clang -std=c17 -O2 -Wall -Wextra -Werror -ffreestanding -fno-builtin -mgeneral-regs-only -c "$WORK/ring0.c" -o "$WORK/ring0.o"
    "$AUD" bug --check-nsw --strict "$WORK/ring0.c"
    "$AUD" asm --ring0-gate --no-path-leaks --strict "$WORK/ring0.o"
    "$AUD" ct "$WORK/ring0.c" --fn exp_ct --o3 --strict
    ;;

  scaled_filter)
    cat > "$WORK/driver.c" <<EOF
#include <stdint.h>
#include <stdio.h>
#include "$HDR"
int main(void) {
    if ((int64_t)${PREFIX}mix_q24_q36(3, 5) != (3LL << 12) + 5LL) return 1;
    if ((int64_t)${PREFIX}round_sym(5, 1) != 3) return 2;
    if ((int64_t)${PREFIX}round_sym(-5, 1) != -3) return 3;
    if ((int64_t)${PREFIX}round_sym(-12345, 4) != -(int64_t)${PREFIX}round_sym(12345, 4)) return 4;
    if ((int64_t)${PREFIX}round_sym(42, 0) != 42) return 5;
    for (int64_t i = -500; i < 500; ++i) {
        int64_t x = i * 1009;
        int64_t y = (i - 7) * 2017;
        int64_t p = (i & 1) ? 46341 : -19283;
        int64_t x1 = (int64_t)${PREFIX}lift_shear_fwd((uint64_t)x, (uint64_t)y, (uint64_t)p);
        int64_t x0 = (int64_t)${PREFIX}lift_shear_inv((uint64_t)x1, (uint64_t)y, (uint64_t)p);
        if (x0 != x) return 6;
    }
    puts("HARNESS_PASS scaled_filter");
    return 0;
}
EOF
    clang -std=c17 -O2 -Wall -Wextra -Werror "$WORK/driver.c" -o "$WORK/driver"
    "$WORK/driver"
    cat > "$WORK/ring0.c" <<EOF
#include <stdint.h>
#include "$HDR"
uint64_t exp_m(uint64_t a, uint64_t b) { return (uint64_t)${PREFIX}mix_q24_q36(a, b); }
uint64_t exp_r(uint64_t x, uint64_t s) { return (uint64_t)${PREFIX}round_sym(x, s); }
uint64_t exp_f(uint64_t x, uint64_t y, uint64_t p) { return (uint64_t)${PREFIX}lift_shear_fwd(x, y, p); }
uint64_t exp_i(uint64_t x, uint64_t y, uint64_t p) { return (uint64_t)${PREFIX}lift_shear_inv(x, y, p); }
EOF
    clang -std=c17 -O2 -Wall -Wextra -Werror -ffreestanding -fno-builtin -mgeneral-regs-only -c "$WORK/ring0.c" -o "$WORK/ring0.o"
    "$AUD" bug --check-nsw --strict "$WORK/ring0.c"
    "$AUD" asm --ring0-gate --no-path-leaks --strict "$WORK/ring0.o"
    ;;

  *)
    echo "FAIL: unknown task $TASK" >&2; exit 2
    ;;
esac
