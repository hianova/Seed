# Seed v5.3.0 Agent Card — Math & Physics Extensions

> Companion to Core Profile (`spec/agent_card.md`). Load when using algebraic/transcendental types, superposition/Walsh transforms, or synthesis/physics CLI passes.

## 1. Specialized Algebraic & Physics Types
- `Period<i64, K, e_pi, e_l2, e_l3>`: exact symbolic period ring tracking transcendental exponents `(π, ln 2, ln 3)` at scale `K` (mismatch -> `E0210`).
- `GaugeConst<EulerGamma|Log2Pi, K>`: gauge-fixed mathematical constants requiring `needs [Observe]` (`E0414`).
- `Projective<W>`: division-free projective ratio `(num, den)` avoiding `/` (`E0101`).
- `Dyadic<E>`: exact dyadic rational `m * 2^E`.
- `GroupBits<N, G>`: finite-group-indexed bit-structure of width `N`.
- `Superpos<Basis, N, Ring>`: symbolic superposition state over `Basis` (e.g. `Walsh`), size `N`, and coefficient ring `Ring`.
- `Interval64`: verified 64-bit interval arithmetic bounds.

## 2. Specialized Intrinsics & Effects
- `period_mul(a, b, k)`: exact scaled multiplication in `Period<...>` (adds basis exponents).
- `observe_period(x)`: collapses symbolic `Period` to fixed-point integer (requires `needs [Observe]`, `E0401`).
- `gauge_const(id, K)`: materializes `GaugeConst<EulerGamma|Log2Pi, K>` (requires `needs [Observe]`, `E0414`).
- `convolve(a, b)`: exact spectral/basis convolution.
- `Superpos<Walsh, N, Ring>.uniform(amp)`: O(1) 1-sparse uniform superposition initializer.
- `project(k)` under `needs [Observe]`: collapses a `Superpos` coordinate (unresolved `SUPERPOS` -> `E0703`).

## 3. Specialized Math/Physics CLI & Std Modules
- Synthesis & CEGAR: `seed synth <f>` | `seed cegar <guard|synth|lean> <f>`.
- Formal/Physics Passes: `seed evidence <f>` | `seed causal <f>` | `seed rev <f>` | `seed project <f>` | `seed basis <f>` | `seed phase <f>` (non-`LINEAR_POD` -> `E0413`).
- Specialized Std Modules: `std/core/{adelic_crt,galois,evidence}.seed`.

## 4. Related Diagnostic Codes (Full List in `spec/agent_card.md`)
- `E0210` `Period` basis mismatch | `E0401` missing `Observe` | `E0413` non-`LINEAR_POD` phase | `E0414` `GaugeConst` needs `Observe`
- `E0701` Kan-Pin ABI violation | `E0702` Tombstone refuted structure | `E0703` unresolved `SUPERPOS`
