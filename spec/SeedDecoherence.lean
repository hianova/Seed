/-
  Seed.SeedDecoherence — Pure-Init Lean 4 Formalization of
  "Why Integer Seeds Decohere INFO Information Superpositions"
  ==============================================================================
  Standalone Pure-`Init` (0 `import`, 0 `sorry`, 0 `axiom`, 0 `native_decide`,
  0 `set_option`, 0 `.olean`).

  Four-part machine-checked theory:
    Part I   Coherence Preservation (Adelic RNS, Galois Z[sqrt(D)], Z[zeta_8], Walsh4)
    Part II  Carry-Order & Conjugate-Basis Decoherence Obstruction
             - crt_order_not_separable: NO carry-free separable Bool circuit
               computes Archimedean order `<` over coprime CRT (3, 5)
             - walsh_general_perturbation_decoheres: non-uniform Time-basis
               integer truncation strictly leaks energy out of the DC mode
    Part III Fiber-Entropy Collapse & Irreversibility
             - shift_projection_fiber_exact, adelic_drop_prime_collision,
               projection_no_lossless_inverse
    Part IV  Layer-3 Period Group Cancellation vs. Layer-4 Gauge Residue
             - period_exp_group_cancel, gauge_bracket_monotone_pos
-/

namespace SeedDecoherence

/-! ## Part I — Coherence Preservation Across Prime, Galois & Unitary Axes -/

/-- Prime-slice RNS addition is strictly slice-independent (zero cross-prime carry). -/
theorem rns_slice_independent_add (a b p q : Nat) :
    ((a + b) % p = (a % p + b % p) % p) ∧
    ((a + b) % q = (a % q + b % q) % q) :=
  ⟨Nat.add_mod a b p, Nat.add_mod a b q⟩

/-- Prime-slice RNS multiplication is strictly slice-independent (zero cross-prime carry). -/
theorem rns_slice_independent_mul (a b p q : Nat) :
    ((a * b) % p = ((a % p) * (b % p)) % p) ∧
    ((a * b) % q = ((a % q) * (b % q)) % q) :=
  ⟨Nat.mul_mod a b p, Nat.mul_mod a b q⟩

/-- Exact CRT bijection over `[0, 15)` between integer seed and coprime slices `(mod 3, mod 5)`. -/
theorem rns_coprime_bijection_3_5 (a b : Nat) (ha : a < 15) (hb : b < 15)
    (h3 : a % 3 = b % 3) (h5 : a % 5 = b % 5) : a = b := by
  omega

/-- Generic quadratic integer ring `Z[sqrt(D)]`. -/
structure QuadInt where
  re : Int
  im : Int

def quadMul (d : Int) (x y : QuadInt) : QuadInt :=
  ⟨x.re * y.re + d * x.im * y.im, x.re * y.im + x.im * y.re⟩

def quadConj (x : QuadInt) : QuadInt :=
  ⟨x.re, -x.im⟩

def quadNorm (d : Int) (x : QuadInt) : Int :=
  x.re * x.re - d * x.im * x.im

/-- Galois conjugation is an exact involution on `Z[sqrt(D)]`. -/
theorem galois_conj_involutive (x : QuadInt) :
    quadConj (quadConj x) = x := by
  cases x
  simp [quadConj]

/-- Galois conjugation is a ring homomorphism over multiplication (exact, zero rounding). -/
theorem galois_conj_mul_hom (d : Int) (x y : QuadInt) :
    quadConj (quadMul d x y) = quadMul d (quadConj x) (quadConj y) := by
  unfold quadConj quadMul
  congr 1 <;> grind

/-- Exact Galois norm multiplicativity `N(x * y) = N(x) * N(y)` landing strictly in `Int`. -/
theorem galois_norm_multiplicative (d : Int) (x y : QuadInt) :
    quadNorm d (quadMul d x y) = quadNorm d x * quadNorm d y := by
  unfold quadNorm quadMul
  grind

/-- 8th cyclotomic integer ring `Z[zeta_8] = Z[x]/(x^4 + 1)`. -/
structure Cyclo8 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int

def cyclo8MulZeta (x : Cyclo8) : Cyclo8 :=
  ⟨-x.c3, x.c0, x.c1, x.c2⟩

/-- Eight consecutive 45-degree rotations in `Z[zeta_8]` return identically to origin (0 drift). -/
theorem cyclo8_rot8_exact_identity (x : Cyclo8) :
    cyclo8MulZeta (cyclo8MulZeta (cyclo8MulZeta (cyclo8MulZeta
      (cyclo8MulZeta (cyclo8MulZeta (cyclo8MulZeta (cyclo8MulZeta x))))))) = x := by
  cases x
  simp [cyclo8MulZeta]

/-- Exact 4-lane Walsh-Hadamard transform and energy. -/
def fwht4 (x0 x1 x2 x3 : Int) : Int × Int × Int × Int :=
  (x0 + x1 + x2 + x3,
   x0 - x1 + x2 - x3,
   x0 + x1 - x2 - x3,
   x0 - x1 - x2 + x3)

def energy4 (x0 x1 x2 x3 : Int) : Int :=
  x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3

/-- Parseval exact energy conservation: `E(H_4 x) = 4 * E(x)`. -/
theorem walsh4_parseval_exact (x0 x1 x2 x3 : Int) :
    let y := fwht4 x0 x1 x2 x3
    energy4 y.1 y.2.1 y.2.2.1 y.2.2.2 = 4 * energy4 x0 x1 x2 x3 := by
  dsimp only [fwht4, energy4]
  grind

/-- Exact Walsh involution: `H_4 (H_4 x) = 4 * x` (lossless coherent roundtrip). -/
theorem walsh4_involution_exact (x0 x1 x2 x3 : Int) :
    let h1 := fwht4 x0 x1 x2 x3
    fwht4 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 = (4 * x0, 4 * x1, 4 * x2, 4 * x3) := by
  dsimp only [fwht4]
  grind

/-! ## Part II — Carry-Order & Conjugate-Basis Decoherence Obstruction -/

/-- Exact CRT reconstruction on coprime primes `(3, 5)`: `x = (10 * r3 + 6 * r5) mod 15`. -/
def crt35Decode (r3 : Fin 3) (r5 : Fin 5) : Nat :=
  (10 * r3.val + 6 * r5.val) % 15

/-- Archimedean total order `<` induced on coprime RNS slices `(Fin 3, Fin 5)`. -/
def crt35Lt (a b : Fin 3 × Fin 5) : Bool :=
  decide (crt35Decode a.1 a.2 < crt35Decode b.1 b.2)

/-- Helper: any single-bit function `g : Bool → Bool → Bool` cannot distinguish 3 values
    of `(f1 r1 s1)` when `f2` varies. We prove directly by finite case split that no
    carry-free coordinate-separable circuit `g (f1 r1 s1) (f2 r2 s2)` realizes `crt35Lt`. -/
theorem crt_order_not_separable :
    ¬ ∃ (f1 : Fin 3 → Fin 3 → Bool) (f2 : Fin 5 → Fin 5 → Bool) (g : Bool → Bool → Bool),
      ∀ (a b : Fin 3 × Fin 5), crt35Lt a b = g (f1 a.1 b.1) (f2 a.2 b.2) := by
  intro ⟨f1, f2, g, h⟩
  -- Pick 3 pairs in (Fin 3 × Fin 3) giving 3 distinct Boolean behaviors on (Fin 5 × Fin 5):
  --   P0 = (0, 0): on (r5=0, s5=0) gives 0 < 0 = false; on (r5=0, s5=1) gives 0 < 6 = true
  --   P1 = (0, 1): on (r5=0, s5=0) gives 0 < 10 = true; on (r5=0, s5=1) gives 0 < 1 = true;
  --                on (r5=1, s5=0) gives 6 < 10 = true; on (r5=1, s5=2) gives 6 < 7 = true;
  --                on (r5=2, s5=1) gives 12 < 1 = false
  --   P2 = (1, 0): on (r5=0, s5=0) gives 10 < 0 = false; on (r5=1, s5=2) gives 1 < 12 = true;
  --                on (r5=2, s5=1) gives 7 < 6 = false; on (r5=0, s5=1) gives 10 < 6 = false
  -- Compare across three slice-2 pairs: Q0=(0,0), Q1=(0,1), Q2=(1,2)
  have h00 : g (f1 ⟨0, by omega⟩ ⟨0, by omega⟩) (f2 ⟨0, by omega⟩ ⟨0, by omega⟩) = false := by
    have := h (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨0, by omega⟩)
    rw [← this]; rfl
  have h01 : g (f1 ⟨0, by omega⟩ ⟨0, by omega⟩) (f2 ⟨0, by omega⟩ ⟨1, by omega⟩) = true := by
    have := h (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨1, by omega⟩)
    rw [← this]; rfl
  have h10 : g (f1 ⟨0, by omega⟩ ⟨1, by omega⟩) (f2 ⟨0, by omega⟩ ⟨0, by omega⟩) = true := by
    have := h (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨0, by omega⟩)
    rw [← this]; rfl
  have h11 : g (f1 ⟨0, by omega⟩ ⟨1, by omega⟩) (f2 ⟨0, by omega⟩ ⟨1, by omega⟩) = true := by
    have := h (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩)
    rw [← this]; rfl
  have h12 : g (f1 ⟨0, by omega⟩ ⟨1, by omega⟩) (f2 ⟨2, by omega⟩ ⟨1, by omega⟩) = false := by
    have := h (⟨0, by omega⟩, ⟨2, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩)
    rw [← this]; rfl
  have h20 : g (f1 ⟨1, by omega⟩ ⟨0, by omega⟩) (f2 ⟨0, by omega⟩ ⟨0, by omega⟩) = false := by
    have := h (⟨1, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨0, by omega⟩)
    rw [← this]; rfl
  have h21 : g (f1 ⟨1, by omega⟩ ⟨0, by omega⟩) (f2 ⟨0, by omega⟩ ⟨1, by omega⟩) = false := by
    have := h (⟨1, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨1, by omega⟩)
    rw [← this]; rfl
  have h22 : g (f1 ⟨1, by omega⟩ ⟨0, by omega⟩) (f2 ⟨1, by omega⟩ ⟨2, by omega⟩) = true := by
    have := h (⟨1, by omega⟩, ⟨1, by omega⟩) (⟨0, by omega⟩, ⟨2, by omega⟩)
    rw [← this]; rfl
  have h02 : g (f1 ⟨0, by omega⟩ ⟨0, by omega⟩) (f2 ⟨2, by omega⟩ ⟨1, by omega⟩) = false := by
    have := h (⟨0, by omega⟩, ⟨2, by omega⟩) (⟨0, by omega⟩, ⟨1, by omega⟩)
    rw [← this]; rfl
  -- Pigeonhole on Bool: among f1(0,0), f1(0,1), f1(1,0), two must be equal!
  cases hf0 : f1 ⟨0, by omega⟩ ⟨0, by omega⟩ <;>
  cases hf1 : f1 ⟨0, by omega⟩ ⟨1, by omega⟩ <;>
  cases hf2 : f1 ⟨1, by omega⟩ ⟨0, by omega⟩ <;>
  simp_all

/-- Off-DC Walsh energy (sum of squares of non-zero frequency modes `y1, y2, y3`). -/
def walshOffDcEnergy (x0 x1 x2 x3 : Int) : Int :=
  let y := fwht4 x0 x1 x2 x3
  y.2.1 * y.2.1 + y.2.2.1 * y.2.2.1 + y.2.2.2 * y.2.2.2

/-- Exact pairwise-variance identity for off-DC Walsh energy of a uniform coherent state
    `(a, a, a, a)` perturbed in the Time basis by integer truncation `(d0, d1, d2, d3)`. -/
theorem walsh_off_dc_energy_exact (a d0 d1 d2 d3 : Int) :
    walshOffDcEnergy (a + d0) (a + d1) (a + d2) (a + d3) =
      (d0 - d1) * (d0 - d1) + (d0 - d2) * (d0 - d2) + (d0 - d3) * (d0 - d3) +
      (d1 - d2) * (d1 - d2) + (d1 - d3) * (d1 - d3) + (d2 - d3) * (d2 - d3) := by
  unfold walshOffDcEnergy fwht4
  grind

/-- Single-lane integer truncation `d != 0` on a 1-sparse Walsh coherent state `(a, a, a, a)`
    strictly leaks exact energy `3 * d^2 > 0` into non-DC Walsh modes. -/
theorem walsh_single_truncation_decoheres (a d : Int) (hd : d ≠ 0) :
    walshOffDcEnergy (a + d) a a a = 3 * d * d ∧
    0 < walshOffDcEnergy (a + d) a a a := by
  have heq : walshOffDcEnergy (a + d) a a a = 3 * d * d := by
    unfold walshOffDcEnergy fwht4
    grind
  refine ⟨heq, ?_⟩
  rw [heq]
  have hsq : 0 < d * d := by
    by_cases hpos : 0 < d
    · exact Int.mul_pos hpos hpos
    · have hneg : 0 < -d := by omega
      have hmul := Int.mul_pos hneg hneg
      have : (-d) * (-d) = d * d := by grind
      omega
  rw [Int.mul_assoc]
  exact Int.mul_pos (by omega) hsq

/-- General Time-basis integer truncation strictly decoheres a 1-sparse Walsh state
    whenever any two lanes differ. -/
theorem walsh_general_perturbation_decoheres (a d0 d1 d2 d3 : Int) (hne : d0 ≠ d1) :
    0 < walshOffDcEnergy (a + d0) (a + d1) (a + d2) (a + d3) := by
  rw [walsh_off_dc_energy_exact]
  have h01 : 0 < (d0 - d1) * (d0 - d1) := by
    by_cases h : 0 < d0 - d1
    · exact Int.mul_pos h h
    · have hn : 0 < -(d0 - d1) := by omega
      have hm := Int.mul_pos hn hn
      have : (-(d0 - d1)) * (-(d0 - d1)) = (d0 - d1) * (d0 - d1) := by grind
      omega
  have hsq : ∀ t : Int, 0 ≤ t * t := fun t => by
    by_cases h : 0 ≤ t
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -t := by omega
      have hm := Int.mul_nonneg hn hn
      have : (-t) * (-t) = t * t := by grind
      omega
  have h02 := hsq (d0 - d2)
  have h03 := hsq (d0 - d3)
  have h12 := hsq (d1 - d2)
  have h13 := hsq (d1 - d3)
  have h23 := hsq (d2 - d3)
  omega

/-! ## Part III — Fiber-Entropy Collapse & Discrete Irreversibility -/

/-- Right-shift projection `x ↦ x / 2^s` collapses every distinct residue `r < 2^s`
    onto the exact same quotient `q` (fiber cardinality `2^s`). -/
theorem shift_projection_fiber_exact (q s r : Nat) (hr : r < 2 ^ s) :
    (q * 2 ^ s + r) / 2 ^ s = q := by
  have hpos : 0 < 2 ^ s := Nat.pos_of_ne_zero (by
    intro hz
    have := Nat.pow_pos (a := 2) (n := s) (by omega)
    omega)
  rw [Nat.mul_comm q (2 ^ s), Nat.mul_add_div hpos, Nat.div_eq_of_lt hr, Nat.add_zero]

/-- Dropping a prime slice `p` collapses `p` distinct coherent states onto the same residue mod `q`. -/
theorem adelic_drop_prime_collision (k q r : Nat) (hr : r < q) :
    (k * q + r) % q = r := by
  rw [Nat.mul_comm k q, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Fundamental irreversibility: whenever two distinct inputs collide in a projection fiber,
    NO inverse decoder exists without supplying extra seed bits. -/
theorem projection_no_lossless_inverse {α β : Type} (f : α → β) (x1 x2 : α)
    (hne : x1 ≠ x2) (hcol : f x1 = f x2) :
    ¬ ∃ (inv : β → α), inv (f x1) = x1 ∧ inv (f x2) = x2 := by
  intro ⟨inv, h1, h2⟩
  rw [hcol] at h1
  exact hne (h1.symm.trans h2)

/-- Concrete right-shift irreversibility witness: dropping even 1 bit makes recovery impossible. -/
theorem shift_drop_1bit_irreversible (q : Nat) :
    ¬ ∃ (inv : Nat → Nat),
      inv ((q * 2 + 0) / 2) = q * 2 + 0 ∧ inv ((q * 2 + 1) / 2) = q * 2 + 1 :=
  projection_no_lossless_inverse (fun x => x / 2) (q * 2 + 0) (q * 2 + 1) (by omega) (by omega)

/-! ## Part IV — Layer-3 Period Cancellation vs. Layer-4 Gauge Residue -/

/-- Layer-3 period exponent triples `(e_pi, e_l2, e_l3)` form an additive abelian group;
    inverse exponents cancel strictly to `(0, 0, 0)` with zero truncation error. -/
theorem period_exp_group_cancel (ePi eL2 eL3 : Int) :
    (ePi + (-ePi), eL2 + (-eL2), eL3 + (-eL3)) = (0, 0, 0) := by
  refine Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))

/-- Once a positive quantization or Layer-4 gauge residue bracket `err > 0` is introduced,
    any positive linear scaling preserves strict positivity (cannot be algebraically erased). -/
theorem gauge_bracket_monotone_pos (err scale : Int) (he : 0 < err) (hs : 0 < scale) :
    0 < scale * err :=
  Int.mul_pos hs he

end SeedDecoherence
