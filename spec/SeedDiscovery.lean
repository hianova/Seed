/-
  Seed.SeedDiscovery — Unsupervised Concept, Conservation Law & Conjecture Discovery
  ==================================================================================
  Standalone Pure-`Init` Lean 4 formalization (zero `import`, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero `set_option`,
  zero `unsafe`/`partial`/`extern`, zero `.olean`).

  Formalizes finite quotient maps `phi : Fin N -> Fin M`, exact lumpability,
  Joint MDL anti-constant and anti-identity vetoes, closure-error forced
  refinement, Moore bisimulation refinement closure, and constructive witnesses
  on 4-cell periodic Rule-184, 4-spin Ising anti-ferromagnetic shift, and a
  3-node frustrated transition graph (`H^1 != 0` obstruction).
-/

namespace SeedDiscovery

/-! ## Section 1: Finite Quotients, Lumpability & Image Cardinality -/

/-- Exact lumpability (dynamic commutation) of micro-transition `step` through
    quotient `phi` onto macro-transition `mStep`. -/
def IsLumpable {N M : Nat} (step : Fin N → Fin N) (phi : Fin N → Fin M)
    (mStep : Fin M → Fin M) : Prop :=
  ∀ s : Fin N, phi (step s) = mStep (phi s)

/-- Iterate an endomap `f : α → α` exactly `t` times. -/
def iterFn {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | t + 1, x => iterFn f t (f x)

/-- Exact lumpability commutes with arbitrarily many transition steps. -/
theorem lumpable_preserves_iter {N M : Nat}
    (step : Fin N → Fin N) (phi : Fin N → Fin M) (mStep : Fin M → Fin M)
    (h : IsLumpable step phi mStep) :
    ∀ (t : Nat) (s : Fin N), phi (iterFn step t s) = iterFn mStep t (phi s)
  | 0, _ => rfl
  | t + 1, s => by
    simp only [iterFn]
    rw [lumpable_preserves_iter step phi mStep h t (step s), h s]

/-- Conservation law: macro-dynamics is the identity map. -/
def IsConserved {N M : Nat} (step : Fin N → Fin N) (phi : Fin N → Fin M) : Prop :=
  IsLumpable step phi id

/-- Any conserved quotient remains invariant across all future steps. -/
theorem conserved_invariant_all_steps {N M : Nat}
    (step : Fin N → Fin N) (phi : Fin N → Fin M)
    (h : IsConserved step phi) (t : Nat) (s : Fin N) :
    phi (iterFn step t s) = phi s := by
  have hid : ∀ (k : Nat) (y : Fin M), iterFn id k y = y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; exact ih y
  rw [lumpable_preserves_iter step phi id h t s, hid t (phi s)]

/-- Z2 symmetry: macro-dynamics is an involution with at least one non-fixed point. -/
def IsZ2Involution {M : Nat} (mStep : Fin M → Fin M) : Prop :=
  (∀ y : Fin M, mStep (mStep y) = y) ∧ (∃ y : Fin M, mStep y ≠ y)

/-- A Z2-symmetric quotient returns to its original class after two steps. -/
theorem z2_symmetry_period2 {N M : Nat}
    (step : Fin N → Fin N) (phi : Fin N → Fin M) (mStep : Fin M → Fin M)
    (hl : IsLumpable step phi mStep) (hz : IsZ2Involution mStep) (s : Fin N) :
    phi (step (step s)) = phi s := by
  rw [hl (step s), hl s, hz.1 (phi s)]

/-- Recursive membership test: does some `s < k` satisfy `phi s = y`? -/
def hitBelow {N M : Nat} (phi : Fin N → Fin M) (y : Fin M) :
    (k : Nat) → k ≤ N → Bool
  | 0, _ => false
  | k + 1, hk =>
    if phi ⟨k, hk⟩ = y then true
    else hitBelow phi y k (Nat.le_of_succ_le hk)

/-- Recursive counter for distinct image values below `m`. -/
def countHitsBelow {N M : Nat} (phi : Fin N → Fin M) :
    (m : Nat) → m ≤ M → Nat
  | 0, _ => 0
  | m + 1, hm =>
    (if hitBelow phi ⟨m, hm⟩ N (Nat.le_refl N) then 1 else 0) +
    countHitsBelow phi m (Nat.le_of_succ_le hm)

/-- Exact image cardinality `|Im(phi)|` of a finite quotient map. -/
def imCard {N M : Nat} (phi : Fin N → Fin M) : Nat :=
  countHitsBelow phi M (Nat.le_refl M)

/-- A quotient is non-trivial iff its image sits strictly inside `(1, N)`. -/
def IsNonTrivial {N M : Nat} (phi : Fin N → Fin M) : Prop :=
  1 < imCard phi ∧ imCard phi < N

/-- A quotient is constant-like iff its image has at most one class. -/
def IsConstantLike {N M : Nat} (phi : Fin N → Fin M) : Prop :=
  imCard phi ≤ 1

/-- A quotient is identity-like iff every state sits in its own class. -/
def IsIdentityLike {N M : Nat} (phi : Fin N → Fin M) : Prop :=
  N ≤ imCard phi

/-! ## Section 2: Exact Joint MDL & Anti-Constant / Anti-Identity Vetoes -/

/-- Unconditional two-part Joint MDL description length (in bits). -/
def jointMDLCost (modelBits macroBits fiberBits closureErrBits N : Nat) : Nat :=
  modelBits + macroBits + (fiberBits + closureErrBits) * N

/-- Raw state-transition table cost (`rawBits` per state across `N` states). -/
def rawTableCost (rawBits N : Nat) : Nat :=
  rawBits * N

/-- Effective model cost includes a 1-bit non-empty selector overhead. -/
def effectiveModelCost (modelBits : Nat) : Nat :=
  modelBits + 1

/-- Exact Joint MDL total cost enforcing the anti-constant and anti-identity
    triviality boundaries. -/
def discoveryCost (rawBits imC modelBits macroBits fiberBits closureErrBits N : Nat) : Nat :=
  if imC ≤ 1 then
    rawBits * N + effectiveModelCost modelBits
  else if N ≤ imC then
    rawBits * N + effectiveModelCost modelBits + macroBits
  else
    effectiveModelCost modelBits + macroBits + (fiberBits + closureErrBits) * N

/-- Signed Joint MDL gain: positive iff the discovered quotient strictly
    compresses the transition system relative to the raw table baseline. -/
def discoveryGain (rawBits imC modelBits macroBits fiberBits closureErrBits N : Nat) : Int :=
  (rawTableCost rawBits N : Int) -
  (discoveryCost rawBits imC modelBits macroBits fiberBits closureErrBits N : Int)

/-- Information-theoretic anti-constant bound: if a quotient leaves full
    microstate uncertainty (`rawBits ≤ fiberBits`), raw Joint MDL cannot gain. -/
theorem anti_constant_intrinsic
    (rawBits modelBits macroBits fiberBits closureErrBits N : Nat)
    (hf : rawBits ≤ fiberBits) :
    (rawTableCost rawBits N : Int) -
      (jointMDLCost modelBits macroBits fiberBits closureErrBits N : Int) ≤ 0 := by
  unfold rawTableCost jointMDLCost
  have hle : rawBits * N ≤ (fiberBits + closureErrBits) * N :=
    Nat.mul_le_mul_right N (Nat.le_trans hf (Nat.le_add_right fiberBits closureErrBits))
  omega

/-- Information-theoretic anti-identity bound: if the macro-transition table
    is at least as large as the raw table (`rawBits * N ≤ macroBits`), raw
    Joint MDL cannot gain. -/
theorem anti_identity_intrinsic
    (rawBits modelBits macroBits fiberBits closureErrBits N : Nat)
    (hm : rawBits * N ≤ macroBits) :
    (rawTableCost rawBits N : Int) -
      (jointMDLCost modelBits macroBits fiberBits closureErrBits N : Int) ≤ 0 := by
  unfold rawTableCost jointMDLCost
  omega

/-- Anti-constant veto: `|Im(phi)| = 1` implies `discoveryGain <= 0`. -/
theorem anti_constant_veto
    (rawBits imC modelBits macroBits fiberBits closureErrBits N : Nat)
    (hc : imC = 1) :
    discoveryGain rawBits imC modelBits macroBits fiberBits closureErrBits N ≤ 0 := by
  unfold discoveryGain discoveryCost rawTableCost effectiveModelCost
  subst hc
  simp only [Nat.le_refl, ite_true]
  omega

/-- Anti-constant veto generalized to `|Im(phi)| ≤ 1`. -/
theorem anti_constant_like_veto
    {N M : Nat} (phi : Fin N → Fin M)
    (rawBits modelBits macroBits fiberBits closureErrBits : Nat)
    (hc : IsConstantLike phi) :
    discoveryGain rawBits (imCard phi) modelBits macroBits fiberBits closureErrBits N ≤ 0 := by
  unfold discoveryGain discoveryCost rawTableCost effectiveModelCost
  unfold IsConstantLike at hc
  simp only [hc, ite_true]
  omega

/-- Anti-identity veto: `|Im(phi)| = N` implies `discoveryGain <= 0`. -/
theorem anti_identity_veto
    (rawBits imC modelBits macroBits fiberBits closureErrBits N : Nat)
    (hi : imC = N) :
    discoveryGain rawBits imC modelBits macroBits fiberBits closureErrBits N ≤ 0 := by
  unfold discoveryGain discoveryCost rawTableCost effectiveModelCost
  subst hi
  by_cases h1 : imC ≤ 1
  · simp only [h1, ite_true]
    omega
  · simp only [h1, ite_false, Nat.le_refl, ite_true]
    omega

/-- Anti-identity veto generalized to `N ≤ |Im(phi)|`. -/
theorem anti_identity_like_veto
    {N M : Nat} (phi : Fin N → Fin M)
    (rawBits modelBits macroBits fiberBits closureErrBits : Nat)
    (hi : IsIdentityLike phi) :
    discoveryGain rawBits (imCard phi) modelBits macroBits fiberBits closureErrBits N ≤ 0 := by
  unfold discoveryGain discoveryCost rawTableCost effectiveModelCost
  unfold IsIdentityLike at hi
  by_cases h1 : imCard phi ≤ 1
  · simp only [h1, ite_true]
    omega
  · simp only [h1, ite_false, hi, ite_true]
    omega

/-- Exact interior window: strictly positive discovery gain forces
    `1 < |Im(phi)| < N`. -/
theorem positive_gain_implies_interior
    (rawBits imC modelBits macroBits fiberBits closureErrBits N : Nat)
    (hpos : 0 < discoveryGain rawBits imC modelBits macroBits fiberBits closureErrBits N) :
    1 < imC ∧ imC < N := by
  constructor
  · by_cases h1 : imC ≤ 1
    · exfalso
      unfold discoveryGain discoveryCost rawTableCost effectiveModelCost at hpos
      simp only [h1, ite_true] at hpos
      omega
    · omega
  · by_cases h2 : N ≤ imC
    · exfalso
      have hbad :
          discoveryGain rawBits imC modelBits macroBits fiberBits closureErrBits N ≤ 0 := by
        unfold discoveryGain discoveryCost rawTableCost effectiveModelCost
        by_cases h1 : imC ≤ 1
        · simp only [h1, ite_true]; omega
        · simp only [h1, ite_false, h2, ite_true]; omega
      omega
    · omega

/-! ## Section 3: Closure Error & Moore Bisimulation Refinement Closure -/

/-- A closure error (two states in the same fiber mapping to distinct next
    fibers) mathematically rules out ANY macro-dynamics `mStep` making `phi`
    lumpable — forcing a hidden coordinate / class refinement. -/
theorem closure_error_forces_hidden_coordinate
    {N M : Nat} (step : Fin N → Fin N) (phi : Fin N → Fin M)
    (s1 s2 : Fin N)
    (heq : phi s1 = phi s2)
    (hneq : phi (step s1) ≠ phi (step s2)) :
    ¬ ∃ mStep : Fin M → Fin M, IsLumpable step phi mStep := by
  intro hex
  rcases hex with ⟨mStep, hl⟩
  have h1 : phi (step s1) = mStep (phi s1) := hl s1
  have h2 : phi (step s2) = mStep (phi s2) := hl s2
  rw [h1, h2, heq] at hneq
  exact hneq rfl

/-- Partition refinement relation: `phiFine` distinguishes every pair that
    `phiCoarse` distinguishes. -/
def IsRefinement {N M1 M2 : Nat}
    (phiFine : Fin N → Fin M1) (phiCoarse : Fin N → Fin M2) : Prop :=
  ∀ s1 s2 : Fin N, phiFine s1 = phiFine s2 → phiCoarse s1 = phiCoarse s2

/-- Any lumpable refinement of `phi` must separate any closure-error witness
    pair `(s1, s2)` of `phi`. -/
theorem closure_error_forces_refinement
    {N M M2 : Nat} (step : Fin N → Fin N)
    (phi : Fin N → Fin M) (psi : Fin N → Fin M2)
    (s1 s2 : Fin N)
    (hneq : phi (step s1) ≠ phi (step s2))
    (href : IsRefinement psi phi)
    (hlump : ∃ mStep : Fin M2 → Fin M2, IsLumpable step psi mStep) :
    psi s1 ≠ psi s2 := by
  intro hpeq
  rcases hlump with ⟨mStep, hl⟩
  have hstep_eq : psi (step s1) = psi (step s2) := by
    rw [hl s1, hl s2, hpeq]
  have hphi_eq : phi (step s1) = phi (step s2) := href (step s1) (step s2) hstep_eq
  exact hneq hphi_eq

/-- One step of Moore partition refinement: encode `(phi s, phi (step s))`
    into `Fin (M * M)`. -/
def refineStep {N M : Nat} (step : Fin N → Fin N) (phi : Fin N → Fin M)
    (s : Fin N) : Fin (M * M) :=
  ⟨(phi s).val * M + (phi (step s)).val, by
    have ha : (phi s).val < M := (phi s).isLt
    have hb : (phi (step s)).val < M := (phi (step s)).isLt
    have hmul : (phi s).val * M + M ≤ M * M := by
      have hsucc : ((phi s).val + 1) * M ≤ M * M := Nat.mul_le_mul_right M ha
      rw [Nat.add_mul, Nat.one_mul] at hsucc
      exact hsucc
    omega⟩

/-- Helper: injectivity of base-`M` pair packing `a * M + b`. -/
private theorem pair_pack_eq {M a1 b1 a2 b2 : Nat}
    (hb1 : b1 < M) (hb2 : b2 < M)
    (h : a1 * M + b1 = a2 * M + b2) :
    a1 = a2 ∧ b1 = b2 := by
  have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le b1) hb1
  have hd : (a1 * M + b1) / M = (a2 * M + b2) / M := by rw [h]
  have hm : (a1 * M + b1) % M = (a2 * M + b2) % M := by rw [h]
  have hd1 : (a1 * M + b1) / M = a1 := by
    rw [Nat.mul_comm a1 M, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hb1, Nat.add_zero]
  have hd2 : (a2 * M + b2) / M = a2 := by
    rw [Nat.mul_comm a2 M, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hb2, Nat.add_zero]
  have hm1 : (a1 * M + b1) % M = b1 := by
    rw [Nat.mul_comm a1 M, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1]
  have hm2 : (a2 * M + b2) % M = b2 := by
    rw [Nat.mul_comm a2 M, Nat.mul_add_mod, Nat.mod_eq_of_lt hb2]
  constructor
  · omega
  · omega

/-- One Moore refinement step always refines its input quotient. -/
theorem refineStep_refines {N M : Nat} (step : Fin N → Fin N) (phi : Fin N → Fin M) :
    IsRefinement (refineStep step phi) phi := by
  intro s1 s2 h
  have hv : (phi s1).val * M + (phi (step s1)).val =
            (phi s2).val * M + (phi (step s2)).val := congrArg Fin.val h
  have hp := pair_pack_eq (phi (step s1)).isLt (phi (step s2)).isLt hv
  exact Fin.ext hp.1

/-- Maximality / coarsest-closure step: ANY lumpable refinement `psi` of `phi`
    also refines `refineStep step phi`. -/
theorem refineStep_preserves_lumpable_refinement {N M M2 : Nat}
    (step : Fin N → Fin N) (phi : Fin N → Fin M) (psi : Fin N → Fin M2)
    (href : IsRefinement psi phi)
    (hlump : ∃ mStep : Fin M2 → Fin M2, IsLumpable step psi mStep) :
    IsRefinement psi (refineStep step phi) := by
  intro s1 s2 hpsi
  rcases hlump with ⟨mStep, hl⟩
  have hcur : phi s1 = phi s2 := href s1 s2 hpsi
  have hstep_psi : psi (step s1) = psi (step s2) := by
    rw [hl s1, hl s2, hpsi]
  have hnxt : phi (step s1) = phi (step s2) := href (step s1) (step s2) hstep_psi
  apply Fin.ext
  change (phi s1).val * M + (phi (step s1)).val = (phi s2).val * M + (phi (step s2)).val
  rw [hcur, hnxt]

/-- Exact coarsest bisimulation closure predicate: `phi` is lumpable and every
    other lumpable refinement of `base` refines `phi`. -/
def IsCoarsestLumpableRefinement {N M M0 : Nat}
    (step : Fin N → Fin N) (base : Fin N → Fin M0) (phi : Fin N → Fin M) : Prop :=
  IsRefinement phi base ∧
  (∃ mStep : Fin M → Fin M, IsLumpable step phi mStep) ∧
  (∀ {M2 : Nat} (psi : Fin N → Fin M2),
    IsRefinement psi base →
    (∃ mStep2 : Fin M2 → Fin M2, IsLumpable step psi mStep2) →
    IsRefinement psi phi)

/-- Iterated Moore partition refinement capacity bound `M^(2^k)`. -/
def refineCap (M : Nat) : Nat → Nat
  | 0 => M
  | k + 1 => refineCap M k * refineCap M k

/-- Iterated Moore partition refinement of depth `k`. -/
def refineIter {N M : Nat} (step : Fin N → Fin N) (phi : Fin N → Fin M) :
    (k : Nat) → Fin N → Fin (refineCap M k)
  | 0 => phi
  | k + 1 => refineStep step (refineIter step phi k)

/-- Every lumpable refinement of `phi` refines `refineIter step phi k` for
    every depth `k`. -/
theorem refineIter_preserves_lumpable_refinement {N M M2 : Nat}
    (step : Fin N → Fin N) (phi : Fin N → Fin M) (psi : Fin N → Fin M2)
    (href : IsRefinement psi phi)
    (hlump : ∃ mStep : Fin M2 → Fin M2, IsLumpable step psi mStep) :
    ∀ k : Nat, IsRefinement psi (refineIter step phi k)
  | 0 => href
  | k + 1 =>
    refineStep_preserves_lumpable_refinement step (refineIter step phi k) psi
      (refineIter_preserves_lumpable_refinement step phi psi href hlump k) hlump

/-- Every depth `k` of Moore refinement refines the starting partition `phi`. -/
theorem refineIter_refines_base {N M : Nat}
    (step : Fin N → Fin N) (phi : Fin N → Fin M) :
    ∀ k : Nat, IsRefinement (refineIter step phi k) phi
  | 0 => fun _ _ h => h
  | k + 1 => fun s1 s2 h =>
    refineIter_refines_base step phi k s1 s2
      (refineStep_refines step (refineIter step phi k) s1 s2 h)

/-- A Moore fixed point (zero closure error) combined with preservation of all
    lumpable refinements yields the exact coarsest lumpable refinement. -/
theorem moore_fixed_point_is_coarsest {N M0 : Nat}
    (step : Fin N → Fin N) (base : Fin N → Fin M0) (k : Nat)
    (hlump : ∃ mStep : Fin (refineCap M0 k) → Fin (refineCap M0 k),
      IsLumpable step (refineIter step base k) mStep) :
    IsCoarsestLumpableRefinement step base (refineIter step base k) := by
  refine ⟨refineIter_refines_base step base k, hlump, ?_⟩
  intro M2 psi href hpsi_lump
  exact refineIter_preserves_lumpable_refinement step base psi href hpsi_lump k

/-! ## Section 4: Constructive Witnesses -/

/-- Exact 4-bit popcount returning `Fin 5`. -/
def popcount4 (s : Fin 16) : Fin 5 :=
  let v := s.val
  let c := (v % 2) + ((v / 2) % 2) + ((v / 4) % 2) + ((v / 8) % 2)
  ⟨c, by omega⟩

/-- 4-cell periodic Rule-184 elementary cellular automaton (`184 = 0b10111000`). -/
def rule184Step4 (s : Fin 16) : Fin 16 :=
  let v := s.val
  let b0 := v % 2
  let b1 := (v / 2) % 2
  let b2 := (v / 4) % 2
  let b3 := (v / 8) % 2
  let n0 := (184 / 2 ^ (4 * b1 + 2 * b0 + b3)) % 2
  let n1 := (184 / 2 ^ (4 * b2 + 2 * b1 + b0)) % 2
  let n2 := (184 / 2 ^ (4 * b3 + 2 * b2 + b1)) % 2
  let n3 := (184 / 2 ^ (4 * b0 + 2 * b3 + b2)) % 2
  ⟨n0 + 2 * n1 + 4 * n2 + 8 * n3, by omega⟩

/-- Witness 1a: Rule-184 conserves 4-cell particle count exactly. -/
theorem rule184_conserves_popcount :
    IsConserved rule184Step4 popcount4 := by
  unfold IsConserved IsLumpable
  decide

/-- Witness 1b: 4-cell popcount quotient is strictly non-trivial (`|Im| = 5`). -/
theorem popcount4_imcard_eq5 : imCard popcount4 = 5 := by
  decide

/-- Witness 1c: 4-cell popcount sits in the strict interior `(1, 16)`. -/
theorem popcount4_nontrivial : IsNonTrivial popcount4 := by
  unfold IsNonTrivial
  rw [popcount4_imcard_eq5]
  decide

/-- Witness 1d: Rule-184 particle count achieves positive Joint MDL gain. -/
theorem rule184_positive_mdl_gain :
    0 < discoveryGain 4 (imCard popcount4) 4 1 2 0 16 := by
  rw [popcount4_imcard_eq5]
  decide

/-- Bad candidate quotient on Rule-184: single least-significant bit. -/
def lsb4 (s : Fin 16) : Fin 2 :=
  ⟨s.val % 2, by omega⟩

/-- Witness 1e: `lsb4` fails closure on Rule-184 and cannot admit any
    macro-dynamics (`0 = 0b0000` -> `0`, `2 = 0b0010` -> `1`). -/
theorem rule184_lsb_not_lumpable :
    ¬ ∃ mStep : Fin 2 → Fin 2, IsLumpable rule184Step4 lsb4 mStep :=
  closure_error_forces_hidden_coordinate rule184Step4 lsb4 ⟨0, by decide⟩ ⟨2, by decide⟩
    (by decide) (by decide)

/-- 4-spin Ising anti-ferromagnetic shift: `rotl4(~s & 15, 1)`. -/
def isingStep4 (s : Fin 16) : Fin 16 :=
  let inv := 15 - s.val
  ⟨((inv * 2) + (inv / 8)) % 16, by omega⟩

/-- Ising magnetization class flip: `y ↦ 4 - y` (equivariant to `m ↦ -m`). -/
def isingFlipMacro (y : Fin 5) : Fin 5 :=
  ⟨4 - y.val, by omega⟩

/-- Witness 2a: 4-spin Ising is exactly lumpable onto `isingFlipMacro`. -/
theorem ising_lumpable_flip :
    IsLumpable isingStep4 popcount4 isingFlipMacro := by
  unfold IsLumpable
  decide

/-- Witness 2b: `isingFlipMacro` is a non-trivial Z2 involution. -/
theorem ising_macro_is_z2 : IsZ2Involution isingFlipMacro := by
  unfold IsZ2Involution
  constructor
  · decide
  · exact ⟨⟨0, by decide⟩, by decide⟩

/-- 4-spin magnetization parity quotient (`popcount4 mod 2`). -/
def isingParity4 (s : Fin 16) : Fin 2 :=
  ⟨(popcount4 s).val % 2, Nat.mod_lt _ (by decide)⟩

/-- Witness 2c: 4-spin Ising strictly conserves magnetization parity. -/
theorem ising_conserves_parity :
    IsConserved isingStep4 isingParity4 := by
  unfold IsConserved IsLumpable
  decide

/-- Frustrated 3-cycle transition system `0 -> 1 -> 2 -> 0`. -/
def cycle3Step (s : Fin 3) : Fin 3 :=
  ⟨(s.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

/-- Z2 coboundary condition for a frustrated triangle `(d01=1, d12=1, d20=1)`. -/
def IsTrivialFrustratedCoboundary (g : Fin 3 → Fin 2) : Prop :=
  ((g ⟨0, by decide⟩).val + (g ⟨1, by decide⟩).val) % 2 = 1 ∧
  ((g ⟨1, by decide⟩).val + (g ⟨2, by decide⟩).val) % 2 = 1 ∧
  ((g ⟨2, by decide⟩).val + (g ⟨0, by decide⟩).val) % 2 = 1

/-- Witness 3a: The frustrated 3-node Z2 cochain has non-zero H^1 obstruction:
    no global potential `g : Fin 3 -> Fin 2` trivializes all three edges. -/
theorem frustrated_triangle_h1_nonzero :
    ¬ ∃ g : Fin 3 → Fin 2, IsTrivialFrustratedCoboundary g := by
  intro hex
  rcases hex with ⟨g, h01, h12, h20⟩
  have hg0 : (g ⟨0, by decide⟩).val < 2 := (g ⟨0, by decide⟩).isLt
  have hg1 : (g ⟨1, by decide⟩).val < 2 := (g ⟨1, by decide⟩).isLt
  have hg2 : (g ⟨2, by decide⟩).val < 2 := (g ⟨2, by decide⟩).isLt
  omega

/-- Witness 3b: No non-trivial 2-class quotient of the 3-cycle can conserve
    its class (`0 -> 1 -> 2 -> 0` forces every 2-class map to be constant). -/
theorem cycle3_no_nontrivial_conserved_2class :
    ¬ ∃ phi : Fin 3 → Fin 2, IsConserved cycle3Step phi ∧ IsNonTrivial phi := by
  intro hex
  rcases hex with ⟨phi, hcons, hnt⟩
  have h01 : phi ⟨1, by decide⟩ = phi ⟨0, by decide⟩ := hcons ⟨0, by decide⟩
  have h12 : phi ⟨2, by decide⟩ = phi ⟨1, by decide⟩ := hcons ⟨1, by decide⟩
  have h20 : phi ⟨2, by decide⟩ = phi ⟨0, by decide⟩ := h12.trans h01
  have hconst : imCard phi ≤ 1 := by
    have hv0 : (phi ⟨0, by decide⟩).val < 2 := (phi ⟨0, by decide⟩).isLt
    change (if hitBelow phi ⟨1, by decide⟩ 3 (Nat.le_refl 3) then 1 else 0) +
           ((if hitBelow phi ⟨0, by decide⟩ 3 (Nat.le_refl 3) then 1 else 0) + 0) ≤ 1
    have hhit : ∀ y : Fin 2,
        hitBelow phi y 3 (Nat.le_refl 3) = decide (phi ⟨0, by decide⟩ = y) := by
      intro y
      dsimp only [hitBelow]
      rw [h20, h01]
      by_cases h : phi ⟨0, by decide⟩ = y
      · simp only [h, ite_true, decide_true]
      · simp only [h, ite_false, decide_false]
    rw [hhit ⟨1, by decide⟩, hhit ⟨0, by decide⟩]
    by_cases he : (phi ⟨0, by decide⟩).val = 0
    · have h0eq : phi ⟨0, by decide⟩ = ⟨0, by decide⟩ := Fin.ext he
      rw [h0eq]
      decide
    · have h1eq : phi ⟨0, by decide⟩ = ⟨1, by decide⟩ := Fin.ext (by
        change (phi ⟨0, by decide⟩).val = 1
        omega)
      rw [h1eq]
      decide
  have hgt : 1 < imCard phi := hnt.1
  omega

/-! ## Section 5: Unified Discovery Capstone -/

/-- Unified capstone assembling the anti-constant veto, anti-identity veto,
    interior MDL window, closure-error forced refinement, Rule-184 particle
    conservation, Ising Z2 involution + parity conservation, and frustrated
    3-node `H^1 != 0` obstruction. -/
theorem discovery_capstone :
    (∀ rawBits modelBits macroBits fiberBits closureErrBits N : Nat,
      discoveryGain rawBits 1 modelBits macroBits fiberBits closureErrBits N ≤ 0) ∧
    (∀ rawBits modelBits macroBits fiberBits closureErrBits N : Nat,
      discoveryGain rawBits N modelBits macroBits fiberBits closureErrBits N ≤ 0) ∧
    (∀ rawBits imC modelBits macroBits fiberBits closureErrBits N : Nat,
      0 < discoveryGain rawBits imC modelBits macroBits fiberBits closureErrBits N →
      1 < imC ∧ imC < N) ∧
    IsConserved rule184Step4 popcount4 ∧
    IsNonTrivial popcount4 ∧
    (¬ ∃ mStep : Fin 2 → Fin 2, IsLumpable rule184Step4 lsb4 mStep) ∧
    IsLumpable isingStep4 popcount4 isingFlipMacro ∧
    IsZ2Involution isingFlipMacro ∧
    IsConserved isingStep4 isingParity4 ∧
    (¬ ∃ g : Fin 3 → Fin 2, IsTrivialFrustratedCoboundary g) ∧
    (¬ ∃ phi : Fin 3 → Fin 2, IsConserved cycle3Step phi ∧ IsNonTrivial phi) :=
  ⟨fun rawBits modelBits macroBits fiberBits closureErrBits N =>
      anti_constant_veto rawBits 1 modelBits macroBits fiberBits closureErrBits N rfl,
   fun rawBits modelBits macroBits fiberBits closureErrBits N =>
      anti_identity_veto rawBits N modelBits macroBits fiberBits closureErrBits N rfl,
   positive_gain_implies_interior,
   rule184_conserves_popcount,
   popcount4_nontrivial,
   rule184_lsb_not_lumpable,
   ising_lumpable_flip,
   ising_macro_is_z2,
   ising_conserves_parity,
   frustrated_triangle_h1_nonzero,
   cycle3_no_nontrivial_conserved_2class⟩

end SeedDiscovery
