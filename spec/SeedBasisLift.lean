/- SPDX-License-Identifier: MIT -/
/-
  Seed.SeedBasisLift — Pure-Init Lean 4 Formalization of
  Obstruction-Driven Automatic Basis Discovery (Seed v4.0, Pillar 5)
  ==============================================================================
  Standalone Pure-`Init` (0 `import`, 0 `sorry`, 0 `axiom`, 0 `native_decide`,
  0 `set_option`, 0 `.olean`).

  Core Theorems:
    1. `axis_box_cannot_separate_parity`
       No separable single-axis predicate `(fx x && fy y)` — and hence no
       axis-aligned interval box `[lx, hx] × [ly, hy]` — separates XOR/mod-2
       parity `((x + y) % 2 = 0)` on `Fin 2 × Fin 2`.
    2. `axis_box_cannot_separate_diagonal`
       No axis-aligned box separates the diagonal half-space `x + y ≤ 2` on
       `Fin 3 × Fin 3` without dropping corners `(2, 0)` / `(0, 2)` or
       admitting `(2, 2)`.
    3. `lifted_basis_separates_parity`
       The lifted parity feature `((x ^^^ y) &&& 1) == 0` separates parity
       exactly on all of `Fin 2 × Fin 2` (0 false positives, 0 false negatives).
    4. `lifted_basis_separates_diagonal`
       The lifted diagonal-sum feature `x + y ≤ 2` separates the diagonal
       half-space exactly on all of `Fin 3 × Fin 3`.
    5. `basis_lift_mdl_strict_drop`
       Under an additive MDL cost (`description bits + residual_errors * w`),
       lifting out of an obstructed axis-aligned basis strictly reduces MDL.
-/

namespace SeedBasisLift

/-! ## Part I — Axis-Aligned Box Model & Target Invariants -/

/-- A 1D closed interval `[lo, hi]` on `Nat`. -/
structure Interval1D where
  lo : Nat
  hi : Nat

def Interval1D.contains (iv : Interval1D) (v : Nat) : Bool :=
  (iv.lo <= v) && (v <= iv.hi)

/-- An axis-aligned 2D box formed by two independent 1D intervals. -/
structure AxisBox2D where
  ix : Interval1D
  iy : Interval1D

def AxisBox2D.contains (b : AxisBox2D) (x y : Nat) : Bool :=
  b.ix.contains x && b.iy.contains y

/-- Parity target on `Fin 2 × Fin 2`: `(x + y) % 2 = 0`. -/
def parityTarget (x y : Fin 2) : Bool :=
  ((x.val + y.val) % 2) == 0

/-- Diagonal target on `Fin 3 × Fin 3`: `x + y ≤ 2`. -/
def diagTarget (x y : Fin 3) : Bool :=
  x.val + y.val <= 2

/-- Quadratic norm target on `Fin 3 × Fin 3`: `x^2 + y^2 ≤ 4`. -/
def normTarget (x y : Fin 3) : Bool :=
  x.val * x.val + y.val * y.val <= 4

/-! ## Part II — Axis-Aligned Obstruction Theorems -/

/-- General rank-1 obstruction: no product predicate `fx x && fy y`
    separates `((x + y) % 2 = 0)` on `Fin 2 × Fin 2`. -/
theorem axis_box_cannot_separate_parity :
    ¬ ∃ (fx fy : Fin 2 → Bool),
        ∀ (x y : Fin 2), (fx x && fy y) = parityTarget x y := by
  intro ⟨fx, fy, h⟩
  have h00 : (fx ⟨0, by decide⟩ && fy ⟨0, by decide⟩) = true := by
    simpa [parityTarget] using h ⟨0, by decide⟩ ⟨0, by decide⟩
  have h11 : (fx ⟨1, by decide⟩ && fy ⟨1, by decide⟩) = true := by
    simpa [parityTarget] using h ⟨1, by decide⟩ ⟨1, by decide⟩
  have h01 : (fx ⟨0, by decide⟩ && fy ⟨1, by decide⟩) = false := by
    simpa [parityTarget] using h ⟨0, by decide⟩ ⟨1, by decide⟩
  cases hx0 : fx ⟨0, by decide⟩ <;> cases hy1 : fy ⟨1, by decide⟩ <;>
    cases hx1 : fx ⟨1, by decide⟩ <;> cases hy0 : fy ⟨0, by decide⟩ <;>
    simp_all

/-- Corollary specialized to closed 1D interval boxes `AxisBox2D`. -/
theorem axis_interval_cannot_separate_parity :
    ¬ ∃ (b : AxisBox2D),
        ∀ (x y : Fin 2), b.contains x.val y.val = parityTarget x y := by
  intro ⟨b, h⟩
  apply axis_box_cannot_separate_parity
  refine ⟨fun x => b.ix.contains x.val, fun y => b.iy.contains y.val, ?_⟩
  intro x y
  exact h x y

/-- Corner-admissibility obstruction: any separable predicate (in particular
    any axis-aligned box) that keeps corners `(2, 0)` and `(0, 2)` MUST also
    admit `(2, 2)`, violating `x + y ≤ 2`. -/
theorem axis_box_diagonal_must_drop_or_leak
    (fx fy : Fin 3 → Bool)
    (h20 : (fx ⟨2, by decide⟩ && fy ⟨0, by decide⟩) = true)
    (h02 : (fx ⟨0, by decide⟩ && fy ⟨2, by decide⟩) = true) :
    (fx ⟨2, by decide⟩ && fy ⟨2, by decide⟩) = true := by
  cases hx2 : fx ⟨2, by decide⟩ <;> cases hy2 : fy ⟨2, by decide⟩ <;>
    cases hy0 : fy ⟨0, by decide⟩ <;> cases hx0 : fx ⟨0, by decide⟩ <;>
    simp_all

/-- Diagonal obstruction theorem: no axis-aligned box (or separable rank-1
    predicate) separates `x + y ≤ 2` on `Fin 3 × Fin 3` without dropping
    corners `(2, 0)` / `(0, 2)` or admitting `(2, 2)`. -/
theorem axis_box_cannot_separate_diagonal :
    ¬ ∃ (b : AxisBox2D),
        (b.contains 2 0 = true ∧ b.contains 0 2 = true ∧ b.contains 2 2 = false) := by
  intro ⟨b, h20, h02, h22⟩
  have hleak : (b.ix.contains 2 && b.iy.contains 2) = true :=
    axis_box_diagonal_must_drop_or_leak
      (fun x => b.ix.contains x.val) (fun y => b.iy.contains y.val) h20 h02
  have h22' : (b.ix.contains 2 && b.iy.contains 2) = false := h22
  simp_all

/-- Stronger functional form for `diagTarget` over all of `Fin 3 × Fin 3`. -/
theorem axis_box_cannot_match_diag_target :
    ¬ ∃ (fx fy : Fin 3 → Bool),
        ∀ (x y : Fin 3), (fx x && fy y) = diagTarget x y := by
  intro ⟨fx, fy, h⟩
  have h20 : (fx ⟨2, by decide⟩ && fy ⟨0, by decide⟩) = true := by
    simpa [diagTarget] using h ⟨2, by decide⟩ ⟨0, by decide⟩
  have h02 : (fx ⟨0, by decide⟩ && fy ⟨2, by decide⟩) = true := by
    simpa [diagTarget] using h ⟨0, by decide⟩ ⟨2, by decide⟩
  have h22 : (fx ⟨2, by decide⟩ && fy ⟨2, by decide⟩) = false := by
    simpa [diagTarget] using h ⟨2, by decide⟩ ⟨2, by decide⟩
  have hleak := axis_box_diagonal_must_drop_or_leak fx fy h20 h02
  simp_all

/-! ## Part III — Lifted Basis Separability Theorems -/

/-- Lifted XOR-parity feature `ψ_parity(x, y) := ((x ^ y) & 1) == 0`. -/
def parityLift (x y : Fin 2) : Bool :=
  ((x.val ^^^ y.val) &&& 1) == 0

/-- Lifted diagonal-sum feature `ψ_diag(x, y) := (x + y) ≤ 2`. -/
def diagLift (x y : Fin 3) : Bool :=
  x.val + y.val <= 2

/-- Lifted quadratic-norm feature `ψ_norm(x, y) := x^2 + y^2 ≤ 4`. -/
def normLift (x y : Fin 3) : Bool :=
  x.val * x.val + y.val * y.val <= 4

/-- The lifted XOR-parity feature exactly separates `((x + y) % 2 = 0)` on `Fin 2 × Fin 2`. -/
theorem lifted_basis_separates_parity :
    ∀ (x y : Fin 2), parityLift x y = parityTarget x y := by
  intro x y
  revert x y
  decide

/-- The lifted diagonal-sum feature exactly separates `x + y ≤ 2` on `Fin 3 × Fin 3`. -/
theorem lifted_basis_separates_diagonal :
    ∀ (x y : Fin 3), diagLift x y = diagTarget x y := by
  intro x y
  rfl

/-- The lifted quadratic-norm feature exactly separates `x^2 + y^2 ≤ 4` on `Fin 3 × Fin 3`. -/
theorem lifted_basis_separates_norm :
    ∀ (x y : Fin 3), normLift x y = normTarget x y := by
  intro x y
  rfl

/-! ## Part IV — Strict MDL Drop Under Basis Lift -/

/-- Total Minimum Description Length (bits): hypothesis description length
    plus `residualErrs` unblocked scars/misclassifications weighted at `errWeight`. -/
def mdlTotal (descBits residualErrs errWeight : Nat) : Nat :=
  descBits + residualErrs * errWeight

/-- General basis-lift MDL strict-drop theorem: if the base axis-aligned
    hypothesis leaves at least one residual error (`baseErr ≥ 1`) and the lifted
    feature has strictly lower description cost than `baseDesc + errWeight`,
    then lifting strictly decreases total MDL. -/
theorem basis_lift_mdl_strict_drop
    (baseDesc baseErr liftedDesc errWeight : Nat)
    (hErr : 1 <= baseErr)
    (hDesc : liftedDesc < baseDesc + errWeight) :
    mdlTotal liftedDesc 0 errWeight < mdlTotal baseDesc baseErr errWeight := by
  unfold mdlTotal
  have hmul : errWeight <= baseErr * errWeight := by
    simpa using Nat.mul_le_mul_right errWeight hErr
  omega

/-- Concrete parity MDL drop: single lifted atom (10 bits, 0 scars) beats
    an obstructed base-basis hypothesis leaving ≥ 1 scar at weight 64 bits. -/
theorem parity_lift_mdl_strict_drop :
    mdlTotal 10 0 64 < mdlTotal 0 1 64 := by
  exact basis_lift_mdl_strict_drop 0 1 10 64 (by decide) (by decide)

/-- Concrete diagonal MDL drop: single lifted sum atom (14 bits, 0 scars) beats
    2 axis-aligned upper bounds (32 bits) leaving corner scar `(2, 2)` unblocked. -/
theorem diagonal_lift_mdl_strict_drop :
    mdlTotal 14 0 64 < mdlTotal 32 1 64 := by
  exact basis_lift_mdl_strict_drop 32 1 14 64 (by decide) (by decide)

/-- Concrete norm MDL drop: bounded norm feature (18 bits, 0 scars) beats
    2 axis-aligned upper bounds (32 bits) leaving corner scar `(2, 2)` unblocked. -/
theorem norm_lift_mdl_strict_drop :
    mdlTotal 18 0 64 < mdlTotal 32 1 64 := by
  exact basis_lift_mdl_strict_drop 32 1 18 64 (by decide) (by decide)

end SeedBasisLift
