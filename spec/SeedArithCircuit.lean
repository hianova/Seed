/-
  Seed.SeedArithCircuit — Bidirectional Equivalence of SDAG -> R1CS Circuits
  ===========================================================================
  Standalone Pure-`Init` Lean 4 formalization (zero `import`, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero `set_option`,
  zero `unsafe`/`partial`/`extern`, zero `inductive`, zero `.olean`).

  Formalizes the exact Rank-1 Constraint System (R1CS) gate soundness,
  completeness, zero under-constrainedness, forgery under dropped constraints,
  and sequential composition preservation matching `compiler/seed_emit_r1cs.c`.
-/

namespace SeedArithCircuit

/-! ## Section 1: Boolean Wire & Ring-64 Helpers -/

/-- The 64-bit ring modulus `2^64`. -/
def M64 : Nat := 18446744073709551616

/-- Exact congruence modulo `2^64` for `Int` ring wires. -/
def eqMod64 (x y : Int) : Prop :=
  x % (M64 : Int) = y % (M64 : Int)

/-- Boolean wire constraint `b * (b - 1) = 0` over an integral domain (`Int`). -/
def isBoolConstraint (b : Int) : Prop :=
  b * (b - 1) = 0

/-- Canonical `0`/`1` embedding of a `Bool` into `Int`. -/
def b2i (b : Bool) : Int :=
  if b then 1 else 0

/-- Exact `Z` booleanity iff: `b * (b - 1) = 0 ↔ b = 0 ∨ b = 1`. -/
theorem r1cs_bool_wire_iff (b : Int) :
    isBoolConstraint b ↔ (b = 0 ∨ b = 1) := by
  unfold isBoolConstraint
  constructor
  · intro h
    cases Int.mul_eq_zero.mp h with
    | inl h0 => exact Or.inl h0
    | inr h1 =>
      right
      omega
  · intro h
    cases h with
    | inl h0 => simp [h0]
    | inr h1 => simp [h1]

/-- Pure-`Init` helper: if `2 ^ k` divides `a * b` and `a` is odd, then `2 ^ k` divides `b`. -/
private theorem pow2_dvd_of_dvd_odd_mul :
    ∀ (k a b : Nat), a % 2 = 1 → 2 ^ k ∣ a * b → 2 ^ k ∣ b
  | 0, _, _, _, _ => by simp
  | k + 1, a, b, hodd, hdvd => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2ab : 2 ∣ a * b := Nat.dvd_trans ⟨2 ^ k, hpow⟩ hdvd
    have hb_even : b % 2 = 0 := by
      have hm : (a * b) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2ab
      rw [Nat.mul_mod, hodd, Nat.one_mul, Nat.mod_mod] at hm
      exact hm
    have hb2 : b = 2 * (b / 2) := by omega
    rw [hb2] at hdvd ⊢
    have hab : a * (2 * (b / 2)) = 2 * (a * (b / 2)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
    rw [hab, hpow] at hdvd
    have hrest : 2 ^ k ∣ a * (b / 2) :=
      (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hdvd
    have ih : 2 ^ k ∣ (b / 2) := pow2_dvd_of_dvd_odd_mul k a (b / 2) hodd hrest
    rw [hpow]
    exact Nat.mul_dvd_mul_left 2 ih

/-- Over `Z_{2^64}`, a value in `[0, 2^64)` satisfies `b * (b - 1) ≡ 0 (mod 2^64)` iff
    `b = 0 ∨ b = 1`, because one of `b, b - 1` is odd so there are no nontrivial idempotents. -/
theorem r1cs_bool_mod64_iff (b : Nat) (hb : b < M64) :
    (b * (b + M64 - 1)) % M64 = 0 ↔ (b = 0 ∨ b = 1) := by
  constructor
  · intro h
    by_cases h0 : b = 0
    · exact Or.inl h0
    · right
      have hge1 : 1 ≤ b := Nat.pos_of_ne_zero h0
      have hsub : b + M64 - 1 = (b - 1) + M64 := by omega
      rw [hsub] at h
      have hdiv : 2 ^ 64 ∣ b * (b - 1) := by
        have hmul : b * ((b - 1) + M64) = b * (b - 1) + M64 * b := by
          rw [Nat.mul_add, Nat.mul_comm b M64]
        rw [hmul] at h
        have hmod : (b * (b - 1)) % M64 = 0 := by
          have : (b * (b - 1) + M64 * b) % M64 = (b * (b - 1)) % M64 := by
            rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
          rw [← this]
          exact h
        have hm : M64 = 2 ^ 64 := by decide
        rw [← hm]
        exact Nat.dvd_of_mod_eq_zero hmod
      have hm : M64 = 2 ^ 64 := by decide
      by_cases hodd : b % 2 = 1
      · have hdb1 : 2 ^ 64 ∣ (b - 1) := pow2_dvd_of_dvd_odd_mul 64 b (b - 1) hodd hdiv
        rw [← hm] at hdb1
        have hb1_lt : b - 1 < M64 := by omega
        have hb1_zero : b - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdb1 hb1_lt
        omega
      · have hodd1 : (b - 1) % 2 = 1 := by omega
        have hdiv' : 2 ^ 64 ∣ (b - 1) * b := by rwa [Nat.mul_comm] at hdiv
        have hdb : 2 ^ 64 ∣ b := pow2_dvd_of_dvd_odd_mul 64 (b - 1) b hodd1 hdiv'
        rw [← hm] at hdb
        exact absurd (Nat.eq_zero_of_dvd_of_lt hdb hb) h0
  · intro h
    cases h with
    | inl h0 => simp [h0]
    | inr h1 =>
      rw [h1]
      have : 1 * (1 + M64 - 1) = M64 := by unfold M64; omega
      rw [this, Nat.mod_self]

/-! ## Section 2: Exact R1CS Gate Soundness & Completeness (`↔`) -/

/-- R1CS AND gate: `a, b` boolean and `a * b = c`. -/
def r1csAnd (a b c : Int) : Prop :=
  isBoolConstraint a ∧ isBoolConstraint b ∧ a * b = c

/-- R1CS AND gate iff: exact boolean conjunction with zero slack on `c`. -/
theorem r1cs_and_iff (a b c : Int) :
    r1csAnd a b c ↔
      ((a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ c = (if a = 1 ∧ b = 1 then 1 else 0)) := by
  unfold r1csAnd
  rw [r1cs_bool_wire_iff a, r1cs_bool_wire_iff b]
  constructor
  · rintro ⟨ha, hb, hmul⟩
    refine ⟨ha, hb, ?_⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hmul ⊢ <;> omega
  · rintro ⟨ha, hb, hc⟩
    refine ⟨ha, hb, ?_⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hc ⊢ <;> omega

/-- R1CS XOR gate: `a, b` boolean and `2 * a * b = a + b - c`. -/
def r1csXor (a b c : Int) : Prop :=
  isBoolConstraint a ∧ isBoolConstraint b ∧ (2 * a) * b = a + b - c

/-- R1CS XOR gate iff: exact boolean exclusive-or with zero slack on `c`. -/
theorem r1cs_xor_iff (a b c : Int) :
    r1csXor a b c ↔
      ((a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ c = (if a = b then 0 else 1)) := by
  unfold r1csXor
  rw [r1cs_bool_wire_iff a, r1cs_bool_wire_iff b]
  constructor
  · rintro ⟨ha, hb, hcon⟩
    refine ⟨ha, hb, ?_⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
  · rintro ⟨ha, hb, hc⟩
    refine ⟨ha, hb, ?_⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

/-- R1CS OR gate: `a, b` boolean and `a * b = a + b - c`. -/
def r1csOr (a b c : Int) : Prop :=
  isBoolConstraint a ∧ isBoolConstraint b ∧ a * b = a + b - c

/-- R1CS OR gate iff: exact boolean disjunction with zero slack on `c`. -/
theorem r1cs_or_iff (a b c : Int) :
    r1csOr a b c ↔
      ((a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ c = (if a = 1 ∨ b = 1 then 1 else 0)) := by
  unfold r1csOr
  rw [r1cs_bool_wire_iff a, r1cs_bool_wire_iff b]
  constructor
  · rintro ⟨ha, hb, hcon⟩
    refine ⟨ha, hb, ?_⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hcon ⊢ <;> omega
  · rintro ⟨ha, hb, hc⟩
    refine ⟨ha, hb, ?_⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hc ⊢ <;> omega

/-- R1CS NOT gate: `a` boolean and `(1 - a) * 1 = c`. -/
def r1csNot (a c : Int) : Prop :=
  isBoolConstraint a ∧ (1 - a) * 1 = c

/-- R1CS NOT gate iff: exact boolean negation. -/
theorem r1cs_not_iff (a c : Int) :
    r1csNot a c ↔ ((a = 0 ∨ a = 1) ∧ c = (if a = 0 then 1 else 0)) := by
  unfold r1csNot
  rw [r1cs_bool_wire_iff a]
  constructor
  · rintro ⟨ha, hc⟩
    refine ⟨ha, ?_⟩
    rcases ha with rfl | rfl <;> simp at hc ⊢ <;> omega
  · rintro ⟨ha, hc⟩
    refine ⟨ha, ?_⟩
    rcases ha with rfl | rfl <;> simp at hc ⊢ <;> omega

/-- R1CS SELECT gate: `s` boolean and `s * (t - f) = out - f` for arbitrary wires `t, f`. -/
def r1csSelect (s t f out : Int) : Prop :=
  isBoolConstraint s ∧ s * (t - f) = out - f

/-- R1CS SELECT gate iff: exact multiplexer over arbitrary ring wires. -/
theorem r1cs_select_iff (s t f out : Int) :
    r1csSelect s t f out ↔
      ((s = 0 ∨ s = 1) ∧ out = (if s = 1 then t else f)) := by
  unfold r1csSelect
  rw [r1cs_bool_wire_iff s]
  constructor
  · rintro ⟨hs, hcon⟩
    refine ⟨hs, ?_⟩
    rcases hs with rfl | rfl <;> simp at hcon ⊢ <;> omega
  · rintro ⟨hs, hout⟩
    refine ⟨hs, ?_⟩
    rcases hs with rfl | rfl <;> simp at hout ⊢ <;> omega

/-- R1CS MUX gate: `s` boolean and `s * t = out`. -/
def r1csMux (s t out : Int) : Prop :=
  isBoolConstraint s ∧ s * t = out

theorem r1cs_mux_iff (s t out : Int) :
    r1csMux s t out ↔ ((s = 0 ∨ s = 1) ∧ out = (if s = 1 then t else 0)) := by
  unfold r1csMux
  rw [r1cs_bool_wire_iff s]
  constructor
  · rintro ⟨hs, hcon⟩
    refine ⟨hs, ?_⟩
    rcases hs with rfl | rfl <;> simp at hcon ⊢ <;> omega
  · rintro ⟨hs, hout⟩
    refine ⟨hs, ?_⟩
    rcases hs with rfl | rfl <;> simp at hout ⊢ <;> omega

/-- R1CS ring ADD gate: `(a + b) * 1 = out`. -/
def r1csAdd (a b out : Int) : Prop :=
  (a + b) * 1 = out

theorem r1cs_add_iff (a b out : Int) :
    r1csAdd a b out ↔ out = a + b := by
  unfold r1csAdd
  omega

/-- R1CS ring SUB gate: `(a - b) * 1 = out`. -/
def r1csSub (a b out : Int) : Prop :=
  (a - b) * 1 = out

theorem r1cs_sub_iff (a b out : Int) :
    r1csSub a b out ↔ out = a - b := by
  unfold r1csSub
  omega

/-- R1CS ring MUL gate: `a * b = out`. -/
def r1csMul (a b out : Int) : Prop :=
  a * b = out

theorem r1cs_mul_iff (a b out : Int) :
    r1csMul a b out ↔ out = a * b := by
  unfold r1csMul
  constructor <;> intro h <;> exact h.symm

/-! ## Section 3: Bidirectional Equivalence, Uniqueness & Forgery Separation -/

/-- A constraint relation `R` is sound for `f` when every satisfying witness computes `f`. -/
def R1CSSound {I O : Type} (R : I → O → Prop) (f : I → O) : Prop :=
  ∀ x y, R x y → y = f x

/-- A constraint relation `R` is complete for `f` when every input has a valid witness for `f x`. -/
def R1CSComplete {I O : Type} (R : I → O → Prop) (f : I → O) : Prop :=
  ∀ x, R x (f x)

/-- Bidirectional equivalence between constraint system `R` and pure specification `f`. -/
def R1CSEquiv {I O : Type} (R : I → O → Prop) (f : I → O) : Prop :=
  R1CSSound R f ∧ R1CSComplete R f

/-- Zero under-constrainedness: any functional R1CS (sound + complete for `f`) admits
    a unique satisfying output wire for every input `x`. -/
theorem functional_r1cs_zero_underconstrained {I O : Type}
    (R : I → O → Prop) (f : I → O) (hEq : R1CSEquiv R f)
    (x : I) (y1 y2 : O) (h1 : R x y1) (h2 : R x y2) :
    y1 = y2 := by
  rw [hEq.1 x y1 h1, hEq.1 x y2 h2]

/-- Exact characterization: `R` is bidirectionally equivalent to `f` iff `R x y ↔ y = f x`. -/
theorem r1cs_equiv_iff_pointwise {I O : Type} (R : I → O → Prop) (f : I → O) :
    R1CSEquiv R f ↔ (∀ x y, R x y ↔ y = f x) := by
  constructor
  · rintro ⟨hSnd, hCmp⟩ x y
    constructor
    · exact hSnd x y
    · intro hy
      rw [hy]
      exact hCmp x
  · intro h
    exact ⟨fun x y hxy => (h x y).mp hxy, fun x => (h x (f x)).mpr rfl⟩

/-- Under-constrained R1CS obtained by dropping the multiplication constraint from AND. -/
def r1csAndDropped (a b c : Int) : Prop :=
  isBoolConstraint a ∧ isBoolConstraint b ∧ isBoolConstraint c

/-- Constructive forgery witness: dropping a single R1CS constraint breaks soundness
    and admits two distinct satisfying outputs for the same input `(a = 1, b = 1)`. -/
theorem dropped_constraint_admits_forgery :
    ∃ a b c_true c_forged : Int,
      r1csAnd a b c_true ∧
      r1csAndDropped a b c_true ∧
      r1csAndDropped a b c_forged ∧
      c_forged ≠ c_true := by
  refine ⟨1, 1, 1, 0, ?_, ?_, ?_, ?_⟩
  · unfold r1csAnd isBoolConstraint; decide
  · unfold r1csAndDropped isBoolConstraint; decide
  · unfold r1csAndDropped isBoolConstraint; decide
  · decide

/-- Full `r1csAnd` rejects the forged output `(1, 1, 0)`. -/
theorem full_r1cs_and_rejects_forgery : ¬ r1csAnd 1 1 0 := by
  unfold r1csAnd isBoolConstraint
  omega

/-! ## Section 4: Sequential Composition & Capstone Theorem -/

/-- Sequential composition of two R1CS systems connected by an internal witness wire `m`. -/
def r1csCompose {I M O : Type} (R1 : I → M → Prop) (R2 : M → O → Prop) : I → O → Prop :=
  fun x z => ∃ m, R1 x m ∧ R2 m z

/-- Composition preserves bidirectional equivalence (soundness + completeness + unique wire). -/
theorem compose_r1cs_equiv {I M O : Type}
    (R1 : I → M → Prop) (R2 : M → O → Prop)
    (f : I → M) (g : M → O)
    (h1 : R1CSEquiv R1 f) (h2 : R1CSEquiv R2 g) :
    R1CSEquiv (r1csCompose R1 R2) (fun x => g (f x)) := by
  constructor
  · intro x z ⟨m, hm1, hm2⟩
    have hm : m = f x := h1.1 x m hm1
    have hz : z = g m := h2.1 m z hm2
    rw [hz, hm]
  · intro x
    exact ⟨f x, h1.2 x, h2.2 (f x)⟩

/-- In a composed bidirectionally-equivalent circuit, the internal wire `m` is also unique. -/
theorem compose_r1cs_internal_wire_unique {I M O : Type}
    (R1 : I → M → Prop) (R2 : M → O → Prop)
    (f : I → M) (g : M → O)
    (h1 : R1CSEquiv R1 f) (_h2 : R1CSEquiv R2 g)
    (x : I) (m1 m2 : M) (z1 z2 : O)
    (hm1 : R1 x m1) (_hz1 : R2 m1 z1)
    (hm2 : R1 x m2) (_hz2 : R2 m2 z2) :
    m1 = m2 := by
  rw [h1.1 x m1 hm1, h1.1 x m2 hm2]

/-- R1CS boolean AND gate packaged as a `Bool × Bool -> Bool` equivalence. -/
theorem r1cs_and_bool_equiv :
    R1CSEquiv
      (fun (p : Bool × Bool) (out : Int) => r1csAnd (b2i p.1) (b2i p.2) out)
      (fun (p : Bool × Bool) => b2i (p.1 && p.2)) := by
  constructor
  · intro ⟨a, b⟩ out h
    cases a <;> cases b <;> unfold r1csAnd isBoolConstraint b2i at h <;> unfold b2i <;> simp at h ⊢ <;> omega
  · intro ⟨a, b⟩
    cases a <;> cases b <;> unfold r1csAnd isBoolConstraint b2i <;> simp

/-- R1CS boolean XOR gate packaged as a `Bool × Bool -> Bool` equivalence. -/
theorem r1cs_xor_bool_equiv :
    R1CSEquiv
      (fun (p : Bool × Bool) (out : Int) => r1csXor (b2i p.1) (b2i p.2) out)
      (fun (p : Bool × Bool) => b2i (xor p.1 p.2)) := by
  constructor
  · intro ⟨a, b⟩ out h
    cases a <;> cases b <;> unfold r1csXor isBoolConstraint b2i at h <;> unfold b2i <;> simp at h ⊢ <;> omega
  · intro ⟨a, b⟩
    cases a <;> cases b <;> unfold r1csXor isBoolConstraint b2i <;> simp

/-- R1CS boolean OR gate packaged as a `Bool × Bool -> Bool` equivalence. -/
theorem r1cs_or_bool_equiv :
    R1CSEquiv
      (fun (p : Bool × Bool) (out : Int) => r1csOr (b2i p.1) (b2i p.2) out)
      (fun (p : Bool × Bool) => b2i (p.1 || p.2)) := by
  constructor
  · intro ⟨a, b⟩ out h
    cases a <;> cases b <;> unfold r1csOr isBoolConstraint b2i at h <;> unfold b2i <;> simp at h ⊢ <;> omega
  · intro ⟨a, b⟩
    cases a <;> cases b <;> unfold r1csOr isBoolConstraint b2i <;> simp

/-- Unified 3-input F_2 sheaf holonomy circuit `d01 ^ d12 ^ d20` as a composed R1CS. -/
def r1csHolonomy3 (d01 d12 d20 out : Int) : Prop :=
  ∃ mid : Int, r1csXor d01 d12 mid ∧ r1csXor mid d20 out

theorem r1cs_holonomy3_equiv :
    R1CSEquiv
      (fun (t : Bool × Bool × Bool) (out : Int) =>
        r1csHolonomy3 (b2i t.1) (b2i t.2.1) (b2i t.2.2) out)
      (fun (t : Bool × Bool × Bool) => b2i (xor (xor t.1 t.2.1) t.2.2)) := by
  constructor
  · intro ⟨a, b, c⟩ out ⟨mid, h1, h2⟩
    have hm : mid = b2i (xor a b) := r1cs_xor_bool_equiv.1 (a, b) mid h1
    rw [hm] at h2
    exact r1cs_xor_bool_equiv.1 (xor a b, c) out h2
  · intro ⟨a, b, c⟩
    exact ⟨b2i (xor a b),
      r1cs_xor_bool_equiv.2 (a, b),
      r1cs_xor_bool_equiv.2 (xor a b, c)⟩

/-- Capstone theorem tying together gate soundness/completeness, uniqueness,
    under-constrained forgery separation, and compositional equivalence. -/
theorem r1cs_arith_circuit_capstone :
    (∀ b : Int, isBoolConstraint b ↔ (b = 0 ∨ b = 1)) ∧
    (∃ a b c1 c2 : Int,
      r1csAnd a b c1 ∧ r1csAndDropped a b c1 ∧ r1csAndDropped a b c2 ∧ c2 ≠ c1) ∧
    (¬ r1csAnd 1 1 0) ∧
    R1CSEquiv
      (fun (t : Bool × Bool × Bool) (out : Int) =>
        r1csHolonomy3 (b2i t.1) (b2i t.2.1) (b2i t.2.2) out)
      (fun (t : Bool × Bool × Bool) => b2i (xor (xor t.1 t.2.1) t.2.2)) := by
  exact ⟨r1cs_bool_wire_iff, dropped_constraint_admits_forgery,
    full_r1cs_and_rejects_forgery, r1cs_holonomy3_equiv⟩

end SeedArithCircuit
