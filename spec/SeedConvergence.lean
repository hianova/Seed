/-
  Seed.SeedConvergence — Standalone Pure-Init Lean 4 Formalization (v5.3.0)
  =========================================================================
  Zero `import`, zero `sorry`, zero `axiom`, zero `native_decide`,
  zero `set_option`, zero `.olean`.

  Formalizes the 4 mathematical and information-theoretic convergences of Seed v5.3:
    1. Exact Direct-Product Ring R^4 = (BitVec 32)^4
       - Componentwise lane independence (zero cross-lane carry)
       - Exact bijectivity (`IsInjective` / `Erase(0)` roundtrips for rotl/rotr, xor, add/sub, ARX)
       - Contrast with lossy truncation (`HasCollision`, `¬ IsInjective`)
    2. Page-Wootters Shared-Body Equivalence (`pw_shared_eq_stratified`)
       - Single bounded recursive body with monotonic clock `d : Fin L` === `L`-stratum DAG table
       - O(1) code-size MDL dominance over `L`-copy unrolling
    3. `Secret<T>` Epilogue Zeroization (`secret_zeroize_zero_leak`)
       - XOR-self clearing of scratch state yields constant residual across all secrets `s1, s2`
       - Preserves computed output and guarantees observational non-interference (zero channel leak)
    4. Compositional Step-Body Inductive TV (`step_body_equiv_implies_iter_equiv`)
       - Pointwise ARM64/SDAG step-body equivalence implies `Nat.repeat` equivalence for ALL `N`
       - Indexed `Fin N` step-body soundness, relational invariant lifting, and O(1) TV query size
-/

namespace SeedConvergence

/-! ## Section 1: Exact Direct-Product Ring `R^4 = (BitVec 32)^4` -/

/-- A function `f : α → β` is injective (zero Landauer fiber collapse / `Erase(0)`). -/
def IsInjective {α β : Type} (f : α → β) : Prop :=
  ∀ x y : α, f x = f y → x = y

/-- A function `f : α → β` has a collision (mandatory Landauer erasure). -/
def HasCollision {α β : Type} (f : α → β) : Prop :=
  ∃ x y : α, x ≠ y ∧ f x = f y

/-- Fundamental Landauer equivalence: `Erase(0)` injectivity iff collision-free. -/
theorem zero_erasure_iff_injective {α β : Type} (f : α → β) :
    IsInjective f ↔ ¬ HasCollision f := by
  constructor
  · intro hInj ⟨x, y, hNe, hEq⟩
    exact hNe (hInj x y hEq)
  · intro hNo x y hEq
    exact Classical.byContradiction fun hNe => hNo ⟨x, y, hNe, hEq⟩

/-- A collision immediately refutes `Erase(0)` injectivity. -/
theorem collision_refutes_injective {α β : Type} (f : α → β)
    (hCol : HasCollision f) : ¬ IsInjective f :=
  fun hInj => (zero_erasure_iff_injective f).mp hInj hCol

/-- Zero-erasure functions are closed under composition. -/
theorem injective_comp {α β γ : Type} {f : α → β} {g : β → γ}
    (hf : IsInjective f) (hg : IsInjective g) :
    IsInjective (fun x => g (f x)) :=
  fun x y h => hf x y (hg (f x) (f y) h)

/-- Direct-product ring `R^4 = (BitVec 32)^4`: 4 independent 32-bit lanes. -/
structure R4 where
  l0 : BitVec 32
  l1 : BitVec 32
  l2 : BitVec 32
  l3 : BitVec 32
  deriving DecidableEq

/-- Zero element of `R^4`. -/
def r4Zero : R4 := ⟨0#32, 0#32, 0#32, 0#32⟩

/-- Componentwise modular addition in `R^4`. -/
def r4Add (x y : R4) : R4 :=
  ⟨x.l0 + y.l0, x.l1 + y.l1, x.l2 + y.l2, x.l3 + y.l3⟩

/-- Componentwise modular subtraction in `R^4`. -/
def r4Sub (x y : R4) : R4 :=
  ⟨x.l0 - y.l0, x.l1 - y.l1, x.l2 - y.l2, x.l3 - y.l3⟩

/-- Componentwise bitwise XOR in `R^4`. -/
def r4Xor (x y : R4) : R4 :=
  ⟨x.l0 ^^^ y.l0, x.l1 ^^^ y.l1, x.l2 ^^^ y.l2, x.l3 ^^^ y.l3⟩

/-- Componentwise cyclic left rotation in `R^4`. -/
def r4Rotl (x : R4) (k : Nat) : R4 :=
  ⟨x.l0.rotateLeft k, x.l1.rotateLeft k, x.l2.rotateLeft k, x.l3.rotateLeft k⟩

/-- Componentwise cyclic right rotation in `R^4`. -/
def r4Rotr (x : R4) (k : Nat) : R4 :=
  ⟨x.l0.rotateRight k, x.l1.rotateRight k, x.l2.rotateRight k, x.l3.rotateRight k⟩

/-- Extensionality for `R^4`. -/
theorem r4_ext {x y : R4}
    (h0 : x.l0 = y.l0) (h1 : x.l1 = y.l1) (h2 : x.l2 = y.l2) (h3 : x.l3 = y.l3) :
    x = y := by
  cases x; cases y
  simp only [R4.mk.injEq]
  exact ⟨h0, h1, h2, h3⟩

/-- Componentwise lane independence for `r4Add`: perturbing lane 0 leaves lanes 1..3 invariant. -/
theorem r4Add_lane_independent (a0 b0 l1 l2 l3 : BitVec 32) (y : R4) :
    let u := r4Add ⟨a0, l1, l2, l3⟩ y
    let v := r4Add ⟨b0, l1, l2, l3⟩ y
    u.l1 = v.l1 ∧ u.l2 = v.l2 ∧ u.l3 = v.l3 :=
  ⟨rfl, rfl, rfl⟩

/-- Zero cross-lane carry under lane-0 overflow (`0xFFFFFFFF + 1 = 0`, lanes 1..3 untouched). -/
theorem r4Add_zero_cross_lane_carry (l1 l2 l3 : BitVec 32) :
    r4Add ⟨0xFFFFFFFF#32, l1, l2, l3⟩ ⟨1#32, 0#32, 0#32, 0#32⟩ =
    ⟨0#32, l1, l2, l3⟩ := by
  apply r4_ext
  · show 0xFFFFFFFF#32 + 1#32 = 0#32; decide
  · exact BitVec.add_zero l1
  · exact BitVec.add_zero l2
  · exact BitVec.add_zero l3

/-- Componentwise lane independence for `r4Xor` and `r4Rotl`. -/
theorem r4Xor_rotl_lane_independent (a0 b0 l1 l2 l3 : BitVec 32) (y : R4) (k : Nat) :
    let ux := r4Xor ⟨a0, l1, l2, l3⟩ y
    let vx := r4Xor ⟨b0, l1, l2, l3⟩ y
    let ur := r4Rotl ⟨a0, l1, l2, l3⟩ k
    let vr := r4Rotl ⟨b0, l1, l2, l3⟩ k
    (ux.l1 = vx.l1 ∧ ux.l2 = vx.l2 ∧ ux.l3 = vx.l3) ∧
    (ur.l1 = vr.l1 ∧ ur.l2 = vr.l2 ∧ ur.l3 = vr.l3) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-- Additive Abelian group laws on `R^4`. -/
theorem r4Add_comm (x y : R4) : r4Add x y = r4Add y x := by
  apply r4_ext <;> exact BitVec.add_comm _ _

theorem r4Add_assoc (x y z : R4) : r4Add (r4Add x y) z = r4Add x (r4Add y z) := by
  apply r4_ext <;> exact BitVec.add_assoc _ _ _

theorem r4Add_zero (x : R4) : r4Add x r4Zero = x := by
  apply r4_ext <;> exact BitVec.add_zero _

/-- Bit-level helper: `rotateRight (rotateLeft x k) k = x` for `BitVec 32`. -/
private theorem bv32_rotr_rotl (x : BitVec 32) (k : Nat) :
    (x.rotateLeft k).rotateRight k = x := by
  have hrm : k % 32 < 32 := Nat.mod_lt k (by decide)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft, hi, decide_true, Bool.true_and]
  repeat (first | split | simp_all)
  all_goals try (congr 1; omega)
  all_goals try (have hd : decide (k % 32 + i < 32) = true := decide_eq_true (by omega); simp_all; congr 1; omega)
  all_goals try (have hd : decide (i - (32 - k % 32) < 32) = true := decide_eq_true (by omega); simp_all; congr 1; omega)

/-- Bit-level helper: `rotateLeft (rotateRight x k) k = x` for `BitVec 32`. -/
private theorem bv32_rotl_rotr (x : BitVec 32) (k : Nat) :
    (x.rotateRight k).rotateLeft k = x := by
  have hrm : k % 32 < 32 := Nat.mod_lt k (by decide)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  repeat (first | split | simp_all)
  all_goals try (congr 1; omega)
  all_goals try (have hd : decide (32 - k % 32 + i < 32) = true := decide_eq_true (by omega); simp_all; congr 1; omega)
  all_goals try (have hd : decide (i - k % 32 < 32) = true := decide_eq_true (by omega); simp_all; congr 1; omega)

/-- Exact `Erase(0)` roundtrip: `r4Rotr (r4Rotl x k) k = x`. -/
theorem r4Rotr_r4Rotl (x : R4) (k : Nat) : r4Rotr (r4Rotl x k) k = x := by
  apply r4_ext <;> exact bv32_rotr_rotl _ k

/-- Exact `Erase(0)` roundtrip: `r4Rotl (r4Rotr x k) k = x`. -/
theorem r4Rotl_r4Rotr (x : R4) (k : Nat) : r4Rotl (r4Rotr x k) k = x := by
  apply r4_ext <;> exact bv32_rotl_rotr _ k

/-- Exact `Erase(0)` involution: `r4Xor (r4Xor x k) k = x`. -/
theorem r4Xor_involution (x k : R4) : r4Xor (r4Xor x k) k = x := by
  apply r4_ext <;> simp only [r4Xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Exact `Erase(0)` roundtrip: `r4Sub (r4Add x y) y = x`. -/
theorem r4Sub_r4Add (x y : R4) : r4Sub (r4Add x y) y = x := by
  apply r4_ext <;> exact BitVec.add_sub_cancel _ _

/-- Exact `Erase(0)` roundtrip: `r4Add (r4Sub x y) y = x`. -/
theorem r4Add_r4Sub (x y : R4) : r4Add (r4Sub x y) y = x := by
  apply r4_ext <;> exact BitVec.sub_add_cancel _ _

/-- Exact injectivity (`Erase(0)`) of `r4Rotl`, `r4Rotr`, `r4Xor`, and `r4Add`. -/
theorem r4Rotl_injective (k : Nat) : IsInjective (fun x : R4 => r4Rotl x k) := by
  intro x y h
  have hr := congrArg (fun z => r4Rotr z k) h
  rw [r4Rotr_r4Rotl, r4Rotr_r4Rotl] at hr
  exact hr

theorem r4Rotr_injective (k : Nat) : IsInjective (fun x : R4 => r4Rotr x k) := by
  intro x y h
  have hr := congrArg (fun z => r4Rotl z k) h
  rw [r4Rotl_r4Rotr, r4Rotl_r4Rotr] at hr
  exact hr

theorem r4Xor_injective (k : R4) : IsInjective (fun x : R4 => r4Xor x k) := by
  intro x y h
  have hx := congrArg (fun z => r4Xor z k) h
  rw [r4Xor_involution, r4Xor_involution] at hx
  exact hx

theorem r4Add_injective (y : R4) : IsInjective (fun x : R4 => r4Add x y) := by
  intro a b h
  have hs := congrArg (fun z => r4Sub z y) h
  rw [r4Sub_r4Add, r4Sub_r4Add] at hs
  exact hs

/-- Composed ARX step on `R^4` is strictly `Erase(0)` injective. -/
theorem r4_arx_step_injective (addK xorK : R4) (rot : Nat) :
    IsInjective (fun x : R4 => r4Xor (r4Rotl (r4Add x addK) rot) xorK) :=
  injective_comp (r4Add_injective addK)
    (injective_comp (r4Rotl_injective rot) (r4Xor_injective xorK))

/-- Lossy truncation of lane 0 to low 16 bits (`& 0xFFFF`) collapses distinct `R^4` states. -/
def r4TruncLow16 (x : R4) : R4 :=
  ⟨x.l0 &&& 0x0000FFFF#32, x.l1, x.l2, x.l3⟩

/-- Concrete collision witness refuting `Erase(0)` injectivity for lossy truncation. -/
theorem r4TruncLow16_has_collision : HasCollision r4TruncLow16 :=
  ⟨⟨0#32, 0#32, 0#32, 0#32⟩, ⟨0x00010000#32, 0#32, 0#32, 0#32⟩, by decide, by decide⟩

theorem r4TruncLow16_not_injective : ¬ IsInjective r4TruncLow16 :=
  collision_refutes_injective r4TruncLow16 r4TruncLow16_has_collision

/-! ## Section 2: Page-Wootters Shared-Body Equivalence & MDL Code-Size Dominance -/

/-- Single shared bounded recursive body parameterized by monotonic clock `k : Nat`. -/
def pwSharedEval {α : Type} (base : α → α) (step : (α → α) → α → α) : Nat → α → α
  | 0, x => base x
  | k + 1, x => step (pwSharedEval base step k) x

/-- Unrolled `L`-stratum acyclic DAG table: stratum `k + 1` calls strictly lower stratum `k`. -/
def pwStratifiedTable {α : Type} (base : α → α) (step : (α → α) → α → α) :
    (L : Nat) → Fin L → α → α
  | 0, d, _ => Fin.elim0 d
  | _ + 1, ⟨0, _⟩, x => base x
  | L + 1, ⟨k + 1, h⟩, x =>
      step (pwStratifiedTable base step L ⟨k, Nat.lt_of_succ_lt_succ h⟩) x

/-- Helper relating `pwSharedEval` and `pwStratifiedTable` for all depths `L` and clocks `d : Fin L`. -/
private theorem pw_shared_eq_stratified_fun {α : Type}
    (base : α → α) (step : (α → α) → α → α) :
    ∀ (L : Nat) (d : Fin L), pwSharedEval base step d.val = pwStratifiedTable base step L d
  | 0, d => Fin.elim0 d
  | _ + 1, ⟨0, _⟩ => rfl
  | L + 1, ⟨k + 1, h⟩ => by
      funext x
      have ih := pw_shared_eq_stratified_fun base step L ⟨k, Nat.lt_of_succ_lt_succ h⟩
      simp only [pwSharedEval, pwStratifiedTable, ih]

/-- Page-Wootters Shared-Body Equivalence: one shared body with monotonic clock `d : Fin L`
    produces pointwise identical outputs to an `L`-stratum copied DAG table. -/
theorem pw_shared_eq_stratified {α : Type} (L : Nat)
    (base : α → α) (step : (α → α) → α → α) (d : Fin L) (x : α) :
    pwSharedEval base step d.val x = pwStratifiedTable base step L d x :=
  congrFun (pw_shared_eq_stratified_fun base step L d) x

/-- Code size of the shared-body representation is O(1) (`bodySize`, independent of `L`). -/
def pwSharedCodeSize (bodySize : Nat) : Nat := bodySize

/-- Code size of the `L`-stratum copied DAG table is `L * bodySize`. -/
def pwStratifiedCodeSize (bodySize L : Nat) : Nat := L * bodySize

/-- MDL code-size dominance: shared body never exceeds `L`-copy unrolling for `L ≥ 1`. -/
theorem pw_mdl_code_size_dominance (bodySize L : Nat) (hL : 1 ≤ L) :
    pwSharedCodeSize bodySize ≤ pwStratifiedCodeSize bodySize L := by
  unfold pwSharedCodeSize pwStratifiedCodeSize
  calc bodySize = 1 * bodySize := (Nat.one_mul bodySize).symm
    _ ≤ L * bodySize := Nat.mul_le_mul_right bodySize hL

/-- Strict MDL code-size dominance: for `L ≥ 2` and non-empty body, shared code is strictly smaller. -/
theorem pw_mdl_strict_dominance (bodySize L : Nat) (hB : 1 ≤ bodySize) (hL : 2 ≤ L) :
    pwSharedCodeSize bodySize < pwStratifiedCodeSize bodySize L := by
  unfold pwSharedCodeSize pwStratifiedCodeSize
  have hmul : 2 * bodySize ≤ L * bodySize := Nat.mul_le_mul_right bodySize hL
  omega

/-! ## Section 3: `Secret<T>` Epilogue Zeroization (Zero Residual Channel Leak) -/

/-- Post-call frame splitting public output from residual scratch/local register state. -/
structure EpilogueFrame (Out : Type) where
  output : Out
  residual : R4

/-- XOR-self epilogue clearing (`eor v, v, v`) annihilates any `R^4` register state to `0`. -/
theorem r4Xor_self_zero (x : R4) : r4Xor x x = r4Zero := by
  apply r4_ext <;> exact BitVec.xor_self

/-- Execute a secret-dependent function and apply XOR-self epilogue zeroization to scratch state. -/
def execZeroized {Secret Pub Out : Type}
    (compute : Secret → Pub → Out × R4) (s : Secret) (p : Pub) : EpilogueFrame Out :=
  let res := compute s p
  ⟨res.1, r4Xor res.2 res.2⟩

/-- Epilogue zeroization preserves the computed output identically. -/
theorem secret_zeroize_preserves_output {Secret Pub Out : Type}
    (compute : Secret → Pub → Out × R4) (s : Secret) (p : Pub) :
    (execZeroized compute s p).output = (compute s p).1 := rfl

/-- Post-epilogue residual state is identically `r4Zero` for every secret and public input. -/
theorem secret_zeroize_residual_zero {Secret Pub Out : Type}
    (compute : Secret → Pub → Out × R4) (s : Secret) (p : Pub) :
    (execZeroized compute s p).residual = r4Zero :=
  r4Xor_self_zero (compute s p).2

/-- `Secret<T>` Epilogue Zeroization: post-epilogue residual state is constant across ALL
    secret inputs `s1, s2` (zero residual mutual information / channel leakage). -/
theorem secret_zeroize_zero_leak {Secret Pub Out : Type}
    (compute : Secret → Pub → Out × R4) (p : Pub) (s1 s2 : Secret) :
    (execZeroized compute s1 p).residual = (execZeroized compute s2 p).residual := by
  rw [secret_zeroize_residual_zero, secret_zeroize_residual_zero]

/-- Observational non-interference: NO post-epilogue observer can distinguish `s1` from `s2`. -/
theorem secret_zeroize_observer_indistinguishable {Secret Pub Out Obs : Type}
    (compute : Secret → Pub → Out × R4) (obs : R4 → Obs) (p : Pub) (s1 s2 : Secret) :
    obs (execZeroized compute s1 p).residual = obs (execZeroized compute s2 p).residual :=
  congrArg obs (secret_zeroize_zero_leak compute p s1 s2)

/-! ## Section 4: Compositional Step-Body Inductive Translation Validation -/

/-- Compositional Step-Body Inductive TV: pointwise equivalence of ARM64 step body `stepA`
    and SDAG step body `stepS` implies `Nat.repeat` equivalence for ALL step counts `N`. -/
theorem step_body_equiv_implies_iter_equiv {State : Type}
    (stepA stepS : State → State)
    (hStep : ∀ s : State, stepA s = stepS s)
    (N : Nat) (s0 : State) :
    Nat.repeat stepA N s0 = Nat.repeat stepS N s0 := by
  induction N with
  | zero => rfl
  | succ k ih =>
      simp only [Nat.repeat]
      rw [ih, hStep]

/-- Indexed loop iteration modeling Seed's `step(N) i { body(i, s) }`. -/
def iterIndexed {State : Type} (body : Nat → State → State) : Nat → State → State
  | 0, s => s
  | k + 1, s => body k (iterIndexed body k s)

/-- Indexed compositional TV: pointwise equivalence at every index `< N` implies
    full `N`-step loop equivalence without `N`-fold unrolling. -/
theorem indexed_step_equiv_implies_iter_equiv {State : Type}
    (stepA stepS : Nat → State → State)
    (N : Nat)
    (hStep : ∀ i : Nat, i < N → ∀ s : State, stepA i s = stepS i s)
    (s0 : State) :
    iterIndexed stepA N s0 = iterIndexed stepS N s0 := by
  induction N with
  | zero => rfl
  | succ k ih =>
      simp only [iterIndexed]
      have hPrev : ∀ i : Nat, i < k → ∀ s : State, stepA i s = stepS i s :=
        fun i hi s => hStep i (Nat.lt_succ_of_lt hi) s
      rw [ih hPrev, hStep k (Nat.lt_succ_self k)]

/-- Relational compositional TV: if ARM64 state `sA` and SDAG state `sS` satisfy
    coupling invariant `R` initially and `R` is preserved by `(stepA, stepS)`,
    then `R` holds after `N` iterations for ALL `N : Nat`. -/
theorem step_body_rel_implies_iter_rel {StateA StateS : Type}
    (R : StateA → StateS → Prop)
    (stepA : StateA → StateA) (stepS : StateS → StateS)
    (hPres : ∀ sA sS, R sA sS → R (stepA sA) (stepS sS))
    (N : Nat) {sA0 : StateA} {sS0 : StateS} (h0 : R sA0 sS0) :
    R (Nat.repeat stepA N sA0) (Nat.repeat stepS N sS0) := by
  induction N with
  | zero => exact h0
  | succ k ih =>
      simp only [Nat.repeat]
      exact hPres _ _ ih

/-- Compositional TV proof-query complexity: verifying 1 step body (`O(1)`) strictly dominates
    `N`-fold loop unrolling for all `N ≥ 2`. -/
theorem tv_compositional_query_dominance (stepQuerySize N : Nat)
    (hQ : 1 ≤ stepQuerySize) (hN : 2 ≤ N) :
    stepQuerySize < N * stepQuerySize := by
  have hmul : 2 * stepQuerySize ≤ N * stepQuerySize := Nat.mul_le_mul_right stepQuerySize hN
  omega

end SeedConvergence
