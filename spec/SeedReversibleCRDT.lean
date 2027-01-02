/-
  Seed.SeedReversibleCRDT — Standalone Pure-Init Lean 4 Formalization (P3)
  =========================================================================
  Reversible Delta / Zero-Tombstone Erase(0) CRDT vs. Destructive Tombstone CRDT.
  Zero `import`, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `set_option`, zero `unsafe`/`partial`/`extern`, zero `.olean`.

  Formalizes:
    1. Foundational injectivity, collision, Landauer impossibility, and pigeonhole bounds
    2. (a) Abelian group delta CRDT (`merge`, `inv`, `zero`) with associativity,
           commutativity, identity, exact inverse, diamond commutativity,
           Erase(0) injectivity (zero fiber collapse), arbitrary rewind to genesis,
           and constant memory footprint `mem(t) = mem(0)` with zero tombstones
    3. Concrete zero-erasure CRDT instances:
       - `bvAddCRDT w` (modular addition/subtraction on `BitVec w`)
       - `bvXorCRDT w` (self-inverse XOR delta on `BitVec w`)
       - `pnPairCRDT w` (PN-counter direct product `(pos, neg)` with homomorphism)
       - `r4CRDT` (Seed v5.4 Direct-Product Ring `R4`: `4 x BitVec 32`, 0 cross-lane carry)
    4. (b) Destructive idempotent/tombstone merge (`Bool.or`, `max`, `delete`) proving
           mandatory collision (`HasCollision`), non-injectivity (`¬ IsInjective`),
           no left inverse, strictly positive Landauer erasure lower bound (`≥ 1` bit),
           and monotone tombstone accumulation lower bound under observed deletions
    5. (c) Unified separation capstone theorem contrasting both classes
-/

namespace SeedReversibleCRDT

/-! ## Section 1: Injectivity, Collisions & Landauer Erasure Foundations -/

/-- A transition `f : α → β` is injective (zero Landauer fiber collapse). -/
def IsInjective {α β : Type} (f : α → β) : Prop :=
  ∀ x y : α, f x = f y → x = y

/-- A transition `f : α → β` exhibits a collision (mandatory Landauer erasure). -/
def HasCollision {α β : Type} (f : α → β) : Prop :=
  ∃ x y : α, x ≠ y ∧ f x = f y

/-- Zero-erasure equivalence: injectivity holds iff no two distinct states collide. -/
theorem zero_erasure_iff_injective {α β : Type} (f : α → β) :
    IsInjective f ↔ ¬ HasCollision f := by
  constructor
  · intro hInj ⟨x, y, hNe, hEq⟩
    exact hNe (hInj x y hEq)
  · intro hNo x y hEq
    exact Classical.byContradiction fun hNe => hNo ⟨x, y, hNe, hEq⟩

/-- Any collision refutes zero-erasure injectivity. -/
theorem collision_refutes_injective {α β : Type} (f : α → β)
    (hCol : HasCollision f) : ¬ IsInjective f := by
  rw [zero_erasure_iff_injective]
  intro hNo
  exact hNo hCol

/-- Landauer impossibility: any colliding transition admits no left inverse. -/
theorem non_injective_no_inverse {α β : Type} (f : α → β)
    (hCol : HasCollision f) :
    ¬ ∃ g : β → α, ∀ x : α, g (f x) = x := by
  intro ⟨g, hg⟩
  let ⟨x, y, hNe, hEq⟩ := hCol
  have h1 : g (f x) = x := hg x
  have h2 : g (f y) = y := hg y
  have hxy : x = y := by
    rw [← h1, hEq, h2]
  exact hNe hxy

/-- Strictly positive Landauer erasure floor (at least 1 bit) from a 2-to-1 fiber collapse. -/
def landauerBitsFloor (fiberCard : Nat) : Nat :=
  Nat.log2 fiberCard

/-- Any fiber with at least 2 colliding inputs forces at least 1 erased bit. -/
theorem landauer_bits_floor_pos {fiberCard : Nat} (h : 2 ≤ fiberCard) :
    1 ≤ landauerBitsFloor fiberCard := by
  unfold landauerBitsFloor
  have hne : fiberCard ≠ 0 := by omega
  exact (Nat.le_log2 hne).mpr (by simpa using h)

/-- Helper removing a pivot element from `Fin (m + 1)`. -/
private def removePivot {m : Nat} (pivot x : Fin (m + 1)) (hNe : x ≠ pivot) : Fin m :=
  if h : x.val < pivot.val then
    ⟨x.val, Nat.lt_of_lt_of_le h (Nat.lt_succ_iff.mp pivot.isLt)⟩
  else
    ⟨x.val - 1, by
      have hvn : x.val ≠ pivot.val := fun hv => hNe (Fin.ext hv)
      have hlt : x.val < m + 1 := x.isLt
      omega⟩

private theorem removePivot_inj {m : Nat} (pivot x y : Fin (m + 1))
    (hx : x ≠ pivot) (hy : y ≠ pivot)
    (heq : removePivot pivot x hx = removePivot pivot y hy) : x = y := by
  have hval : (removePivot pivot x hx).val = (removePivot pivot y hy).val :=
    congrArg Fin.val heq
  unfold removePivot at hval
  have hxn : x.val ≠ pivot.val := fun hv => hx (Fin.ext hv)
  have hyn : y.val ≠ pivot.val := fun hv => hy (Fin.ext hv)
  apply Fin.ext
  by_cases h1 : x.val < pivot.val <;> by_cases h2 : y.val < pivot.val
  · simp only [h1, h2, ↓reduceDIte] at hval; exact hval
  · simp only [h1, h2, ↓reduceDIte] at hval; omega
  · simp only [h1, h2, ↓reduceDIte] at hval; omega
  · simp only [h1, h2, ↓reduceDIte] at hval; omega

/-- Pure-`Init` injection cardinality bound: `Fin n ↪ Fin m → n ≤ m`. -/
private theorem fin_inj_card_le :
    ∀ (m n : Nat) (f : Fin n → Fin m), IsInjective f → n ≤ m
  | 0, 0, _, _ => Nat.le_refl 0
  | 0, n + 1, f, _ => Fin.elim0 (f ⟨0, Nat.succ_pos n⟩)
  | m + 1, 0, _, _ => Nat.zero_le (m + 1)
  | m + 1, n + 1, f, hInj => by
      let pivot : Fin (m + 1) := f ⟨n, Nat.lt_succ_self n⟩
      have hNe : ∀ i : Fin n, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ pivot := by
        intro i heq
        have hidx := hInj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨n, Nat.lt_succ_self n⟩ heq
        exact Nat.ne_of_lt i.isLt (congrArg (fun z : Fin (n + 1) => z.val) hidx)
      let g : Fin n → Fin m := fun i =>
        removePivot pivot (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (hNe i)
      have hgInj : IsInjective g := by
        intro a b hab
        have hfeq := removePivot_inj pivot
          (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)
          (f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩)
          (hNe a) (hNe b) hab
        have hidx := hInj ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ hfeq
        exact Fin.ext (congrArg (fun z : Fin (n + 1) => z.val) hidx)
      exact Nat.succ_le_succ (fin_inj_card_le m n g hgInj)

/-- Pigeonhole erasure law: any shrinking merge (`m < n`) forces a collision. -/
theorem pigeonhole_erasure_mandatory {n m : Nat} (f : Fin n → Fin m) (hCap : m < n) :
    HasCollision f := by
  apply Classical.byContradiction
  intro hNo
  have hInj : IsInjective f := (zero_erasure_iff_injective f).mpr hNo
  have hLe : n ≤ m := fin_inj_card_le m n f hInj
  omega

/-! ## Section 2: (a) Abelian Group Delta CRDT (Erase(0), Zero Tombstones) -/

/-- Algebraic specification of a reversible Abelian group delta CRDT. -/
structure AbelianGroupCRDT (α : Type) where
  zero : α
  merge : α → α → α
  inv : α → α
  merge_assoc : ∀ a b c : α, merge (merge a b) c = merge a (merge b c)
  merge_comm : ∀ a b : α, merge a b = merge b a
  merge_zero_left : ∀ a : α, merge zero a = a
  merge_zero_right : ∀ a : α, merge a zero = a
  merge_inv_left : ∀ a : α, merge (inv a) a = zero
  merge_inv_right : ∀ a : α, merge a (inv a) = zero

/-- Exact right-inverse cancellation: applying `d` then `inv d` restores `s` identically. -/
theorem crdt_inv_cancel_right {α : Type} (g : AbelianGroupCRDT α) (s d : α) :
    g.merge (g.merge s d) (g.inv d) = s := by
  rw [g.merge_assoc, g.merge_inv_right, g.merge_zero_right]

/-- Exact left-inverse cancellation: undoing `d` then applying `d` restores `s` identically. -/
theorem crdt_inv_cancel_left {α : Type} (g : AbelianGroupCRDT α) (s d : α) :
    g.merge (g.merge s (g.inv d)) d = s := by
  rw [g.merge_assoc, g.merge_inv_left, g.merge_zero_right]

/-- Inverse of the identity delta is identity. -/
theorem crdt_inv_zero {α : Type} (g : AbelianGroupCRDT α) :
    g.inv g.zero = g.zero := by
  have h := g.merge_inv_left g.zero
  rw [g.merge_zero_right] at h
  exact h

/-- Inverse is an exact involution: `inv (inv d) = d`. -/
theorem crdt_inv_inv {α : Type} (g : AbelianGroupCRDT α) (d : α) :
    g.inv (g.inv d) = d := by
  calc
    g.inv (g.inv d)
        = g.merge (g.inv (g.inv d)) g.zero := (g.merge_zero_right _).symm
    _   = g.merge (g.inv (g.inv d)) (g.merge (g.inv d) d) := by rw [g.merge_inv_left]
    _   = g.merge (g.merge (g.inv (g.inv d)) (g.inv d)) d := (g.merge_assoc _ _ _).symm
    _   = g.merge g.zero d := by rw [g.merge_inv_left]
    _   = d := g.merge_zero_left d

/-- Inverse distributes over delta merge (and commutes because `g` is Abelian). -/
theorem crdt_inv_merge {α : Type} (g : AbelianGroupCRDT α) (a b : α) :
    g.inv (g.merge a b) = g.merge (g.inv a) (g.inv b) := by
  calc
    g.inv (g.merge a b)
        = g.merge (g.inv (g.merge a b)) g.zero := (g.merge_zero_right _).symm
    _   = g.merge (g.inv (g.merge a b)) (g.merge (g.merge a b) (g.merge (g.inv b) (g.inv a))) := by
            have hcancel : g.merge (g.merge a b) (g.merge (g.inv b) (g.inv a)) = g.zero := by
              rw [g.merge_assoc, ← g.merge_assoc b (g.inv b) (g.inv a),
                  g.merge_inv_right, g.merge_zero_left, g.merge_inv_right]
            rw [hcancel]
    _   = g.merge (g.merge (g.inv (g.merge a b)) (g.merge a b)) (g.merge (g.inv b) (g.inv a)) :=
            (g.merge_assoc _ _ _).symm
    _   = g.merge g.zero (g.merge (g.inv b) (g.inv a)) := by rw [g.merge_inv_left]
    _   = g.merge (g.inv b) (g.inv a) := g.merge_zero_left _
    _   = g.merge (g.inv a) (g.inv b) := g.merge_comm _ _

/-- Erase(0) injectivity: fixing any delta `d`, the state transition `s ↦ merge s d` is injective. -/
theorem crdt_apply_injective {α : Type} (g : AbelianGroupCRDT α) (d : α) :
    IsInjective (fun s => g.merge s d) := by
  intro s1 s2 h
  have hinv := congrArg (fun x => g.merge x (g.inv d)) h
  dsimp only at hinv
  rw [crdt_inv_cancel_right, crdt_inv_cancel_right] at hinv
  exact hinv

/-- Zero Landauer fiber collapse: no two distinct states ever collide under `merge · d`. -/
theorem crdt_apply_no_collision {α : Type} (g : AbelianGroupCRDT α) (d : α) :
    ¬ HasCollision (fun s => g.merge s d) :=
  (zero_erasure_iff_injective (fun s => g.merge s d)).mp (crdt_apply_injective g d)

/-- Symmetric injectivity in the delta argument: `d ↦ merge s d` is injective. -/
theorem crdt_delta_injective {α : Type} (g : AbelianGroupCRDT α) (s : α) :
    IsInjective (fun d => g.merge s d) := by
  intro d1 d2 h
  have h1 : g.merge d1 s = g.merge d2 s := by
    rw [g.merge_comm d1 s, g.merge_comm d2 s]
    exact h
  exact crdt_apply_injective g s d1 d2 h1

/-- Diamond commutativity: concurrent deltas `a` and `b` commute on every base state `s`. -/
theorem crdt_diamond_commute {α : Type} (g : AbelianGroupCRDT α) (s a b : α) :
    g.merge (g.merge s a) b = g.merge (g.merge s b) a := by
  rw [g.merge_assoc, g.merge_comm a b, ← g.merge_assoc]

/-- Fold a list of deltas onto an initial replica state. -/
def foldDeltas {α : Type} (g : AbelianGroupCRDT α) : α → List α → α
  | s, [] => s
  | s, d :: ds => foldDeltas g (g.merge s d) ds

/-- Folding a list of deltas commutes with merging the folded delta sum. -/
theorem fold_deltas_append {α : Type} (g : AbelianGroupCRDT α) (s : α) (xs ys : List α) :
    foldDeltas g s (xs ++ ys) = foldDeltas g (foldDeltas g s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons d ds ih => exact ih (g.merge s d)

/-- Reversing and inverting a delta sequence rewinds any replica exactly back to genesis. -/
theorem crdt_rewind_to_genesis {α : Type} (g : AbelianGroupCRDT α) (s : α) (ds : List α) :
    foldDeltas g (foldDeltas g s ds) (ds.reverse.map g.inv) = s := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
      simp only [foldDeltas, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      rw [fold_deltas_append, ih]
      exact crdt_inv_cancel_right g s d

/-- Swapping two adjacent deltas in a delivery schedule produces the identical final state. -/
theorem crdt_schedule_swap_invariant {α : Type} (g : AbelianGroupCRDT α)
    (s a b : α) (tail : List α) :
    foldDeltas g s (a :: b :: tail) = foldDeltas g s (b :: a :: tail) := by
  simp only [foldDeltas]
  rw [crdt_diamond_commute g s a b]

/-- Memory footprint of a fixed-cell reversible CRDT after `t` operations (`0` tombstones). -/
structure RevFootprint where
  cellBytes : Nat
  tombstoneCount : Nat

/-- Applying any reversible delta keeps cell footprint constant and tombstones at `0`. -/
def revStepFootprint (fp : RevFootprint) : RevFootprint :=
  { cellBytes := fp.cellBytes, tombstoneCount := 0 }

/-- Iterate `revStepFootprint` for `t` delta steps. -/
def revFootprintAt (baseBytes : Nat) : Nat → RevFootprint
  | 0 => { cellBytes := baseBytes, tombstoneCount := 0 }
  | t + 1 => revStepFootprint (revFootprintAt baseBytes t)

/-- Constant memory footprint theorem: `mem(t) = mem(0)` and `tombstones(t) = 0` for all `t`. -/
theorem rev_constant_memory_zero_tombstones (baseBytes t : Nat) :
    (revFootprintAt baseBytes t).cellBytes = baseBytes ∧
    (revFootprintAt baseBytes t).tombstoneCount = 0 := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      simp only [revFootprintAt, revStepFootprint]
      exact ⟨ih.1, trivial⟩

/-! ## Section 3: Concrete Erase(0) CRDT Instances (`u64`, `XOR`, `PN`, `R4`) -/

/-- Modular addition/subtraction delta CRDT on `BitVec w` (matches `delta_apply_add`/`undo`). -/
def bvAddCRDT (w : Nat) : AbelianGroupCRDT (BitVec w) where
  zero := 0#w
  merge := fun a b => a + b
  inv := fun a => -a
  merge_assoc := fun a b c => BitVec.add_assoc a b c
  merge_comm := fun a b => BitVec.add_comm a b
  merge_zero_left := fun a => BitVec.zero_add a
  merge_zero_right := fun a => BitVec.add_zero a
  merge_inv_left := fun a => BitVec.add_left_neg a
  merge_inv_right := fun a => BitVec.add_right_neg a

/-- Exact `bvAddCRDT` zero-erasure injectivity and roundtrip corollary for 64-bit words. -/
theorem bvAdd64_erase0_roundtrip_and_inj (s d : BitVec 64) :
    ((s + d) - d = s) ∧
    IsInjective (fun x : BitVec 64 => x + d) ∧
    ¬ HasCollision (fun x : BitVec 64 => x + d) := by
  have hsub : (s + d) - d = s := BitVec.add_sub_cancel s d
  exact ⟨hsub, crdt_apply_injective (bvAddCRDT 64) d, crdt_apply_no_collision (bvAddCRDT 64) d⟩

/-- Self-inverse XOR delta CRDT on `BitVec w` (matches `delta_apply_xor`). -/
def bvXorCRDT (w : Nat) : AbelianGroupCRDT (BitVec w) where
  zero := 0#w
  merge := fun a b => a ^^^ b
  inv := fun a => a
  merge_assoc := fun a b c => BitVec.xor_assoc a b c
  merge_comm := fun a b => BitVec.xor_comm a b
  merge_zero_left := fun _ => BitVec.zero_xor
  merge_zero_right := fun _ => BitVec.xor_zero
  merge_inv_left := fun _ => BitVec.xor_self
  merge_inv_right := fun _ => BitVec.xor_self

/-- Exact `bvXorCRDT` self-inverse involution and zero-erasure corollary for 64-bit words. -/
theorem bvXor64_erase0_involution_and_inj (s d : BitVec 64) :
    ((s ^^^ d) ^^^ d = s) ∧
    IsInjective (fun x : BitVec 64 => x ^^^ d) ∧
    ¬ HasCollision (fun x : BitVec 64 => x ^^^ d) :=
  ⟨crdt_inv_cancel_right (bvXorCRDT 64) s d,
   crdt_apply_injective (bvXorCRDT 64) d,
   crdt_apply_no_collision (bvXorCRDT 64) d⟩

/-- PN-Counter direct-product Abelian group CRDT over `(pos, neg)` pairs. -/
def pnPairCRDT (w : Nat) : AbelianGroupCRDT (BitVec w × BitVec w) where
  zero := (0#w, 0#w)
  merge := fun a b => (a.1 + b.1, a.2 + b.2)
  inv := fun a => (-a.1, -a.2)
  merge_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [BitVec.add_assoc]
  merge_comm := fun a b => by
    cases a; cases b
    simp only [BitVec.add_comm]
  merge_zero_left := fun a => by
    cases a
    simp only [BitVec.zero_add]
  merge_zero_right := fun a => by
    cases a
    simp only [BitVec.add_zero]
  merge_inv_left := fun a => by
    cases a
    simp only [BitVec.add_left_neg]
  merge_inv_right := fun a => by
    cases a
    simp only [BitVec.add_right_neg]

/-- Signed difference observation `delta_merge_pn(pos, neg) = pos - neg`. -/
def pnVal {w : Nat} (p : BitVec w × BitVec w) : BitVec w :=
  p.1 - p.2

/-- Homomorphism: `pnVal` preserves PN-counter merge exactly. -/
theorem pn_val_merge_hom {w : Nat} (a b : BitVec w × BitVec w) :
    pnVal ((pnPairCRDT w).merge a b) = pnVal a + pnVal b := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
    dsimp only [pnVal, pnPairCRDT]
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
    rw [BitVec.neg_add, BitVec.sub_eq_add_neg (-a2) b2]
    rw [BitVec.add_assoc a1 b1 (-a2 + -b2)]
    rw [← BitVec.add_assoc b1 (-a2) (-b2)]
    rw [BitVec.add_comm b1 (-a2)]
    rw [BitVec.add_assoc (-a2) b1 (-b2)]
    rw [← BitVec.add_assoc a1 (-a2) (b1 + -b2)]

/-- Adding the same delta to both `pos` and `neg` leaves `pnVal` invariant. -/
theorem pn_val_cancel_common {w : Nat} (p n d : BitVec w) :
    pnVal (p + d, n + d) = pnVal (p, n) := by
  dsimp only [pnVal]
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg (-n) d]
  rw [BitVec.add_assoc p d (-n + -d)]
  rw [← BitVec.add_assoc d (-n) (-d)]
  rw [BitVec.add_comm d (-n)]
  rw [BitVec.add_assoc (-n) d (-d)]
  rw [BitVec.add_right_neg, BitVec.add_zero]

/-- Direct-Product Ring `R4` (4 independent `BitVec 32` lanes, zero cross-lane carry). -/
abbrev R4Word : Type := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32

/-- `R4` additive delta CRDT (matches `delta_apply_r4` / `r4_add` in Seed v5.4). -/
def r4CRDT : AbelianGroupCRDT R4Word where
  zero := (0#32, 0#32, 0#32, 0#32)
  merge := fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)
  inv := fun a => (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2)
  merge_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [BitVec.add_assoc]
  merge_comm := fun a b => by
    cases a; cases b
    simp only [BitVec.add_comm]
  merge_zero_left := fun a => by
    cases a
    simp only [BitVec.zero_add]
  merge_zero_right := fun a => by
    cases a
    simp only [BitVec.add_zero]
  merge_inv_left := fun a => by
    cases a
    simp only [BitVec.add_left_neg]
  merge_inv_right := fun a => by
    cases a
    simp only [BitVec.add_right_neg]

/-- Zero cross-lane carry: overflowing lane 0 in `R4` leaves lanes 1, 2, 3 untouched. -/
theorem r4_zero_cross_lane_carry :
    r4CRDT.merge (0xFFFFFFFF#32, 10#32, 20#32, 30#32) (1#32, 0#32, 0#32, 0#32) =
    (0#32, 10#32, 20#32, 30#32) := by
  decide

/-- Exact `R4` zero-erasure injectivity, commutativity, and inverse roundtrip. -/
theorem r4_erase0_roundtrip_and_inj (s d : R4Word) :
    r4CRDT.merge (r4CRDT.merge s d) (r4CRDT.inv d) = s ∧
    IsInjective (fun x : R4Word => r4CRDT.merge x d) ∧
    ¬ HasCollision (fun x : R4Word => r4CRDT.merge x d) :=
  ⟨crdt_inv_cancel_right r4CRDT s d,
   crdt_apply_injective r4CRDT d,
   crdt_apply_no_collision r4CRDT d⟩

/-! ## Section 4: (b) Destructive Idempotent / Tombstone Merges & Lower Bounds -/

/-- Destructive boolean OR join (grow-only tombstone flag). -/
def boolOrMerge (a b : Bool) : Bool := a || b

theorem boolOr_idempotent (a : Bool) : boolOrMerge a a = a := by
  cases a <;> rfl

theorem boolOr_comm (a b : Bool) : boolOrMerge a b = boolOrMerge b a := by
  cases a <;> cases b <;> rfl

theorem boolOr_assoc (a b c : Bool) :
    boolOrMerge (boolOrMerge a b) c = boolOrMerge a (boolOrMerge b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Mandatory collision for `Bool.or`: merging with `true` collapses `false` and `true`. -/
theorem boolOr_has_collision :
    HasCollision (fun b : Bool => boolOrMerge true b) :=
  ⟨false, true, by decide, by decide⟩

theorem boolOr_not_injective :
    ¬ IsInjective (fun b : Bool => boolOrMerge true b) :=
  collision_refutes_injective _ boolOr_has_collision

theorem boolOr_no_inverse :
    ¬ ∃ g : Bool → Bool, ∀ b : Bool, g (boolOrMerge true b) = b :=
  non_injective_no_inverse _ boolOr_has_collision

/-- Destructive `max` join (LWW / max-register CRDT) on 64-bit timestamps. -/
def maxMerge64 (a b : BitVec 64) : BitVec 64 :=
  if a.toNat ≤ b.toNat then b else a

theorem maxMerge64_idempotent (a : BitVec 64) : maxMerge64 a a = a := by
  simp only [maxMerge64, Nat.le_refl, ↓reduceIte]

theorem maxMerge64_comm (a b : BitVec 64) : maxMerge64 a b = maxMerge64 b a := by
  unfold maxMerge64
  by_cases h1 : a.toNat ≤ b.toNat <;> by_cases h2 : b.toNat ≤ a.toNat
  · have hnat : a.toNat = b.toNat := Nat.le_antisymm h1 h2
    have hab : a = b := BitVec.eq_of_toNat_eq hnat
    simp only [hab]
  · simp only [h1, h2, ↓reduceIte]
  · simp only [h1, h2, ↓reduceIte]
  · omega

/-- Mandatory collision for `maxMerge64`: merging with `10` collapses `0` and `1`. -/
theorem maxMerge64_has_collision :
    HasCollision (fun x : BitVec 64 => maxMerge64 10#64 x) :=
  ⟨0#64, 1#64, by decide, by decide⟩

theorem maxMerge64_not_injective :
    ¬ IsInjective (fun x : BitVec 64 => maxMerge64 10#64 x) :=
  collision_refutes_injective _ maxMerge64_has_collision

theorem maxMerge64_no_inverse :
    ¬ ∃ g : BitVec 64 → BitVec 64, ∀ x : BitVec 64, g (maxMerge64 10#64 x) = x :=
  non_injective_no_inverse _ maxMerge64_has_collision

/-- Destructive tombstone deletion: overwrites live payload with `(0, true)`. -/
def tombstoneDelete (_entry : BitVec 64 × Bool) : BitVec 64 × Bool :=
  (0#64, true)

/-- Mandatory collision for tombstone deletion: distinct live entries collapse identically. -/
theorem tombstone_delete_has_collision :
    HasCollision tombstoneDelete :=
  ⟨(1#64, false), (2#64, false), by decide, by decide⟩

theorem tombstone_delete_not_injective :
    ¬ IsInjective tombstoneDelete :=
  collision_refutes_injective _ tombstone_delete_has_collision

theorem tombstone_delete_no_inverse :
    ¬ ∃ g : (BitVec 64 × Bool) → (BitVec 64 × Bool), ∀ e, g (tombstoneDelete e) = e :=
  non_injective_no_inverse _ tombstone_delete_has_collision

/-- Strictly positive Landauer erasure lower bound for destructive merges (`≥ 1` bit). -/
theorem destructive_merge_landauer_pos :
    1 ≤ landauerBitsFloor 2 ∧
    HasCollision (fun b : Bool => boolOrMerge true b) ∧
    HasCollision (fun x : BitVec 64 => maxMerge64 10#64 x) ∧
    HasCollision tombstoneDelete :=
  ⟨landauer_bits_floor_pos (Nat.le_refl 2),
   boolOr_has_collision,
   maxMerge64_has_collision,
   tombstone_delete_has_collision⟩

/-- Count observed deletion events (`true`) in an event log. -/
def countDeletes : List Bool → Nat
  | [] => 0
  | true :: es => 1 + countDeletes es
  | false :: es => countDeletes es

/-- Tombstone accumulation under `Observe`: each observed delete permanently increments count. -/
def tombstoneFold (initial : Nat) : List Bool → Nat
  | [] => initial
  | true :: es => tombstoneFold (initial + 1) es
  | false :: es => tombstoneFold initial es

/-- Exact accumulation law: `tombstoneFold t0 ops = t0 + countDeletes ops`. -/
theorem tombstone_fold_exact (t0 : Nat) (ops : List Bool) :
    tombstoneFold t0 ops = t0 + countDeletes ops := by
  induction ops generalizing t0 with
  | nil => simp only [tombstoneFold, countDeletes, Nat.add_zero]
  | cons b es ih =>
      cases b with
      | false =>
          simp only [tombstoneFold, countDeletes]
          exact ih t0
      | true =>
          simp only [tombstoneFold, countDeletes]
          rw [ih (t0 + 1)]
          omega

/-- Monotone tombstone lower bound: tombstones never decrease when deletions are observed. -/
theorem tombstone_monotone_lower_bound (t0 : Nat) (ops : List Bool) :
    t0 + countDeletes ops ≤ tombstoneFold t0 ops := by
  rw [tombstone_fold_exact]
  exact Nat.le_refl _

/-- Strict memory growth once at least one deletion is observed. -/
theorem tombstone_strict_growth_on_delete (baseBytes t0 : Nat) (ops : List Bool)
    (hdel : 1 ≤ countDeletes ops) :
    baseBytes < baseBytes + tombstoneFold t0 ops := by
  rw [tombstone_fold_exact]
  omega

/-- For any number of observed deletions, reversible CRDT uses strictly less memory than tombstone CRDT. -/
theorem rev_footprint_lt_tombstone (baseBytes t : Nat) (ops : List Bool)
    (hdel : 1 ≤ countDeletes ops) :
    (revFootprintAt baseBytes t).cellBytes + (revFootprintAt baseBytes t).tombstoneCount <
    baseBytes + tombstoneFold 0 ops := by
  have hrev := rev_constant_memory_zero_tombstones baseBytes t
  rw [hrev.1, hrev.2, tombstone_fold_exact]
  omega

/-! ## Section 5: (c) Unified Separation Capstone Theorem -/

/-- Unified separation theorem:
    Abelian group delta CRDTs achieve Erase(0) injectivity, exact rewind, diamond
    commutativity, and constant zero-tombstone memory; destructive idempotent/tombstone
    merges (`Bool.or`, `max`, `delete`) force collisions, admit no inverse, incur a
    strictly positive Landauer erasure floor (`≥ 1` bit), and accumulate tombstones
    monotonically under observed deletions. -/
theorem reversible_vs_tombstone_separation
    (baseBytes t : Nat) (s a b d : BitVec 64) (rs rd : R4Word)
    (ops : List Bool) (hdel : 1 ≤ countDeletes ops) :
    -- (a) Reversible Erase(0) Abelian CRDT guarantees
    (IsInjective (fun x : BitVec 64 => x + d) ∧
     ¬ HasCollision (fun x : BitVec 64 => x + d) ∧
     (s + d) - d = s ∧
     (s + a) + b = (s + b) + a ∧
     (s ^^^ d) ^^^ d = s ∧
     r4CRDT.merge (r4CRDT.merge rs rd) (r4CRDT.inv rd) = rs ∧
     (revFootprintAt baseBytes t).cellBytes = baseBytes ∧
     (revFootprintAt baseBytes t).tombstoneCount = 0)
    ∧
    -- (b) Destructive idempotent / tombstone CRDT impossibility & accumulation
    (HasCollision (fun x : Bool => boolOrMerge true x) ∧
     ¬ IsInjective (fun x : Bool => boolOrMerge true x) ∧
     ¬ (∃ g : Bool → Bool, ∀ x : Bool, g (boolOrMerge true x) = x) ∧
     HasCollision (fun x : BitVec 64 => maxMerge64 10#64 x) ∧
     ¬ IsInjective (fun x : BitVec 64 => maxMerge64 10#64 x) ∧
     HasCollision tombstoneDelete ∧
     ¬ IsInjective tombstoneDelete ∧
     1 ≤ landauerBitsFloor 2 ∧
     (revFootprintAt baseBytes t).cellBytes + (revFootprintAt baseBytes t).tombstoneCount <
       baseBytes + tombstoneFold 0 ops) := by
  have hadd := bvAdd64_erase0_roundtrip_and_inj s d
  have hxor := bvXor64_erase0_involution_and_inj s d
  have hr4 := r4_erase0_roundtrip_and_inj rs rd
  have hmem := rev_constant_memory_zero_tombstones baseBytes t
  refine ⟨⟨hadd.2.1, hadd.2.2, hadd.1,
           crdt_diamond_commute (bvAddCRDT 64) s a b,
           hxor.1, hr4.1, hmem.1, hmem.2⟩,
          ⟨boolOr_has_collision, boolOr_not_injective, boolOr_no_inverse,
           maxMerge64_has_collision, maxMerge64_not_injective,
           tombstone_delete_has_collision, tombstone_delete_not_injective,
           landauer_bits_floor_pos (Nat.le_refl 2),
           rev_footprint_lt_tombstone baseBytes t ops hdel⟩⟩

end SeedReversibleCRDT
