/-
  Seed.SeedBoundsProof — Standalone Pure-Init Lean 4 Formalization (v5.4.0)
  =========================================================================
  Zero `import`, zero `sorry`, zero `axiom`, zero `native_decide`,
  zero `set_option`, zero `.olean`.

  Formalizes the mathematical and information-theoretic soundness of Seed v5.4's
  Proof-Carrying Static Bounds Verification & Zero-Overhead Proven Indexing:
    1. Interval Arithmetic Soundness (`Interval`, `InInterval`)
       - `interval_const_sound`, `interval_add_nat_sound`, `interval_add_sound` (no-overflow)
       - `interval_sub_sound`, `interval_sub_no_underflow_sound`
       - `interval_shl_sound`, `interval_shl_bitwise_sound` (monotone multiplication by `2^k`)
       - `interval_mask_mod_sound`, `interval_mask_sound`, `interval_mask_tight_sound`
       - `interval_min_sound` (exact model of `select(a < b, a, b)`)
       - `interval_upper_implies_safe`
    2. `Fin<N>` & Dominator Proof Rules
       - `fin_step_in_bounds`: `i : Fin N`, `N ≤ len` → `i.val < len`
       - `step_stride_in_bounds` & `step_shl2_in_bounds`: `4 * N ≤ len` → `4 * i.val + 4 ≤ len`
       - `step_general_stride_in_bounds`: arbitrary element stride `s`
       - `dom_guard_in_bounds`, `dom_guard_lt_in_bounds`, `dom_guard_subrange_in_bounds`
    3. Proof-Carrying Check Elimination (`unchecked_eq_checked_when_proved`)
       - `unchecked_read_eq_checked`, `unchecked_write_eq_checked`
       - `unchecked_eq_checked_when_proved`
       - `checked_write_read_back`, `interval_proof_eliminates_read_check`,
         `step_stride_eliminates_read_check`
    4. Information-Theoretic Anti-Silent-Zero Theorem
       - `silent_zero_oob_collapse`, `silent_zero_oob_is_erasure`
       - `silent_noop_oob_write_is_erasure`
       - `strict_bounds_eliminates_oob_erasure` (`E0302` static proof gate preserves `Erase(0)`)
    5. Direct-Product Ring `R4` 16-Byte Bounds Theorem
       - `r4_bounds_implies_all_lanes_safe`, `r4_lane_safe_for_fin4`
       - `r4_step_stride16_in_bounds`
       - `r4_load_unchecked_eq_checked`, `r4_store_unchecked_eq_checked`
       - `r4_store_load_roundtrip`
-/

namespace SeedBoundsProof

/-! ## Section 1: Interval Arithmetic Soundness (`Interval`, `InInterval`) -/

/-- Closed non-negative integer interval `[lo, hi]`. -/
structure Interval where
  lo : Nat
  hi : Nat
  deriving DecidableEq

/-- Membership predicate `x ∈ [iv.lo, iv.hi]`. -/
def InInterval (x : Nat) (iv : Interval) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

/-- Well-formedness of an interval (`lo ≤ hi`). -/
def Interval.wf (iv : Interval) : Prop :=
  iv.lo ≤ iv.hi

/-- Access safety predicate: `[off, off + w)` lies inside `[0, len)`. -/
def SafeAccess (off w len : Nat) : Prop :=
  off + w ≤ len

/-- Singleton constant interval `[c, c]`. -/
def intervalConst (c : Nat) : Interval :=
  ⟨c, c⟩

/-- Interval sum `[a.lo + b.lo, a.hi + b.hi]`. -/
def intervalAdd (a b : Interval) : Interval :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- Interval difference `[a.lo - b.hi, a.hi - b.lo]` (saturating on `Nat`). -/
def intervalSub (a b : Interval) : Interval :=
  ⟨a.lo - b.hi, a.hi - b.lo⟩

/-- Interval left shift `[a.lo * 2^k, a.hi * 2^k]`. -/
def intervalShl (a : Interval) (k : Nat) : Interval :=
  ⟨a.lo * 2 ^ k, a.hi * 2 ^ k⟩

/-- Interval upper-bounded by mask `m`: `[0, m]`. -/
def intervalMask (m : Nat) : Interval :=
  ⟨0, m⟩

/-- Tightened mask interval `[0, min a.hi m]`. -/
def intervalMaskTight (a : Interval) (m : Nat) : Interval :=
  ⟨0, Nat.min a.hi m⟩

/-- Interval minimum `[min a.lo b.lo, min a.hi b.hi]`. -/
def intervalMin (a b : Interval) : Interval :=
  ⟨Nat.min a.lo b.lo, Nat.min a.hi b.hi⟩

/-- Every inhabited interval is well-formed (`lo ≤ hi`). -/
theorem in_interval_wf {x : Nat} {iv : Interval} (h : InInterval x iv) : iv.wf :=
  Nat.le_trans h.1 h.2

/-- Constant soundness: `c ∈ [c, c]`. -/
theorem interval_const_sound (c : Nat) : InInterval c (intervalConst c) :=
  ⟨Nat.le_refl c, Nat.le_refl c⟩

/-- Unbounded natural addition soundness. -/
theorem interval_add_nat_sound {x y : Nat} {a b : Interval}
    (hx : InInterval x a) (hy : InInterval y b) :
    InInterval (x + y) (intervalAdd a b) :=
  ⟨Nat.add_le_add hx.1 hy.1, Nat.add_le_add hx.2 hy.2⟩

/-- Modular addition soundness under static no-overflow (`a.hi + b.hi < modulus`). -/
theorem interval_add_sound {x y modulus : Nat} {a b : Interval}
    (hx : InInterval x a) (hy : InInterval y b)
    (hNoOv : a.hi + b.hi < modulus) :
    InInterval ((x + y) % modulus) (intervalAdd a b) ∧ x + y < modulus := by
  have hSumLt : x + y < modulus :=
    Nat.lt_of_le_of_lt (Nat.add_le_add hx.2 hy.2) hNoOv
  rw [Nat.mod_eq_of_lt hSumLt]
  exact ⟨interval_add_nat_sound hx hy, hSumLt⟩

/-- Natural subtraction soundness: `x ∈ a, y ∈ b → x - y ∈ [a.lo - b.hi, a.hi - b.lo]`. -/
theorem interval_sub_sound {x y : Nat} {a b : Interval}
    (hx : InInterval x a) (hy : InInterval y b) :
    InInterval (x - y) (intervalSub a b) := by
  have hLo : a.lo - b.hi ≤ x - y := by
    have h1 : a.lo - b.hi ≤ x - b.hi := Nat.sub_le_sub_right hx.1 b.hi
    have h2 : x - b.hi ≤ x - y := Nat.sub_le_sub_left hy.2 x
    exact Nat.le_trans h1 h2
  have hHi : x - y ≤ a.hi - b.lo := by
    have h1 : x - y ≤ a.hi - y := Nat.sub_le_sub_right hx.2 y
    have h2 : a.hi - y ≤ a.hi - b.lo := Nat.sub_le_sub_left hy.1 a.hi
    exact Nat.le_trans h1 h2
  exact ⟨hLo, hHi⟩

/-- Non-underflowing subtraction soundness when `b.hi ≤ a.lo`. -/
theorem interval_sub_no_underflow_sound {x y : Nat} {a b : Interval}
    (hx : InInterval x a) (hy : InInterval y b) (hNoUnder : b.hi ≤ a.lo) :
    InInterval (x - y) (intervalSub a b) ∧ y ≤ x ∧ (x - y) + y = x := by
  have hLe : y ≤ x := Nat.le_trans (Nat.le_trans hy.2 hNoUnder) hx.1
  exact ⟨interval_sub_sound hx hy, hLe, Nat.sub_add_cancel hLe⟩

/-- Left-shift soundness via monotone multiplication by `2^k`. -/
theorem interval_shl_sound {x k : Nat} {a : Interval} (hx : InInterval x a) :
    InInterval (x * 2 ^ k) (intervalShl a k) :=
  ⟨Nat.mul_le_mul_right (2 ^ k) hx.1, Nat.mul_le_mul_right (2 ^ k) hx.2⟩

/-- Bitwise left-shift soundness (`x <<< k = x * 2^k`). -/
theorem interval_shl_bitwise_sound {x k : Nat} {a : Interval} (hx : InInterval x a) :
    InInterval (x <<< k) (intervalShl a k) := by
  rw [Nat.shiftLeft_eq]
  exact interval_shl_sound hx

/-- Modulo mask soundness: `x % (m + 1) ∈ [0, m]`. -/
theorem interval_mask_mod_sound (x m : Nat) :
    InInterval (x % (m + 1)) (intervalMask m) := by
  refine ⟨Nat.zero_le _, ?_⟩
  have hLt : x % (m + 1) < m + 1 := Nat.mod_lt x (Nat.succ_pos m)
  exact Nat.lt_succ_iff.mp hLt

/-- Combined mask soundness: both `x % (m + 1)` and `Nat.land x m` lie in `[0, m]`. -/
theorem interval_mask_sound (x m : Nat) :
    InInterval (x % (m + 1)) (intervalMask m) ∧ InInterval (Nat.land x m) (intervalMask m) := by
  refine ⟨interval_mask_mod_sound x m, ⟨Nat.zero_le _, ?_⟩⟩
  exact Nat.and_le_right

/-- Tightened bitwise mask soundness: `x ∈ a → Nat.land x m ∈ [0, min a.hi m]`. -/
theorem interval_mask_tight_sound {x m : Nat} {a : Interval} (hx : InInterval x a) :
    InInterval (Nat.land x m) (intervalMaskTight a m) := by
  refine ⟨Nat.zero_le _, ?_⟩
  have hLeX : Nat.land x m ≤ x := Nat.and_le_left
  have hLeA : Nat.land x m ≤ a.hi := Nat.le_trans hLeX hx.2
  have hLeM : Nat.land x m ≤ m := Nat.and_le_right
  exact Nat.le_min.mpr ⟨hLeA, hLeM⟩

/-- Exact equivalence between branchless `select(x < y, x, y)` and `Nat.min x y`. -/
theorem select_lt_eq_min (x y : Nat) :
    (if x < y then x else y) = Nat.min x y := by
  by_cases h : x < y
  · simp only [h, ↓reduceIte]
    exact (Nat.min_eq_left (Nat.le_of_lt h)).symm
  · simp only [h, ↓reduceIte]
    have hGe : y ≤ x := Nat.le_of_not_lt h
    exact (Nat.min_eq_right hGe).symm

/-- Minimum / `select(a < b, a, b)` interval soundness. -/
theorem interval_min_sound {x y : Nat} {a b : Interval}
    (hx : InInterval x a) (hy : InInterval y b) :
    InInterval (if x < y then x else y) (intervalMin a b) := by
  rw [select_lt_eq_min]
  refine ⟨?_, ?_⟩
  · exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) hx.1,
                          Nat.le_trans (Nat.min_le_right _ _) hy.1⟩
  · exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) hx.2,
                          Nat.le_trans (Nat.min_le_right _ _) hy.2⟩

/-- Interval upper bound discharges static `SafeAccess`. -/
theorem interval_upper_implies_safe {off w len : Nat} {iv : Interval}
    (hIn : InInterval off iv) (hBound : iv.hi + w ≤ len) :
    SafeAccess off w len :=
  Nat.le_trans (Nat.add_le_add_right hIn.2 w) hBound

/-! ## Section 2: `Fin<N>` & Dominator Proof Rules -/

/-- `Fin N` step counter with `N ≤ len` is strictly within `[0, len)`. -/
theorem fin_step_in_bounds {N len : Nat} (i : Fin N) (hN : N ≤ len) :
    i.val < len :=
  Nat.lt_of_lt_of_le i.isLt hN

/-- Generalized strided loop rule: `i : Fin N` and `s * N ≤ len` imply `s * i.val + s ≤ len`. -/
theorem step_general_stride_in_bounds {N s len : Nat} (i : Fin N) (hLen : s * N ≤ len) :
    SafeAccess (s * i.val) s len := by
  unfold SafeAccess
  have hStep : i.val + 1 ≤ N := i.isLt
  have hMul : s * (i.val + 1) ≤ s * N := Nat.mul_le_mul_left s hStep
  have hDist : s * (i.val + 1) = s * i.val + s := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [hDist] at hMul
  exact Nat.le_trans hMul hLen

/-- 4-byte u32 slice stride rule: `i : Fin N` and `4 * N ≤ len` imply `4 * i.val + 4 ≤ len`. -/
theorem step_stride_in_bounds {N len : Nat} (i : Fin N) (hLen : 4 * N ≤ len) :
    4 * i.val + 4 ≤ len :=
  step_general_stride_in_bounds i hLen

/-- Bitwise shift-left u32 indexing model `(i <<< 2)`: `4 * N ≤ len → (i.val <<< 2) + 4 ≤ len`. -/
theorem step_shl2_in_bounds {N len : Nat} (i : Fin N) (hLen : 4 * N ≤ len) :
    SafeAccess (i.val <<< 2) 4 len := by
  unfold SafeAccess
  rw [Nat.shiftLeft_eq]
  have hFour : i.val * 2 ^ 2 = 4 * i.val := by
    have hPow : (2 : Nat) ^ 2 = 4 := rfl
    rw [hPow, Nat.mul_comm]
  rw [hFour]
  exact step_stride_in_bounds i hLen

/-- Explicit dominator guard rule: path condition `off + w ≤ len` establishes `SafeAccess`. -/
theorem dom_guard_in_bounds {off w len : Nat} (hGuard : off + w ≤ len) :
    SafeAccess off w len :=
  hGuard

/-- Single-byte dominator guard: `off < len` establishes `SafeAccess off 1 len`. -/
theorem dom_guard_lt_in_bounds {off len : Nat} (hLt : off < len) :
    SafeAccess off 1 len :=
  hLt

/-- Dominator sub-range rule: a dominating guard `off + span ≤ len` validates any
    nested access `[off + sub, off + sub + w)` with `sub + w ≤ span`. -/
theorem dom_guard_subrange_in_bounds {off span sub w len : Nat}
    (hDom : off + span ≤ len) (hSub : sub + w ≤ span) :
    SafeAccess (off + sub) w len := by
  unfold SafeAccess
  rw [Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left hSub off) hDom

/-! ## Section 3: Proof-Carrying Check Elimination (`unchecked_eq_checked_when_proved`) -/

/-- Bounds-checked read: returns `buf off` when `off + w ≤ len`, else silent `0`. -/
def checkedRead (buf : Nat → Nat) (len off w : Nat) : Nat :=
  if off + w ≤ len then buf off else 0

/-- Zero-overhead unchecked read: emits direct load `buf off`. -/
def uncheckedRead (buf : Nat → Nat) (off : Nat) : Nat :=
  buf off

/-- Zero-overhead unchecked write: updates `buf` at `off` with `val`. -/
def uncheckedWrite (buf : Nat → Nat) (off val : Nat) : Nat → Nat :=
  fun idx => if idx = off then val else buf idx

/-- Bounds-checked write: updates `buf` when `off + w ≤ len`, else silently drops write. -/
def checkedWrite (buf : Nat → Nat) (len off w val : Nat) : Nat → Nat :=
  if off + w ≤ len then uncheckedWrite buf off val else buf

/-- Read check elimination: whenever `off + w ≤ len`, unchecked read equals checked read. -/
theorem unchecked_read_eq_checked (buf : Nat → Nat) (len off w : Nat)
    (hSafe : off + w ≤ len) :
    uncheckedRead buf off = checkedRead buf len off w := by
  unfold uncheckedRead checkedRead
  simp only [hSafe, ↓reduceIte]

/-- Write check elimination: whenever `off + w ≤ len`, unchecked write equals checked write. -/
theorem unchecked_write_eq_checked (buf : Nat → Nat) (len off w val : Nat)
    (hSafe : off + w ≤ len) :
    uncheckedWrite buf off val = checkedWrite buf len off w val := by
  unfold checkedWrite
  simp only [hSafe, ↓reduceIte]

/-- Combined proof-carrying check elimination for both reads and writes. -/
theorem unchecked_eq_checked_when_proved (buf : Nat → Nat) (len off w val : Nat)
    (hSafe : SafeAccess off w len) :
    uncheckedRead buf off = checkedRead buf len off w ∧
    uncheckedWrite buf off val = checkedWrite buf len off w val :=
  ⟨unchecked_read_eq_checked buf len off w hSafe,
   unchecked_write_eq_checked buf len off w val hSafe⟩

/-- Checked write followed by checked read at the same proved address returns `val`. -/
theorem checked_write_read_back (buf : Nat → Nat) (len off w val : Nat)
    (hSafe : SafeAccess off w len) :
    checkedRead (checkedWrite buf len off w val) len off w = val := by
  rw [← unchecked_read_eq_checked _ len off w hSafe]
  rw [← unchecked_write_eq_checked buf len off w val hSafe]
  unfold uncheckedRead uncheckedWrite
  simp only [↓reduceIte]

/-- Interval-proved read check elimination. -/
theorem interval_proof_eliminates_read_check (buf : Nat → Nat) (len off w : Nat)
    {iv : Interval} (hIn : InInterval off iv) (hBound : iv.hi + w ≤ len) :
    uncheckedRead buf off = checkedRead buf len off w :=
  unchecked_read_eq_checked buf len off w (interval_upper_implies_safe hIn hBound)

/-- Strided `Fin N` loop eliminates per-iteration u32 read bounds checks. -/
theorem step_stride_eliminates_read_check {N : Nat} (buf : Nat → Nat) (len : Nat)
    (i : Fin N) (hLen : 4 * N ≤ len) :
    uncheckedRead buf (4 * i.val) = checkedRead buf len (4 * i.val) 4 :=
  unchecked_read_eq_checked buf len (4 * i.val) 4 (step_stride_in_bounds i hLen)

/-! ## Section 4: Information-Theoretic Anti-Silent-Zero Theorem -/

/-- A function `f : α → β` is injective (zero Landauer fiber collapse / `Erase(0)`). -/
def IsInjective {α β : Type} (f : α → β) : Prop :=
  ∀ x y : α, f x = f y → x = y

/-- A function `f : α → β` has a fiber collision (mandatory Landauer erasure). -/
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

/-- Any two out-of-bounds addresses `o1, o2 ≥ len` with `w ≥ 1` collapse silently to `0`. -/
theorem silent_zero_oob_collapse (buf : Nat → Nat) (len w o1 o2 : Nat)
    (hw : 1 ≤ w) (h1 : len ≤ o1) (h2 : len ≤ o2) :
    checkedRead buf len o1 w = 0 ∧
    checkedRead buf len o2 w = 0 ∧
    checkedRead buf len o1 w = checkedRead buf len o2 w := by
  have hNot1 : ¬ (o1 + w ≤ len) := by omega
  have hNot2 : ¬ (o2 + w ≤ len) := by omega
  have hEq1 : checkedRead buf len o1 w = 0 := by
    unfold checkedRead
    simp only [hNot1, ↓reduceIte]
  have hEq2 : checkedRead buf len o2 w = 0 := by
    unfold checkedRead
    simp only [hNot2, ↓reduceIte]
  exact ⟨hEq1, hEq2, hEq1.trans hEq2.symm⟩

/-- Information-theoretic anti-silent-zero law: for ANY buffer `buf` (even injective)
    and any positive width `w ≥ 1`, silent-zero OOB fallback produces a mandatory
    fiber collision (`HasCollision`) and destroys injectivity (`¬ IsInjective`). -/
theorem silent_zero_oob_is_erasure (buf : Nat → Nat) (len w : Nat) (hw : 1 ≤ w) :
    HasCollision (fun o => checkedRead buf len o w) ∧
    ¬ IsInjective (fun o => checkedRead buf len o w) := by
  have hCol : HasCollision (fun o => checkedRead buf len o w) := by
    refine ⟨len, len + 1, ?_, ?_⟩
    · omega
    · exact (silent_zero_oob_collapse buf len w len (len + 1) hw
        (Nat.le_refl len) (Nat.le_succ len)).2.2
  have hNotInj : ¬ IsInjective (fun o => checkedRead buf len o w) := by
    rw [zero_erasure_iff_injective]
    intro hNo
    exact hNo hCol
  exact ⟨hCol, hNotInj⟩

/-- Silent OOB write drop also causes unverified Landauer erasure: distinct written values
    `v1 ≠ v2` at any OOB address `off ≥ len` collapse to the identical unchanged buffer. -/
theorem silent_noop_oob_write_is_erasure (buf : Nat → Nat) (len off w : Nat)
    (hw : 1 ≤ w) (hOob : len ≤ off) :
    HasCollision (fun val => checkedWrite buf len off w val) ∧
    ¬ IsInjective (fun val => checkedWrite buf len off w val) := by
  have hNot : ¬ (off + w ≤ len) := by omega
  have hCol : HasCollision (fun val => checkedWrite buf len off w val) := by
    refine ⟨0, 1, by decide, ?_⟩
    unfold checkedWrite
    simp only [hNot, ↓reduceIte]
  have hNotInj : ¬ IsInjective (fun val => checkedWrite buf len off w val) := by
    rw [zero_erasure_iff_injective]
    intro hNo
    exact hNo hCol
  exact ⟨hCol, hNotInj⟩

/-- Static `E0302` proof-carrying address domain: every address carries `off + w ≤ len`. -/
abbrev ProvenAddr (len w : Nat) := { o : Nat // o + w ≤ len }

/-- Checked read restricted to statically proved addresses (`E0302` gate). -/
def gatedRead (buf : Nat → Nat) (len w : Nat) (p : ProvenAddr len w) : Nat :=
  checkedRead buf len p.val w

/-- Strict static bounds gate (`E0302`) eliminates OOB silent-zero erasure:
    (1) for every proved address `o + w ≤ len`, `checkedRead = uncheckedRead`;
    (2) whenever `buf` is injective, `gatedRead` preserves strict `Erase(0)` injectivity
        with zero fiber collisions. -/
theorem strict_bounds_eliminates_oob_erasure (buf : Nat → Nat) (len w : Nat) :
    (∀ o : Nat, o + w ≤ len → checkedRead buf len o w = uncheckedRead buf o) ∧
    (IsInjective buf → IsInjective (gatedRead buf len w) ∧ ¬ HasCollision (gatedRead buf len w)) := by
  refine ⟨?_, ?_⟩
  · intro o hSafe
    exact (unchecked_read_eq_checked buf len o w hSafe).symm
  · intro hBufInj
    have hGateInj : IsInjective (gatedRead buf len w) := by
      intro p q hEq
      unfold gatedRead at hEq
      rw [← unchecked_read_eq_checked buf len p.val w p.property,
          ← unchecked_read_eq_checked buf len q.val w q.property] at hEq
      unfold uncheckedRead at hEq
      exact Subtype.ext (hBufInj p.val q.val hEq)
    exact ⟨hGateInj, (zero_erasure_iff_injective _).mp hGateInj⟩

/-! ## Section 5: Direct-Product Ring `R4` 16-Byte Bounds Theorem -/

/-- 4-lane word vector corresponding to direct-product ring `R^4` (four 32-bit lanes). -/
structure R4Words where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  deriving DecidableEq

/-- Single 16-byte proof `off + 16 ≤ len` discharges all four 32-bit lane bounds
    (`off + 0`, `off + 4`, `off + 8`, `off + 12`, each of width 4 bytes) simultaneously. -/
theorem r4_bounds_implies_all_lanes_safe {off len : Nat} (h : off + 16 ≤ len) :
    SafeAccess (off + 0) 4 len ∧
    SafeAccess (off + 4) 4 len ∧
    SafeAccess (off + 8) 4 len ∧
    SafeAccess (off + 12) 4 len := by
  unfold SafeAccess
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Indexed lane version: for any lane `k : Fin 4`, `off + 16 ≤ len` implies
    `SafeAccess (off + 4 * k.val) 4 len`. -/
theorem r4_lane_safe_for_fin4 {off len : Nat} (h : off + 16 ≤ len) (k : Fin 4) :
    SafeAccess (off + 4 * k.val) 4 len := by
  unfold SafeAccess
  have hk : k.val < 4 := k.isLt
  omega

/-- 16-byte `R4` vector loop stride rule (`i << 4`): `16 * N ≤ len → 16 * i.val + 16 ≤ len`. -/
theorem r4_step_stride16_in_bounds {N len : Nat} (i : Fin N) (hLen : 16 * N ≤ len) :
    SafeAccess (16 * i.val) 16 len :=
  step_general_stride_in_bounds i hLen

/-- Checked 4-lane `R4` load (4 individual bounds-checked 32-bit lane reads). -/
def r4CheckedLoad (buf : Nat → Nat) (len off : Nat) : R4Words :=
  ⟨checkedRead buf len (off + 0) 4,
   checkedRead buf len (off + 4) 4,
   checkedRead buf len (off + 8) 4,
   checkedRead buf len (off + 12) 4⟩

/-- Unchecked 4-lane `R4` load (direct 16-byte vector load after 1 static proof). -/
def r4UncheckedLoad (buf : Nat → Nat) (off : Nat) : R4Words :=
  ⟨uncheckedRead buf (off + 0),
   uncheckedRead buf (off + 4),
   uncheckedRead buf (off + 8),
   uncheckedRead buf (off + 12)⟩

/-- One static 16-byte proof eliminates all 4 per-lane bounds checks in `r4_load`. -/
theorem r4_load_unchecked_eq_checked (buf : Nat → Nat) (len off : Nat)
    (h : off + 16 ≤ len) :
    r4UncheckedLoad buf off = r4CheckedLoad buf len off := by
  obtain ⟨h0, h1, h2, h3⟩ := r4_bounds_implies_all_lanes_safe h
  unfold r4UncheckedLoad r4CheckedLoad
  rw [unchecked_read_eq_checked buf len (off + 0) 4 h0,
      unchecked_read_eq_checked buf len (off + 4) 4 h1,
      unchecked_read_eq_checked buf len (off + 8) 4 h2,
      unchecked_read_eq_checked buf len (off + 12) 4 h3]

/-- Checked 4-lane `R4` store (4 individual bounds-checked 32-bit lane writes). -/
def r4CheckedStore (buf : Nat → Nat) (len off : Nat) (v : R4Words) : Nat → Nat :=
  let b0 := checkedWrite buf len (off + 0) 4 v.w0
  let b1 := checkedWrite b0 len (off + 4) 4 v.w1
  let b2 := checkedWrite b1 len (off + 8) 4 v.w2
  checkedWrite b2 len (off + 12) 4 v.w3

/-- Unchecked 4-lane `R4` store (direct 16-byte vector store after 1 static proof). -/
def r4UncheckedStore (buf : Nat → Nat) (off : Nat) (v : R4Words) : Nat → Nat :=
  let b0 := uncheckedWrite buf (off + 0) v.w0
  let b1 := uncheckedWrite b0 (off + 4) v.w1
  let b2 := uncheckedWrite b1 (off + 8) v.w2
  uncheckedWrite b2 (off + 12) v.w3

/-- One static 16-byte proof eliminates all 4 per-lane bounds checks in `r4_store`. -/
theorem r4_store_unchecked_eq_checked (buf : Nat → Nat) (len off : Nat) (v : R4Words)
    (h : off + 16 ≤ len) :
    r4UncheckedStore buf off v = r4CheckedStore buf len off v := by
  obtain ⟨h0, h1, h2, h3⟩ := r4_bounds_implies_all_lanes_safe h
  dsimp only [r4UncheckedStore, r4CheckedStore]
  rw [← unchecked_write_eq_checked buf len (off + 0) 4 v.w0 h0,
      ← unchecked_write_eq_checked _ len (off + 4) 4 v.w1 h1,
      ← unchecked_write_eq_checked _ len (off + 8) 4 v.w2 h2,
      ← unchecked_write_eq_checked _ len (off + 12) 4 v.w3 h3]

/-- Exact 4-lane store-load roundtrip under a single 16-byte static proof `off + 16 ≤ len`:
    the four lane offsets `off+0, off+4, off+8, off+12` are pairwise disjoint. -/
theorem r4_store_load_roundtrip (buf : Nat → Nat) (len off : Nat) (v : R4Words)
    (h : off + 16 ≤ len) :
    r4CheckedLoad (r4CheckedStore buf len off v) len off = v := by
  rw [← r4_load_unchecked_eq_checked _ len off h]
  rw [← r4_store_unchecked_eq_checked buf len off v h]
  cases v with
  | mk w0 w1 w2 w3 =>
    unfold r4UncheckedLoad r4UncheckedStore uncheckedRead uncheckedWrite
    have h04 : off + 0 ≠ off + 4 := by omega
    have h08 : off + 0 ≠ off + 8 := by omega
    have h0c : off + 0 ≠ off + 12 := by omega
    have h48 : off + 4 ≠ off + 8 := by omega
    have h4c : off + 4 ≠ off + 12 := by omega
    have h8c : off + 8 ≠ off + 12 := by omega
    simp only [h04, h08, h0c, h48, h4c, h8c, ↓reduceIte]

end SeedBoundsProof
