/-
  Seed.SeedReversible — Pure-Init Lean 4 Formalization of
  Pillar 3: Bidirectional Reversible Computation & Exact Adjoints (Seed v4.0)
  ==============================================================================
  Standalone Pure-`Init` (0 `import`, 0 `sorry`, 0 `axiom`, 0 `native_decide`,
  0 `set_option`, 0 `.olean`).

  Formalizes:
    1. `Bij` bijection structure with identity, inverse (`symm`),
       composition closure (`bij_comp`), and inverse involution (`bij_inv_inv`)
    2. Injectivity and surjectivity consequences of `Bij`
    3. Exact bijections over fixed-width two's-complement words `BitVec w`:
       - `addConst` / `subConst` (modular addition/subtraction)
       - `xorConst` (self-inverse XOR)
       - `negBij` (self-inverse two's-complement negation)
       - `notBij` (self-inverse bitwise NOT)
       - `rotlBij` / `rotrBij` (exact cyclic bit rotation)
    4. Exact Feistel step `(a, b) ↦ (a, b ^^^ f a)` for ANY (possibly lossy) `f`
       and additive Feistel step `(a, b) ↦ (a, b + f a)`
    5. Composed ARX round bijection with reverse-order adjoint inverse
    6. Landauer impossibility theorem `non_injective_no_inverse` and concrete
       corollaries for lossy bit-masking (`x &&& 0xFF`) and right-shift (`x >>> 1`)
-/

namespace SeedReversible

/-! ## 1. Bijection Structure, Composition Closure & Inverse Involution -/

/-- Constructive bijection between types `α` and `β`. -/
structure Bij (α β : Type) where
  toFun : α → β
  invFun : β → α
  leftInv : ∀ x : α, invFun (toFun x) = x
  rightInv : ∀ y : β, toFun (invFun y) = y

/-- Identity bijection. -/
def bij_id (α : Type) : Bij α α where
  toFun := fun x => x
  invFun := fun x => x
  leftInv := fun _ => rfl
  rightInv := fun _ => rfl

/-- Exact inverse (adjoint) of a bijection. -/
def Bij.symm {α β : Type} (b : Bij α β) : Bij β α where
  toFun := b.invFun
  invFun := b.toFun
  leftInv := b.rightInv
  rightInv := b.leftInv

/-- Composition closure: the composition of two bijections is a bijection whose
    inverse applies the individual inverses in reverse order. -/
def bij_comp {α β γ : Type} (f : Bij α β) (g : Bij β γ) : Bij α γ where
  toFun := fun x => g.toFun (f.toFun x)
  invFun := fun z => f.invFun (g.invFun z)
  leftInv := fun x => by
    show f.invFun (g.invFun (g.toFun (f.toFun x))) = x
    rw [g.leftInv, f.leftInv]
  rightInv := fun z => by
    show g.toFun (f.toFun (f.invFun (g.invFun z))) = z
    rw [f.rightInv, g.rightInv]

/-- Inverse involution: taking the inverse twice recovers the exact original bijection. -/
theorem bij_inv_inv {α β : Type} (b : Bij α β) : b.symm.symm = b := by
  cases b
  rfl

/-- Inverse of a composition reverses order: `(g ∘ f)⁻¹ = f⁻¹ ∘ g⁻¹`. -/
theorem bij_comp_symm {α β γ : Type} (f : Bij α β) (g : Bij β γ) :
    (bij_comp f g).symm = bij_comp g.symm f.symm := rfl

/-- Every bijection is injective. -/
theorem bij_injective {α β : Type} (b : Bij α β) {x₁ x₂ : α}
    (h : b.toFun x₁ = b.toFun x₂) : x₁ = x₂ := by
  have := congrArg b.invFun h
  rw [b.leftInv, b.leftInv] at this
  exact this

/-- Every bijection is surjective. -/
theorem bij_surjective {α β : Type} (b : Bij α β) (y : β) :
    ∃ x : α, b.toFun x = y :=
  ⟨b.invFun y, b.rightInv y⟩

/-- Composition is associative. -/
theorem bij_comp_assoc {α β γ δ : Type}
    (f : Bij α β) (g : Bij β γ) (h : Bij γ δ) :
    bij_comp (bij_comp f g) h = bij_comp f (bij_comp g h) := rfl

/-! ## 2. Exact Modular Word Bijections (`BitVec w`, including `BitVec 64`) -/

/-- Exact invertibility of modular addition by a constant (`subConst k` is its inverse). -/
def addConst {w : Nat} (k : BitVec w) : Bij (BitVec w) (BitVec w) where
  toFun := fun x => x + k
  invFun := fun y => y - k
  leftInv := fun x => by
    exact BitVec.add_sub_cancel x k
  rightInv := fun y => by
    exact BitVec.sub_add_cancel y k

/-- Exact invertibility of modular subtraction by a constant (`addConst k` is its inverse). -/
def subConst {w : Nat} (k : BitVec w) : Bij (BitVec w) (BitVec w) :=
  (addConst k).symm

/-- Exact roundtrip laws relating `addConst` and `subConst`. -/
theorem addConst_subConst_roundtrip {w : Nat} (k x : BitVec w) :
    (subConst k).toFun ((addConst k).toFun x) = x ∧
    (addConst k).toFun ((subConst k).toFun x) = x :=
  ⟨(addConst k).leftInv x, (addConst k).rightInv x⟩

/-- Exact self-inverse XOR with a constant. -/
def xorConst {w : Nat} (k : BitVec w) : Bij (BitVec w) (BitVec w) where
  toFun := fun x => x ^^^ k
  invFun := fun y => y ^^^ k
  leftInv := fun x => by
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rightInv := fun y => by
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- XOR with a constant is an exact involution. -/
theorem xorConst_involution {w : Nat} (k x : BitVec w) :
    (x ^^^ k) ^^^ k = x :=
  (xorConst k).leftInv x

/-- Two's-complement negation is an exact self-inverse bijection. -/
def negBij {w : Nat} : Bij (BitVec w) (BitVec w) where
  toFun := fun x => -x
  invFun := fun y => -y
  leftInv := fun _ => BitVec.neg_neg
  rightInv := fun _ => BitVec.neg_neg

/-- Bitwise NOT is an exact self-inverse bijection. -/
def notBij {w : Nat} : Bij (BitVec w) (BitVec w) where
  toFun := fun x => ~~~x
  invFun := fun y => ~~~y
  leftInv := fun _ => BitVec.not_not
  rightInv := fun _ => BitVec.not_not

/-- Helper: cyclic left-then-right bit rotation restores every bit identically. -/
private theorem rotl_rotr_cancel {w : Nat} (x : BitVec w) (r : Nat) :
    (x.rotateLeft r).rotateRight r = x := by
  by_cases hw : w = 0
  · subst hw
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    omega
  · have hpos : 0 < w := Nat.pos_of_ne_zero hw
    have hrm : r % w < w := Nat.mod_lt _ hpos
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft, hi, decide_true,
               Bool.true_and]
    repeat (first | split | (have : w - r % w + (r % w + i) < w := by omega; omega) | simp_all)
    all_goals try (congr 1; omega)
    all_goals try (have hd : decide (r % w + i < w) = true := decide_eq_true (by omega); simp_all; congr 1; omega)
    all_goals try (have hd : decide (i - (w - r % w) < w) = true := decide_eq_true (by omega); simp_all; congr 1; omega)

/-- Helper: cyclic right-then-left bit rotation restores every bit identically. -/
private theorem rotr_rotl_cancel {w : Nat} (x : BitVec w) (r : Nat) :
    (x.rotateRight r).rotateLeft r = x := by
  by_cases hw : w = 0
  · subst hw
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    omega
  · have hpos : 0 < w := Nat.pos_of_ne_zero hw
    have hrm : r % w < w := Nat.mod_lt _ hpos
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, hi, decide_true,
               Bool.true_and]
    repeat (first | split | simp_all)
    all_goals try (congr 1; omega)
    all_goals try (have hd : decide (w - r % w + i < w) = true := decide_eq_true (by omega); simp_all; congr 1; omega)
    all_goals try (have hd : decide (i - r % w < w) = true := decide_eq_true (by omega); simp_all; congr 1; omega)

/-- Exact cyclic rotation bijection (`rotl` with inverse `rotr`). -/
def rotlBij {w : Nat} (r : Nat) : Bij (BitVec w) (BitVec w) where
  toFun := fun x => x.rotateLeft r
  invFun := fun y => y.rotateRight r
  leftInv := fun x => rotl_rotr_cancel x r
  rightInv := fun y => rotr_rotl_cancel y r

/-- Exact cyclic right rotation bijection (`rotr` with inverse `rotl`). -/
def rotrBij {w : Nat} (r : Nat) : Bij (BitVec w) (BitVec w) :=
  (rotlBij r).symm

/-! ## 3. Exact Feistel Step Bijections (Even for Arbitrary Lossy Round Functions) -/

/-- Classical XOR Feistel step `(a, b) ↦ (a, b ^^^ f a)`:
    exact self-inverse bijection for ANY (even non-injective) round function `f`. -/
def feistelStep {α : Type} {w : Nat} (f : α → BitVec w) :
    Bij (α × BitVec w) (α × BitVec w) where
  toFun := fun p => (p.1, p.2 ^^^ f p.1)
  invFun := fun p => (p.1, p.2 ^^^ f p.1)
  leftInv := fun p => by
    cases p with
    | mk a b =>
      dsimp only
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rightInv := fun p => by
    cases p with
    | mk a b =>
      dsimp only
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Explicit Feistel step roundtrip identity: `(a, b) ↦ (a, b ^^^ f a)` applied twice is `id`. -/
theorem feistel_step_involutive {α : Type} {w : Nat} (f : α → BitVec w) (a : α) (b : BitVec w) :
    (feistelStep f).toFun ((feistelStep f).toFun (a, b)) = (a, b) :=
  (feistelStep f).leftInv (a, b)

/-- Modular additive Feistel step `(a, b) ↦ (a, b + f a)` with inverse `(a, b) ↦ (a, b - f a)`. -/
def feistelAddStep {α : Type} {w : Nat} (f : α → BitVec w) :
    Bij (α × BitVec w) (α × BitVec w) where
  toFun := fun p => (p.1, p.2 + f p.1)
  invFun := fun p => (p.1, p.2 - f p.1)
  leftInv := fun p => by
    cases p with
    | mk a b =>
      dsimp only
      rw [BitVec.add_sub_cancel]
  rightInv := fun p => by
    cases p with
    | mk a b =>
      dsimp only
      rw [BitVec.sub_add_cancel]

/-- Swapping two lanes `(a, b) ↦ (b, a)` is an exact self-inverse bijection. -/
def swapBij (α : Type) : Bij (α × α) (α × α) where
  toFun := fun p => (p.2, p.1)
  invFun := fun p => (p.2, p.1)
  leftInv := fun p => by cases p; rfl
  rightInv := fun p => by cases p; rfl

/-- Multi-step ARX bijection composed via `bij_comp`:
    `x ↦ rotl(x + k1, r) ^^^ k2`, whose synthesized adjoint is
    `y ↦ rotr(y ^^^ k2, r) - k1`. -/
def arxRoundBij {w : Nat} (k1 k2 : BitVec w) (r : Nat) : Bij (BitVec w) (BitVec w) :=
  bij_comp (addConst k1) (bij_comp (rotlBij r) (xorConst k2))

/-- Exact synthesized reverse-order adjoint theorem for `arxRoundBij`. -/
theorem arx_round_inverse_exact {w : Nat} (k1 k2 : BitVec w) (r : Nat) (x y : BitVec w) :
    ((y ^^^ k2).rotateRight r - k1 =
      (arxRoundBij k1 k2 r).invFun y) ∧
    (arxRoundBij k1 k2 r).invFun ((arxRoundBij k1 k2 r).toFun x) = x ∧
    (arxRoundBij k1 k2 r).toFun ((arxRoundBij k1 k2 r).invFun y) = y :=
  ⟨rfl, (arxRoundBij k1 k2 r).leftInv x, (arxRoundBij k1 k2 r).rightInv y⟩

/-! ## 4. Landauer Impossibility Theorem (Non-Injective Ops Have No Inverse) -/

/-- Landauer impossibility: if a function `f` collapses two distinct inputs
    (`x₁ ≠ x₂` yet `f x₁ = f x₂`), then NO left inverse `g` can exist. -/
theorem non_injective_no_inverse {α β : Type} (f : α → β)
    (x₁ x₂ : α) (hne : x₁ ≠ x₂) (hcoll : f x₁ = f x₂) :
    ¬ ∃ g : β → α, ∀ x : α, g (f x) = x := by
  intro ⟨g, hg⟩
  have h1 : g (f x₁) = x₁ := hg x₁
  have h2 : g (f x₂) = x₂ := hg x₂
  have heq : x₁ = x₂ := by
    rw [← h1, hcoll, h2]
  exact hne heq

/-- Concrete corollary: lossy byte truncation `x ↦ x &&& 0xFF` on 64-bit words
    erases upper 56 bits and admits no inverse. -/
def maskByte64 (x : BitVec 64) : BitVec 64 :=
  x &&& 0x00000000000000FF#64

theorem mask_byte_no_inverse :
    ¬ ∃ g : BitVec 64 → BitVec 64, ∀ x : BitVec 64, g (maskByte64 x) = x := by
  refine non_injective_no_inverse maskByte64 0#64 256#64 ?_ ?_
  · decide
  · decide

/-- Concrete corollary: logical right shift `x ↦ x >>> 1` on 64-bit words
    erases the LSB and admits no inverse. -/
def shr1_64 (x : BitVec 64) : BitVec 64 :=
  x >>> 1

theorem shr1_no_inverse :
    ¬ ∃ g : BitVec 64 → BitVec 64, ∀ x : BitVec 64, g (shr1_64 x) = x := by
  refine non_injective_no_inverse shr1_64 0#64 1#64 ?_ ?_
  · decide
  · decide

end SeedReversible
