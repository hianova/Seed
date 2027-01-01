/- SPDX-License-Identifier: MIT -/
/-
  Seed.SeedEquivSSOT — Pure-Init Lean 4 Formalization of
  Equivalence-Class SSOT & Multi-Profile Cost Projection (Seed v4.0, Pillar 4)
  ==============================================================================
  Standalone Pure-`Init` (0 `import`, 0 `sorry`, 0 `axiom`, 0 `native_decide`,
  0 `set_option`, 0 `.olean`).

  Formalizes:
    1. Pure Seed expression syntax (`Expr`) and exact 64-bit bitvector semantics (`eval`).
    2. Semantic equivalence (`Equiv`) as an equivalence relation with full congruence
       across every operator constructor.
    3. Sound equivalence classes (`EClass`) preserving closure under sound rewrites
       and union/merge operations.
    4. Abstract hardware `CostModel` and minimum-cost representative extraction (`extract`).
    5. `multi_profile_semantic_invariance`: for ANY two distinct cost models `c1 c2`,
       extracting optimal trees from the same sound `EClass` yields identical denotations:
         `eval env (extract c1 ec) = eval env (extract c2 ec)`.
    6. Exact soundness proofs for all E-Graph algebraic/strength-reduction/factoring rules
       implemented in `compiler/seed_project.c`.
    7. Concrete hardware profile instances (`gprCost`, `wasmCost`, `gpuCost`) with a
       machine-checked divergence witness proving they select genuinely distinct ASTs
       with identical semantics.
-/

namespace SeedEquivSSOT

/-! ## 1. Expression AST & Exact UInt64 Denotational Semantics -/

/-- Pure side-effect-free expression language matching Seed's SDAG E-Graph fragment. -/
inductive Expr where
  | const  : UInt64 → Expr
  | var    : Nat → Expr
  | add    : Expr → Expr → Expr
  | sub    : Expr → Expr → Expr
  | mul    : Expr → Expr → Expr
  | bxor   : Expr → Expr → Expr
  | bor    : Expr → Expr → Expr
  | band   : Expr → Expr → Expr
  | shl    : Expr → Expr → Expr
  | shr    : Expr → Expr → Expr
  | bnot   : Expr → Expr
  | neg    : Expr → Expr
  | rotl   : Expr → UInt64 → Expr
  | rotr   : Expr → UInt64 → Expr
  | select : Expr → Expr → Expr → Expr

/-- Exact 64-bit left rotation over `UInt64` (shift amount masked mod 64). -/
def rotl64 (x k : UInt64) : UInt64 :=
  let s := k &&& (63 : UInt64)
  let r := ((64 : UInt64) - s) &&& (63 : UInt64)
  (x <<< s) ||| (x >>> r)

/-- Exact 64-bit right rotation over `UInt64` (shift amount masked mod 64). -/
def rotr64 (x k : UInt64) : UInt64 :=
  let s := k &&& (63 : UInt64)
  let r := ((64 : UInt64) - s) &&& (63 : UInt64)
  (x >>> s) ||| (x <<< r)

/-- Environment mapping De Bruijn variable indices to exact `UInt64` values. -/
abbrev Env := Nat → UInt64

/-- Total denotational evaluator over `UInt64`. -/
def eval (env : Env) : Expr → UInt64
  | .const v       => v
  | .var i         => env i
  | .add a b       => eval env a + eval env b
  | .sub a b       => eval env a - eval env b
  | .mul a b       => eval env a * eval env b
  | .bxor a b      => eval env a ^^^ eval env b
  | .bor a b       => eval env a ||| eval env b
  | .band a b      => eval env a &&& eval env b
  | .shl a b       => eval env a <<< eval env b
  | .shr a b       => eval env a >>> eval env b
  | .bnot a        => ~~~(eval env a)
  | .neg a         => 0 - eval env a
  | .rotl a k      => rotl64 (eval env a) k
  | .rotr a k      => rotr64 (eval env a) k
  | .select c t e  => if eval env c ≠ 0 then eval env t else eval env e

/-! ## 2. Semantic Equivalence Relation & Full Congruence Preservation -/

/-- Exact extensional equivalence across all possible environments `Env`. -/
def Equiv (e1 e2 : Expr) : Prop :=
  ∀ env : Env, eval env e1 = eval env e2

theorem equiv_refl (e : Expr) : Equiv e e :=
  fun _ => rfl

theorem equiv_symm {e1 e2 : Expr} (h : Equiv e1 e2) : Equiv e2 e1 :=
  fun env => (h env).symm

theorem equiv_trans {e1 e2 e3 : Expr} (h1 : Equiv e1 e2) (h2 : Equiv e2 e3) : Equiv e1 e3 :=
  fun env => (h1 env).trans (h2 env)

theorem equiv_add_cong {a1 a2 b1 b2 : Expr} (ha : Equiv a1 a2) (hb : Equiv b1 b2) :
    Equiv (.add a1 b1) (.add a2 b2) := by
  intro env; simp only [eval, ha env, hb env]

theorem equiv_sub_cong {a1 a2 b1 b2 : Expr} (ha : Equiv a1 a2) (hb : Equiv b1 b2) :
    Equiv (.sub a1 b1) (.sub a2 b2) := by
  intro env; simp only [eval, ha env, hb env]

theorem equiv_mul_cong {a1 a2 b1 b2 : Expr} (ha : Equiv a1 a2) (hb : Equiv b1 b2) :
    Equiv (.mul a1 b1) (.mul a2 b2) := by
  intro env; simp only [eval, ha env, hb env]

theorem equiv_bxor_cong {a1 a2 b1 b2 : Expr} (ha : Equiv a1 a2) (hb : Equiv b1 b2) :
    Equiv (.bxor a1 b1) (.bxor a2 b2) := by
  intro env; simp only [eval, ha env, hb env]

theorem equiv_bor_cong {a1 a2 b1 b2 : Expr} (ha : Equiv a1 a2) (hb : Equiv b1 b2) :
    Equiv (.bor a1 b1) (.bor a2 b2) := by
  intro env; simp only [eval, ha env, hb env]

theorem equiv_band_cong {a1 a2 b1 b2 : Expr} (ha : Equiv a1 a2) (hb : Equiv b1 b2) :
    Equiv (.band a1 b1) (.band a2 b2) := by
  intro env; simp only [eval, ha env, hb env]

theorem equiv_shl_cong {a1 a2 b1 b2 : Expr} (ha : Equiv a1 a2) (hb : Equiv b1 b2) :
    Equiv (.shl a1 b1) (.shl a2 b2) := by
  intro env; simp only [eval, ha env, hb env]

theorem equiv_shr_cong {a1 a2 b1 b2 : Expr} (ha : Equiv a1 a2) (hb : Equiv b1 b2) :
    Equiv (.shr a1 b1) (.shr a2 b2) := by
  intro env; simp only [eval, ha env, hb env]

theorem equiv_bnot_cong {a1 a2 : Expr} (ha : Equiv a1 a2) :
    Equiv (.bnot a1) (.bnot a2) := by
  intro env; simp only [eval, ha env]

theorem equiv_neg_cong {a1 a2 : Expr} (ha : Equiv a1 a2) :
    Equiv (.neg a1) (.neg a2) := by
  intro env; simp only [eval, ha env]

theorem equiv_rotl_cong {a1 a2 : Expr} (k : UInt64) (ha : Equiv a1 a2) :
    Equiv (.rotl a1 k) (.rotl a2 k) := by
  intro env; simp only [eval, ha env]

theorem equiv_rotr_cong {a1 a2 : Expr} (k : UInt64) (ha : Equiv a1 a2) :
    Equiv (.rotr a1 k) (.rotr a2 k) := by
  intro env; simp only [eval, ha env]

theorem equiv_select_cong {c1 c2 t1 t2 e1 e2 : Expr}
    (hc : Equiv c1 c2) (ht : Equiv t1 t2) (he : Equiv e1 e2) :
    Equiv (.select c1 t1 e1) (.select c2 t2 e2) := by
  intro env; simp only [eval, hc env, ht env, he env]

/-! ## 3. Sound Equivalence Classes (SSOT) -/

/-- A sound, nonempty equivalence class: every member is semantically equivalent to `rep`. -/
structure EClass where
  rep     : Expr
  alts    : List Expr
  sound   : ∀ e, e ∈ alts → Equiv e rep

/-- All expressions stored inside an `EClass`. -/
def EClass.members (ec : EClass) : List Expr :=
  ec.rep :: ec.alts

/-- Every expression in `ec.members` is semantically equivalent to `ec.rep`. -/
theorem eclass_mem_equiv_rep (ec : EClass) {e : Expr} (he : e ∈ ec.members) :
    Equiv e ec.rep := by
  cases he with
  | head => exact equiv_refl ec.rep
  | tail _ h => exact ec.sound e h

/-- Any two expressions inside the same sound `EClass` are semantically equivalent. -/
theorem eclass_all_equiv (ec : EClass) {e1 e2 : Expr}
    (h1 : e1 ∈ ec.members) (h2 : e2 ∈ ec.members) :
    Equiv e1 e2 :=
  equiv_trans (eclass_mem_equiv_rep ec h1) (equiv_symm (eclass_mem_equiv_rep ec h2))

/-- Singleton equivalence class containing one seed expression. -/
def EClass.singleton (e : Expr) : EClass :=
  { rep := e, alts := [], sound := fun _ h => nomatch h }

/-- Inserting a provably equivalent expression preserves the `EClass` soundness invariant. -/
def EClass.insert (ec : EClass) (e : Expr) (h : Equiv e ec.rep) : EClass :=
  { rep := ec.rep
    alts := e :: ec.alts
    sound := fun x hx => by
      cases hx with
      | head => exact h
      | tail _ ht => exact ec.sound x ht }

/-- Merging (unioning) two sound `EClass`es whose representatives are equivalent
    yields a sound combined `EClass`. -/
def EClass.merge (c1 c2 : EClass) (hrep : Equiv c2.rep c1.rep) : EClass :=
  { rep := c1.rep
    alts := c1.alts ++ (c2.rep :: c2.alts)
    sound := fun x hx => by
      cases List.mem_append.mp hx with
      | inl h1 => exact c1.sound x h1
      | inr h2 =>
        cases h2 with
        | head => exact hrep
        | tail _ ht => exact equiv_trans (c2.sound x ht) hrep }

/-! ## 4. Hardware CostModel Abstraction & Optimal Extraction -/

/-- Abstract target hardware cost model assigning a pure `Nat` cost to any expression tree. -/
structure CostModel where
  name : String
  cost : Expr → Nat

/-- Auxiliary minimum-cost fold across a candidate list, seeded with current best. -/
def extractMinAux (cm : CostModel) (best : Expr) : List Expr → Expr
  | []      => best
  | e :: es =>
    if cm.cost e < cm.cost best then
      extractMinAux cm e es
    else
      extractMinAux cm best es

/-- Extract the minimum-cost representative from an `EClass` under hardware profile `cm`. -/
def extract (cm : CostModel) (ec : EClass) : Expr :=
  extractMinAux cm ec.rep ec.alts

theorem extractMinAux_mem (cm : CostModel) (best : Expr) (es : List Expr) :
    extractMinAux cm best es ∈ best :: es := by
  induction es generalizing best with
  | nil => exact List.Mem.head []
  | cons e rest ih =>
    unfold extractMinAux
    split
    · have hm := ih e
      exact List.Mem.tail best hm
    · have hm := ih best
      rcases List.mem_cons.mp hm with heq | ht
      · rw [heq]; exact List.Mem.head (e :: rest)
      · exact List.Mem.tail _ (List.Mem.tail _ ht)

/-- Every extracted representative is a genuine member of the source `EClass`. -/
theorem extract_mem (cm : CostModel) (ec : EClass) :
    extract cm ec ∈ ec.members :=
  extractMinAux_mem cm ec.rep ec.alts

theorem extractMinAux_le_best (cm : CostModel) (best : Expr) (es : List Expr) :
    cm.cost (extractMinAux cm best es) ≤ cm.cost best := by
  induction es generalizing best with
  | nil => exact Nat.le_refl _
  | cons e rest ih =>
    unfold extractMinAux
    split
    · next h => exact Nat.le_trans (ih e) (Nat.le_of_lt h)
    · exact ih best

theorem extractMinAux_le_mem (cm : CostModel) (best : Expr) (es : List Expr)
    {x : Expr} (hx : x ∈ best :: es) :
    cm.cost (extractMinAux cm best es) ≤ cm.cost x := by
  induction es generalizing best with
  | nil =>
    cases hx with
    | head => exact Nat.le_refl _
    | tail _ ht => exact nomatch ht
  | cons e rest ih =>
    unfold extractMinAux
    split
    · next h =>
      cases hx with
      | head => exact Nat.le_trans (extractMinAux_le_best cm e rest) (Nat.le_of_lt h)
      | tail _ ht => exact ih e ht
    · next h =>
      rcases List.mem_cons.mp hx with heq | ht
      · rw [heq]; exact extractMinAux_le_best cm best rest
      · rcases List.mem_cons.mp ht with heq2 | hr
        · rw [heq2]; exact Nat.le_trans (extractMinAux_le_best cm best rest) (Nat.le_of_not_lt h)
        · exact ih best (List.Mem.tail _ hr)

/-- Optimality: the extracted expression has cost ≤ every alternative in the `EClass`. -/
theorem extract_optimal (cm : CostModel) (ec : EClass) {e : Expr} (he : e ∈ ec.members) :
    cm.cost (extract cm ec) ≤ cm.cost e :=
  extractMinAux_le_mem cm ec.rep ec.alts he

/-! ## 5. Multi-Profile Semantic Invariance Theorem -/

/-- **Main Theorem (`multi_profile_semantic_invariance`)**:
    For ANY sound equivalence class `ec` and ANY two distinct hardware cost models
    `c1`, `c2` (e.g., GPR, WASM, GPU), extracting minimum-cost representatives under
    `c1` and `c2` yields semantically identical denotations for every input environment. -/
theorem multi_profile_semantic_invariance
    (ec : EClass) (c1 c2 : CostModel) (env : Env) :
    eval env (extract c1 ec) = eval env (extract c2 ec) :=
  eclass_all_equiv ec (extract_mem c1 ec) (extract_mem c2 ec) env

/-- Equivalently stated as extensional `Equiv`. -/
theorem multi_profile_equiv (ec : EClass) (c1 c2 : CostModel) :
    Equiv (extract c1 ec) (extract c2 ec) :=
  fun env => multi_profile_semantic_invariance ec c1 c2 env

/-! ## 6. Soundness of E-Graph Algebraic, Strength-Reduction & Factoring Rules -/

/-- `x * 3 = (x <<< 1) + x` over `UInt64`. -/
theorem rule_mul_three (x : UInt64) : x * (3 : UInt64) = (x <<< (1 : UInt64)) + x := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_mul, UInt64.toBitVec_add, UInt64.toBitVec_shiftLeft]
  change x.toBitVec * (3 : BitVec 64) = (x.toBitVec <<< ((1 : BitVec 64) % 64)) + x.toBitVec
  rw [BitVec.shiftLeft_eq', show ((1 : BitVec 64) % 64).toNat = 1 by rfl,
      ← BitVec.mul_twoPow_eq_shiftLeft]
  change x.toBitVec * (3 : BitVec 64) = x.toBitVec * (2 : BitVec 64) + x.toBitVec
  have h : x.toBitVec * (2#64 + 1#64) = x.toBitVec * 2#64 + x.toBitVec * 1#64 :=
    BitVec.mul_add (x := x.toBitVec) (y := 2#64) (z := 1#64)
  rw [BitVec.mul_one] at h
  exact h

/-- `x * 5 = (x <<< 2) + x` over `UInt64`. -/
theorem rule_mul_five (x : UInt64) : x * (5 : UInt64) = (x <<< (2 : UInt64)) + x := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_mul, UInt64.toBitVec_add, UInt64.toBitVec_shiftLeft]
  change x.toBitVec * (5 : BitVec 64) = (x.toBitVec <<< ((2 : BitVec 64) % 64)) + x.toBitVec
  rw [BitVec.shiftLeft_eq', show ((2 : BitVec 64) % 64).toNat = 2 by rfl,
      ← BitVec.mul_twoPow_eq_shiftLeft]
  change x.toBitVec * (5 : BitVec 64) = x.toBitVec * (4 : BitVec 64) + x.toBitVec
  have h : x.toBitVec * (4#64 + 1#64) = x.toBitVec * 4#64 + x.toBitVec * 1#64 :=
    BitVec.mul_add (x := x.toBitVec) (y := 4#64) (z := 1#64)
  rw [BitVec.mul_one] at h
  exact h

/-- `x * (1 <<< k) = x <<< k` over `UInt64`. -/
theorem rule_mul_pow2_shl (x k : UInt64) : x * ((1 : UInt64) <<< k) = x <<< k := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_mul, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftLeft]
  change x.toBitVec * (BitVec.twoPow 64 0 <<< (k.toBitVec % 64)) =
         x.toBitVec <<< (k.toBitVec % 64)
  rw [BitVec.shiftLeft_eq', BitVec.shiftLeft_eq']
  rw [← BitVec.mul_twoPow_eq_shiftLeft (BitVec.twoPow 64 0)]
  rw [BitVec.twoPow_zero, BitVec.one_mul, BitVec.mul_twoPow_eq_shiftLeft]

/-- `x ^^^ x = 0` over `UInt64`. -/
theorem rule_xor_self (x : UInt64) : x ^^^ x = 0 :=
  UInt64.eq_of_toBitVec_eq (by simp)

/-- `select(c, a, a) = a` over `UInt64`. -/
theorem rule_select_same (c a : UInt64) : (if c ≠ 0 then a else a) = a := by
  by_cases h : c ≠ 0 <;> simp [h]

/-- `rotl64(rotr64(x, k), k) = x` for every `x k : UInt64`. -/
theorem rule_rotl_rotr (x k : UInt64) : rotl64 (rotr64 x k) k = x := by
  unfold rotl64 rotr64
  apply UInt64.eq_of_toBitVec_eq
  have hlt : (k &&& 63).toBitVec.toNat < 64 := by
    rw [UInt64.toBitVec_and, BitVec.toNat_and]
    change k.toBitVec.toNat &&& 63 < 64
    have h63 := Nat.and_le_right (n := k.toBitVec.toNat) (m := 63)
    omega
  have hmod_s : ((k &&& 63).toBitVec % 64).toNat = (k &&& 63).toBitVec.toNat := by
    rw [BitVec.toNat_umod]; change (k &&& 63).toBitVec.toNat % 64 = (k &&& 63).toBitVec.toNat
    exact Nat.mod_eq_of_lt hlt
  have hs_val : (k &&& 63).toBitVec.toNat < 64 := hlt
  by_cases hz : (k &&& 63).toBitVec.toNat = 0
  · have hzero : k &&& 63 = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz)
    rw [hzero]
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
               BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
    have h0 : ((0 : UInt64).toBitVec % 64).toNat = 0 := rfl
    have hr0 : ((((64 : UInt64) - 0) &&& 63).toBitVec % 64).toNat = 0 := rfl
    rw [h0, hr0]
    ext i hi
    simp
  · have hsub_nat : ((64 : UInt64) - (k &&& 63)).toBitVec.toNat = 64 - (k &&& 63).toBitVec.toNat := by
      rw [UInt64.toBitVec_sub, BitVec.toNat_sub]
      change (2 ^ 64 - (k &&& 63).toBitVec.toNat + 64) % 2 ^ 64 = 64 - (k &&& 63).toBitVec.toNat
      omega
    have hr_nat : (((64 : UInt64) - (k &&& 63)) &&& 63).toBitVec.toNat =
                  64 - (k &&& 63).toBitVec.toNat := by
      rw [UInt64.toBitVec_and, BitVec.toNat_and, hsub_nat]
      change (64 - (k &&& 63).toBitVec.toNat) &&& (2 ^ 6 - 1) = 64 - (k &&& 63).toBitVec.toNat
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hmod_r : ((((64 : UInt64) - (k &&& 63)) &&& 63).toBitVec % 64).toNat =
                  64 - (k &&& 63).toBitVec.toNat := by
      rw [BitVec.toNat_umod]
      change (((64 : UInt64) - (k &&& 63)) &&& 63).toBitVec.toNat % 64 =
             64 - (k &&& 63).toBitVec.toNat
      rw [hr_nat]
      exact Nat.mod_eq_of_lt (by omega)
    generalize hsv : (k &&& 63).toBitVec.toNat = s at hz hs_val hmod_s hmod_r
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
               BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
    rw [hmod_s, hmod_r]
    ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight,
               BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    have hge : ∀ j, 64 ≤ j → x.toBitVec.getLsbD j = false :=
      fun j hj => BitVec.getLsbD_of_ge _ _ hj
    by_cases h1 : i < s
    · simp [h1, hge (s + (64 - s + i)) (by omega),
            show 64 - s + i < 64 by omega, show 64 - s + i - (64 - s) = i by omega,
            show ¬(64 - s + i < 64 - s) by omega, BitVec.getLsbD_eq_getElem hi]
    · simp [h1, hge (s + (64 - s + i)) (by omega),
            show s + (i - s) = i by omega, show i - s < 64 - s by omega,
            show ¬(64 - s + i < 64) by omega, BitVec.getLsbD_eq_getElem hi]

/-- Right distributivity / factoring: `(a * c) + (b * c) = (a + b) * c` over `UInt64`. -/
theorem rule_factor_right (a b c : UInt64) : (a * c) + (b * c) = (a + b) * c := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_add, UInt64.toBitVec_mul, UInt64.toBitVec_mul,
      UInt64.toBitVec_mul, UInt64.toBitVec_add]
  exact (BitVec.add_mul (x := a.toBitVec) (y := b.toBitVec) (z := c.toBitVec)).symm

/-- Lift `rule_mul_three` to AST `Equiv`. -/
theorem equiv_mul_three (x : Expr) :
    Equiv (.mul x (.const 3)) (.add (.shl x (.const 1)) x) := by
  intro env; simp only [eval]; exact rule_mul_three (eval env x)

/-- Lift `rule_mul_five` to AST `Equiv`. -/
theorem equiv_mul_five (x : Expr) :
    Equiv (.mul x (.const 5)) (.add (.shl x (.const 2)) x) := by
  intro env; simp only [eval]; exact rule_mul_five (eval env x)

/-- Lift `rule_mul_pow2_shl` to AST `Equiv`. -/
theorem equiv_mul_pow2 (x k : Expr) :
    Equiv (.mul x (.shl (.const 1) k)) (.shl x k) := by
  intro env; simp only [eval]; exact rule_mul_pow2_shl (eval env x) (eval env k)

/-- Lift `rule_xor_self` to AST `Equiv`. -/
theorem equiv_xor_self (x : Expr) :
    Equiv (.bxor x x) (.const 0) := by
  intro env; simp only [eval]; exact rule_xor_self (eval env x)

/-- Lift `rule_select_same` to AST `Equiv`. -/
theorem equiv_select_same (c a : Expr) :
    Equiv (.select c a a) a := by
  intro env; simp only [eval]; exact rule_select_same (eval env c) (eval env a)

/-- Lift `rule_rotl_rotr` to AST `Equiv`. -/
theorem equiv_rotl_rotr (x : Expr) (k : UInt64) :
    Equiv (.rotl (.rotr x k) k) x := by
  intro env; simp only [eval]; exact rule_rotl_rotr (eval env x) k

/-- Lift `rule_factor_right` to AST `Equiv`. -/
theorem equiv_factor_right (a b c : Expr) :
    Equiv (.add (.mul a c) (.mul b c)) (.mul (.add a b) c) := by
  intro env; simp only [eval]; exact rule_factor_right (eval env a) (eval env b) (eval env c)

/-! ## 7. Concrete Hardware Profiles & Divergence Witness -/

/-- GPR cost model: shifts & adds cheap (2), multiply expensive (20). -/
def gprNodeCost : Expr → Nat
  | .const _      => 1
  | .var _        => 1
  | .add a b      => 2 + gprNodeCost a + gprNodeCost b
  | .sub a b      => 2 + gprNodeCost a + gprNodeCost b
  | .mul a b      => 20 + gprNodeCost a + gprNodeCost b
  | .bxor a b     => 2 + gprNodeCost a + gprNodeCost b
  | .bor a b      => 3 + gprNodeCost a + gprNodeCost b
  | .band a b     => 3 + gprNodeCost a + gprNodeCost b
  | .shl a b      => 2 + gprNodeCost a + gprNodeCost b
  | .shr a b      => 2 + gprNodeCost a + gprNodeCost b
  | .bnot a       => 2 + gprNodeCost a
  | .neg a        => 2 + gprNodeCost a
  | .rotl a _     => 2 + gprNodeCost a
  | .rotr a _     => 2 + gprNodeCost a
  | .select c t e => 8 + gprNodeCost c + gprNodeCost t + gprNodeCost e

/-- WASM cost model: compact single `i64.mul` (3) cheaper than shift+add chain (6+5). -/
def wasmNodeCost : Expr → Nat
  | .const _      => 2
  | .var _        => 2
  | .add a b      => 5 + wasmNodeCost a + wasmNodeCost b
  | .sub a b      => 5 + wasmNodeCost a + wasmNodeCost b
  | .mul a b      => 3 + wasmNodeCost a + wasmNodeCost b
  | .bxor a b     => 5 + wasmNodeCost a + wasmNodeCost b
  | .bor a b      => 6 + wasmNodeCost a + wasmNodeCost b
  | .band a b     => 6 + wasmNodeCost a + wasmNodeCost b
  | .shl a b      => 6 + wasmNodeCost a + wasmNodeCost b
  | .shr a b      => 6 + wasmNodeCost a + wasmNodeCost b
  | .bnot a       => 5 + wasmNodeCost a
  | .neg a        => 5 + wasmNodeCost a
  | .rotl a _     => 6 + wasmNodeCost a
  | .rotr a _     => 6 + wasmNodeCost a
  | .select c t e => 8 + wasmNodeCost c + wasmNodeCost t + wasmNodeCost e

/-- GPU critical-path depth. -/
def gpuDepth : Expr → Nat
  | .const _      => 0
  | .var _        => 0
  | .add a b      => 1 + Nat.max (gpuDepth a) (gpuDepth b)
  | .sub a b      => 1 + Nat.max (gpuDepth a) (gpuDepth b)
  | .mul a b      => 2 + Nat.max (gpuDepth a) (gpuDepth b)
  | .bxor a b     => 1 + Nat.max (gpuDepth a) (gpuDepth b)
  | .bor a b      => 1 + Nat.max (gpuDepth a) (gpuDepth b)
  | .band a b     => 1 + Nat.max (gpuDepth a) (gpuDepth b)
  | .shl a b      => 2 + Nat.max (gpuDepth a) (gpuDepth b)
  | .shr a b      => 2 + Nat.max (gpuDepth a) (gpuDepth b)
  | .bnot a       => 1 + gpuDepth a
  | .neg a        => 1 + gpuDepth a
  | .rotl a _     => 2 + gpuDepth a
  | .rotr a _     => 2 + gpuDepth a
  | .select c t e => 2 + Nat.max (gpuDepth c) (Nat.max (gpuDepth t) (gpuDepth e))

/-- GPU work cost. -/
def gpuWork : Expr → Nat
  | .const _      => 1
  | .var _        => 1
  | .add a b      => 2 + gpuWork a + gpuWork b
  | .sub a b      => 2 + gpuWork a + gpuWork b
  | .mul a b      => 4 + gpuWork a + gpuWork b
  | .bxor a b     => 2 + gpuWork a + gpuWork b
  | .bor a b      => 2 + gpuWork a + gpuWork b
  | .band a b     => 2 + gpuWork a + gpuWork b
  | .shl a b      => 2 + gpuWork a + gpuWork b
  | .shr a b      => 2 + gpuWork a + gpuWork b
  | .bnot a       => 2 + gpuWork a
  | .neg a        => 2 + gpuWork a
  | .rotl a _     => 2 + gpuWork a
  | .rotr a _     => 2 + gpuWork a
  | .select c t e => 6 + gpuWork c + gpuWork t + gpuWork e

def gprCost : CostModel  := { name := "gpr",  cost := gprNodeCost }
def wasmCost : CostModel := { name := "wasm", cost := wasmNodeCost }
def gpuCost : CostModel  := { name := "gpu",  cost := fun e => gpuDepth e * 10000 + gpuWork e }

/-- Sound E-Class containing both `x * 3` and `(x <<< 1) + x`. -/
def tripleEClass : EClass :=
  EClass.insert (EClass.singleton (.mul (.var 0) (.const 3)))
    (.add (.shl (.var 0) (.const 1)) (.var 0))
    (equiv_symm (equiv_mul_three (.var 0)))

/-- GPR extracts `(x <<< 1) + x` (cost 7), WASM extracts `x * 3` (cost 7), GPU extracts `x * 3`
    (depth 2, cost 20006) — distinct ASTs, provably identical semantics. -/
theorem profiles_diverge_same_semantics (env : Env) :
    extract gprCost tripleEClass = .add (.shl (.var 0) (.const 1)) (.var 0) ∧
    extract wasmCost tripleEClass = .mul (.var 0) (.const 3) ∧
    extract gpuCost tripleEClass = .mul (.var 0) (.const 3) ∧
    extract gprCost tripleEClass ≠ extract wasmCost tripleEClass ∧
    eval env (extract gprCost tripleEClass) = eval env (extract wasmCost tripleEClass) ∧
    eval env (extract gprCost tripleEClass) = eval env (extract gpuCost tripleEClass) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro h; cases h
  · exact multi_profile_semantic_invariance tripleEClass gprCost wasmCost env
  · exact multi_profile_semantic_invariance tripleEClass gprCost gpuCost env

end SeedEquivSSOT
