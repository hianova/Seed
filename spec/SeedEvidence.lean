/-
  Seed.SeedEvidence — Pure-Init Lean 4 Formalization of
  Belnap-Dunn Bilattice B4 Constructive Evidence & Witness Carrier
  ==============================================================================
  Standalone Pure-`Init` (0 `import`, 0 `sorry`, 0 `axiom`, 0 `native_decide`,
  0 `set_option`, 0 `.olean`).

  Replaces 1-bit `Bool` verification/runtime verdicts with a 4-valued bilattice:
    - `Bot` (00): neither proved nor refuted (unknown / skipped)
    - `F`   (01): refuted (false evidence only)
    - `T`   (10): proved  (true evidence only)
    - `Top` (11): conflict across oracles/backends (both true & false evidence)

  Sections:
    1. Bilattice B4 carrier & exact 2-bit encoding matching `std/core/evidence.seed`
    2. Truth lattice `(tAnd, tOr, tNot)` — commutative, associative, idempotent,
       absorptive, distributive, bounded, involutive, De Morgan laws
    3. Knowledge lattice `(kJoin, kMeet, kConflation)` — commutative, associative,
       idempotent, absorptive, distributive, bounded, oracle fusion laws
    4. Cross-lattice bilattice compatibility & partial-order laws
    5. Constructive `Witness` carrier `(val : Int, err : Nat, status : B4)`
       preserving error bounds, unknown status, and conflict detection
    6. Impossibility theorem `b4_not_injective_into_bool`
-/

namespace SeedEvidence

/-! ## 1. Bilattice B4 Carrier & 2-Bit Encoding -/

inductive B4 where
  | Bot
  | F
  | T
  | Top

/-- Exact 2-bit encoding `[t:1 | f:1]` matching `std/core/logic.seed` and `std/core/evidence.seed`. -/
def b4ToNat : B4 -> Nat
  | B4.Bot => 0
  | B4.F   => 1
  | B4.T   => 2
  | B4.Top => 3

def b4OfNat : Nat -> B4
  | 0 => B4.Bot
  | 1 => B4.F
  | 2 => B4.T
  | _ => B4.Top

theorem b4_of_to_nat (a : B4) : b4OfNat (b4ToNat a) = a := by
  cases a <;> rfl

theorem b4_to_nat_lt4 (a : B4) : b4ToNat a < 4 := by
  cases a <;> decide

theorem b4_to_nat_injective (a b : B4) (h : b4ToNat a = b4ToNat b) : a = b := by
  cases a <;> cases b <;> cases h <;> rfl

/-! ## 2. Truth Lattice Operations `(tAnd, tOr, tNot)` -/

def tNot : B4 -> B4
  | B4.Bot => B4.Bot
  | B4.F   => B4.T
  | B4.T   => B4.F
  | B4.Top => B4.Top

def tAnd : B4 -> B4 -> B4
  | B4.Bot, B4.Bot => B4.Bot
  | B4.Bot, B4.F   => B4.F
  | B4.Bot, B4.T   => B4.Bot
  | B4.Bot, B4.Top => B4.F
  | B4.F,   _      => B4.F
  | B4.T,   b      => b
  | B4.Top, B4.Bot => B4.F
  | B4.Top, B4.F   => B4.F
  | B4.Top, B4.T   => B4.Top
  | B4.Top, B4.Top => B4.Top

def tOr : B4 -> B4 -> B4
  | B4.Bot, B4.Bot => B4.Bot
  | B4.Bot, B4.F   => B4.Bot
  | B4.Bot, B4.T   => B4.T
  | B4.Bot, B4.Top => B4.T
  | B4.F,   b      => b
  | B4.T,   _      => B4.T
  | B4.Top, B4.Bot => B4.T
  | B4.Top, B4.F   => B4.Top
  | B4.Top, B4.T   => B4.T
  | B4.Top, B4.Top => B4.Top

/-! ### Truth Lattice Laws -/

theorem tNot_involutive (a : B4) : tNot (tNot a) = a := by
  cases a <;> rfl

theorem tNot_fixes_bot : tNot B4.Bot = B4.Bot := rfl
theorem tNot_fixes_top : tNot B4.Top = B4.Top := rfl

theorem tAnd_comm (a b : B4) : tAnd a b = tAnd b a := by
  cases a <;> cases b <;> rfl

theorem tOr_comm (a b : B4) : tOr a b = tOr b a := by
  cases a <;> cases b <;> rfl

theorem tAnd_assoc (a b c : B4) : tAnd (tAnd a b) c = tAnd a (tAnd b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem tOr_assoc (a b c : B4) : tOr (tOr a b) c = tOr a (tOr b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem tAnd_idemp (a : B4) : tAnd a a = a := by
  cases a <;> rfl

theorem tOr_idemp (a : B4) : tOr a a = a := by
  cases a <;> rfl

theorem t_absorb_and_or (a b : B4) : tAnd a (tOr a b) = a := by
  cases a <;> cases b <;> rfl

theorem t_absorb_or_and (a b : B4) : tOr a (tAnd a b) = a := by
  cases a <;> cases b <;> rfl

theorem tAnd_identity_true (a : B4) : tAnd a B4.T = a := by
  cases a <;> rfl

theorem tAnd_annihilator_false (a : B4) : tAnd a B4.F = B4.F := by
  cases a <;> rfl

theorem tOr_identity_false (a : B4) : tOr a B4.F = a := by
  cases a <;> rfl

theorem tOr_annihilator_true (a : B4) : tOr a B4.T = B4.T := by
  cases a <;> rfl

theorem tAnd_dist_tOr (a b c : B4) : tAnd a (tOr b c) = tOr (tAnd a b) (tAnd a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem tOr_dist_tAnd (a b c : B4) : tOr a (tAnd b c) = tAnd (tOr a b) (tOr a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem demorgan_tAnd (a b : B4) : tNot (tAnd a b) = tOr (tNot a) (tNot b) := by
  cases a <;> cases b <;> rfl

theorem demorgan_tOr (a b : B4) : tNot (tOr a b) = tAnd (tNot a) (tNot b) := by
  cases a <;> cases b <;> rfl

/-! ## 3. Knowledge / Information Lattice `(kJoin, kMeet, kConflation)` -/

/-- Knowledge join (oracle fusion): `t_out = t_a | t_b`, `f_out = f_a | f_b`. -/
def kJoin : B4 -> B4 -> B4
  | B4.Bot, b      => b
  | a,      B4.Bot => a
  | B4.F,   B4.F   => B4.F
  | B4.T,   B4.T   => B4.T
  | _,      _      => B4.Top

/-- Knowledge meet (consensus): `t_out = t_a & t_b`, `f_out = f_a & f_b`. -/
def kMeet : B4 -> B4 -> B4
  | B4.Top, b      => b
  | a,      B4.Top => a
  | B4.F,   B4.F   => B4.F
  | B4.T,   B4.T   => B4.T
  | _,      _      => B4.Bot

/-- Knowledge conflation (order-reversing involution on the knowledge lattice). -/
def kConflation : B4 -> B4
  | B4.Bot => B4.Top
  | B4.F   => B4.F
  | B4.T   => B4.T
  | B4.Top => B4.Bot

/-! ### Knowledge Lattice Laws -/

theorem kJoin_comm (a b : B4) : kJoin a b = kJoin b a := by
  cases a <;> cases b <;> rfl

theorem kMeet_comm (a b : B4) : kMeet a b = kMeet b a := by
  cases a <;> cases b <;> rfl

theorem kJoin_assoc (a b c : B4) : kJoin (kJoin a b) c = kJoin a (kJoin b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem kMeet_assoc (a b c : B4) : kMeet (kMeet a b) c = kMeet a (kMeet b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem kJoin_idemp (a : B4) : kJoin a a = a := by
  cases a <;> rfl

theorem kMeet_idemp (a : B4) : kMeet a a = a := by
  cases a <;> rfl

theorem k_absorb_join_meet (a b : B4) : kJoin a (kMeet a b) = a := by
  cases a <;> cases b <;> rfl

theorem k_absorb_meet_join (a b : B4) : kMeet a (kJoin a b) = a := by
  cases a <;> cases b <;> rfl

theorem kJoin_identity_bot (a : B4) : kJoin a B4.Bot = a := by
  cases a <;> rfl

theorem kJoin_annihilator_top (a : B4) : kJoin a B4.Top = B4.Top := by
  cases a <;> rfl

theorem kMeet_identity_top (a : B4) : kMeet a B4.Top = a := by
  cases a <;> rfl

theorem kMeet_annihilator_bot (a : B4) : kMeet a B4.Bot = B4.Bot := by
  cases a <;> rfl

theorem kJoin_dist_kMeet (a b c : B4) : kJoin a (kMeet b c) = kMeet (kJoin a b) (kJoin a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem kMeet_dist_kJoin (a b c : B4) : kMeet a (kJoin b c) = kJoin (kMeet a b) (kMeet a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem kConflation_involutive (a : B4) : kConflation (kConflation a) = a := by
  cases a <;> rfl

theorem kConflation_demorgan_join (a b : B4) :
    kConflation (kJoin a b) = kMeet (kConflation a) (kConflation b) := by
  cases a <;> cases b <;> rfl

theorem kConflation_demorgan_meet (a b : B4) :
    kConflation (kMeet a b) = kJoin (kConflation a) (kConflation b) := by
  cases a <;> cases b <;> rfl

theorem kJoin_fuse_conflict : kJoin B4.T B4.F = B4.Top := rfl

theorem kJoin_fuse_conflict_sym : kJoin B4.F B4.T = B4.Top := rfl

/-! ## 4. Bilattice Interlacing, Homomorphisms & Partial Orders -/

theorem tNot_kJoin_hom (a b : B4) : tNot (kJoin a b) = kJoin (tNot a) (tNot b) := by
  cases a <;> cases b <;> rfl

theorem tNot_kMeet_hom (a b : B4) : tNot (kMeet a b) = kMeet (tNot a) (tNot b) := by
  cases a <;> cases b <;> rfl

theorem kConflation_tNot_comm (a : B4) : kConflation (tNot a) = tNot (kConflation a) := by
  cases a <;> rfl

/-- Truth-order relation `a <=_t b`. -/
def tLe (a b : B4) : Bool :=
  match tAnd a b, a with
  | B4.Bot, B4.Bot => true
  | B4.F,   B4.F   => true
  | B4.T,   B4.T   => true
  | B4.Top, B4.Top => true
  | _,      _      => false

/-- Knowledge-order relation `a <=_k b`. -/
def kLe (a b : B4) : Bool :=
  match kMeet a b, a with
  | B4.Bot, B4.Bot => true
  | B4.F,   B4.F   => true
  | B4.T,   B4.T   => true
  | B4.Top, B4.Top => true
  | _,      _      => false

theorem tLe_refl (a : B4) : tLe a a = true := by
  cases a <;> rfl

theorem tLe_antisymm (a b : B4) (h1 : tLe a b = true) (h2 : tLe b a = true) : a = b := by
  cases a <;> cases b <;> simp [tLe, tAnd] at h1 h2 <;> rfl

theorem tLe_trans (a b c : B4) (h1 : tLe a b = true) (h2 : tLe b c = true) : tLe a c = true := by
  cases a <;> cases b <;> cases c <;> simp [tLe, tAnd] at h1 h2 ⊢

theorem kLe_refl (a : B4) : kLe a a = true := by
  cases a <;> rfl

theorem kLe_antisymm (a b : B4) (h1 : kLe a b = true) (h2 : kLe b a = true) : a = b := by
  cases a <;> cases b <;> simp [kLe, kMeet] at h1 h2 <;> rfl

theorem kLe_trans (a b c : B4) (h1 : kLe a b = true) (h2 : kLe b c = true) : kLe a c = true := by
  cases a <;> cases b <;> cases c <;> simp [kLe, kMeet] at h1 h2 ⊢

/-- Bilattice interlacing: truth operations are monotone with respect to knowledge order. -/
theorem tAnd_k_monotone (a1 a2 b1 b2 : B4) (ha : kLe a1 a2 = true) (hb : kLe b1 b2 = true) :
    kLe (tAnd a1 b1) (tAnd a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [kLe, kMeet, tAnd] at ha hb ⊢

theorem tOr_k_monotone (a1 a2 b1 b2 : B4) (ha : kLe a1 a2 = true) (hb : kLe b1 b2 = true) :
    kLe (tOr a1 b1) (tOr a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [kLe, kMeet, tOr] at ha hb ⊢

/-- Fusion increases knowledge monotonically (never drops an oracle's evidence). -/
theorem kJoin_kLe_left (a b : B4) : kLe a (kJoin a b) = true := by
  cases a <;> cases b <;> rfl

theorem kJoin_kLe_right (a b : B4) : kLe b (kJoin a b) = true := by
  cases a <;> cases b <;> rfl

/-- Bit-level correspondence theorems tying constructors to 2-bit Nat ops. -/
theorem b4_kJoin_bit_eq (a b : B4) :
    b4ToNat (kJoin a b) = (b4ToNat a ||| b4ToNat b) &&& 3 := by
  cases a <;> cases b <;> rfl

theorem b4_kMeet_bit_eq (a b : B4) :
    b4ToNat (kMeet a b) = (b4ToNat a &&& b4ToNat b) &&& 3 := by
  cases a <;> cases b <;> rfl

theorem b4_tNot_bit_eq (a : B4) :
    b4ToNat (tNot a) = (((b4ToNat a &&& 1) <<< 1) ||| ((b4ToNat a >>> 1) &&& 1)) &&& 3 := by
  cases a <;> rfl

theorem b4_tAnd_bit_eq (a b : B4) :
    b4ToNat (tAnd a b) = (((b4ToNat a &&& 2) &&& (b4ToNat b &&& 2)) |||
                          ((b4ToNat a &&& 1) ||| (b4ToNat b &&& 1))) &&& 3 := by
  cases a <;> cases b <;> rfl

theorem b4_tOr_bit_eq (a b : B4) :
    b4ToNat (tOr a b) = (((b4ToNat a &&& 2) ||| (b4ToNat b &&& 2)) |||
                         ((b4ToNat a &&& 1) &&& (b4ToNat b &&& 1))) &&& 3 := by
  cases a <;> cases b <;> rfl

/-! ## 5. Constructive Witness Carrier `(val : Int, err : Nat, status : B4)` -/

structure Witness where
  val    : Int
  err    : Nat
  status : B4

/-- Conservative status propagation for arithmetic combination:
    preserves `Top` (conflict) above all, then `Bot` (unknown), else fuses via `kJoin`. -/
def b4Propagate (a b : B4) : B4 :=
  match a, b with
  | B4.Top, _      => B4.Top
  | _,      B4.Top => B4.Top
  | B4.Bot, _      => B4.Bot
  | _,      B4.Bot => B4.Bot
  | x,      y      => kJoin x y

theorem b4Propagate_comm (a b : B4) : b4Propagate a b = b4Propagate b a := by
  cases a <;> cases b <;> rfl

theorem b4Propagate_preserves_top_left (b : B4) : b4Propagate B4.Top b = B4.Top := by
  cases b <;> rfl

theorem b4Propagate_preserves_top_right (a : B4) : b4Propagate a B4.Top = B4.Top := by
  cases a <;> rfl

theorem b4Propagate_preserves_bot_left (b : B4) (hb : b ≠ B4.Top) :
    b4Propagate B4.Bot b = B4.Bot := by
  cases b <;> first | rfl | exact absurd rfl hb

theorem b4Propagate_preserves_bot_right (a : B4) (ha : a ≠ B4.Top) :
    b4Propagate a B4.Bot = B4.Bot := by
  cases a <;> first | rfl | exact absurd rfl ha

def witnessAdd (a b : Witness) : Witness :=
  { val := a.val + b.val
    err := a.err + b.err
    status := b4Propagate a.status b.status }

def witnessFuse (a b : Witness) : Witness :=
  { val := a.val
    err := Nat.max a.err b.err
    status := kJoin a.status b.status }

/-- `witnessAdd` never shrinks error bounds. -/
theorem witness_add_err_ge_left (a b : Witness) : a.err ≤ (witnessAdd a b).err := by
  exact Nat.le_add_right a.err b.err

theorem witness_add_err_ge_right (a b : Witness) : b.err ≤ (witnessAdd a b).err := by
  exact Nat.le_add_left b.err a.err

/-- Positive error on either operand stays strictly positive after addition. -/
theorem witness_add_preserves_pos_err (a b : Witness) (h : 0 < a.err ∨ 0 < b.err) :
    0 < (witnessAdd a b).err := by
  dsimp [witnessAdd]
  cases h with
  | inl ha => omega
  | inr hb => omega

/-- `witnessAdd` preserves `Bot` (unknown) when neither operand is in conflict. -/
theorem witness_add_preserves_unknown_left (a b : Witness)
    (ha : a.status = B4.Bot) (hb : b.status ≠ B4.Top) :
    (witnessAdd a b).status = B4.Bot := by
  dsimp [witnessAdd]
  rw [ha]
  exact b4Propagate_preserves_bot_left b.status hb

theorem witness_add_preserves_unknown_right (a b : Witness)
    (ha : a.status ≠ B4.Top) (hb : b.status = B4.Bot) :
    (witnessAdd a b).status = B4.Bot := by
  dsimp [witnessAdd]
  rw [hb]
  exact b4Propagate_preserves_bot_right a.status ha

/-- `witnessAdd` preserves `Top` (conflict) unconditionally. -/
theorem witness_add_preserves_conflict (a b : Witness)
    (h : a.status = B4.Top ∨ b.status = B4.Top) :
    (witnessAdd a b).status = B4.Top := by
  dsimp [witnessAdd]
  cases h with
  | inl ha => rw [ha]; exact b4Propagate_preserves_top_left b.status
  | inr hb => rw [hb]; exact b4Propagate_preserves_top_right a.status

/-- `witnessFuse` produces a conservative outer error bound and fuses evidence monotonically. -/
theorem witness_fuse_err_ge_left (a b : Witness) : a.err ≤ (witnessFuse a b).err :=
  Nat.le_max_left a.err b.err

theorem witness_fuse_err_ge_right (a b : Witness) : b.err ≤ (witnessFuse a b).err :=
  Nat.le_max_right a.err b.err

theorem witness_fuse_status_kLe_left (a b : Witness) :
    kLe a.status (witnessFuse a b).status = true :=
  kJoin_kLe_left a.status b.status

theorem witness_fuse_status_kLe_right (a b : Witness) :
    kLe b.status (witnessFuse a b).status = true :=
  kJoin_kLe_right a.status b.status

theorem witness_fuse_detects_conflict (a b : Witness)
    (ha : a.status = B4.T) (hb : b.status = B4.F) :
    (witnessFuse a b).status = B4.Top := by
  dsimp [witnessFuse]
  rw [ha, hb]
  rfl

theorem witness_fuse_preserves_unknown_with_self (a : Witness) (ha : a.status = B4.Bot) :
    (witnessFuse a a).status = B4.Bot := by
  dsimp [witnessFuse]
  rw [ha]
  rfl

theorem witness_fuse_comm_status (a b : Witness) :
    (witnessFuse a b).status = (witnessFuse b a).status :=
  kJoin_comm a.status b.status

theorem witness_fuse_comm_err (a b : Witness) :
    (witnessFuse a b).err = (witnessFuse b a).err :=
  Nat.max_comm a.err b.err

theorem witness_fuse_assoc_status (a b c : Witness) :
    (witnessFuse (witnessFuse a b) c).status = (witnessFuse a (witnessFuse b c)).status :=
  kJoin_assoc a.status b.status c.status

/-! ## 6. Impossibility Theorem: No Injection `B4 -> Bool` -/

/-- Constructive corollary: every `B4 -> Bool` projection collapses two distinct states. -/
theorem bool_collapses_b4_info (f : B4 -> Bool) :
    ∃ (a b : B4), a ≠ b ∧ f a = f b := by
  cases h0 : f B4.Bot <;>
  cases h1 : f B4.F <;>
  cases h2 : f B4.T <;>
  cases h3 : f B4.Top
  all_goals first
    | exact ⟨B4.Bot, B4.F,   (fun h => by cases h), h0.trans h1.symm⟩
    | exact ⟨B4.Bot, B4.T,   (fun h => by cases h), h0.trans h2.symm⟩
    | exact ⟨B4.Bot, B4.Top, (fun h => by cases h), h0.trans h3.symm⟩
    | exact ⟨B4.F,   B4.T,   (fun h => by cases h), h1.trans h2.symm⟩
    | exact ⟨B4.F,   B4.Top, (fun h => by cases h), h1.trans h3.symm⟩
    | exact ⟨B4.T,   B4.Top, (fun h => by cases h), h2.trans h3.symm⟩

/-- Pigeonhole impossibility: no function `B4 -> Bool` is injective, so collapsing
    constructive 4-valued evidence into 1-bit `Bool` necessarily merges distinct
    epistemic states (e.g., `Bot` with `F`, or `T` with `Top`). -/
theorem b4_not_injective_into_bool :
    ¬ ∃ (f : B4 -> Bool), ∀ (a b : B4), f a = f b -> a = b := by
  intro ⟨f, hinj⟩
  obtain ⟨a, b, hne, heq⟩ := bool_collapses_b4_info f
  exact hne (hinj a b heq)

end SeedEvidence
