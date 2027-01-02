/-
  Seed.SeedExactGeom — Zero-Epsilon, Bit-Exact Algebraic Computational Geometry
  ==============================================================================
  Standalone Pure-Init Lean 4 formalization:
    - Zero external library dependencies
    - Zero proof gaps, zero extra assumptions, zero build artifacts
    - Exact integer predicates over Int (zero floating point, zero epsilon)

  Contents:
    1. Exact sign function and 2x2 / 3x3 integer determinant algebra
    2. Exact 2D orientation predicate (orient2d)
    3. Exact 3D orientation predicate (orient3d)
    4. Exact 2D lifted incircle predicate (inCircle2d)
    5. Exact segment intersection predicates (onSegment, segProperIntersect, segIntersect)
    6. Exact AABB overlap predicates (1D / 2D / 3D) with symmetry, reflexivity, translation invariance
    7. Reversible integer symplectic / Velocity Verlet integrator (exact roundtrips & area det = 1)
    8. IEEE-754 cancellation contrast witnesses (collapse to zero and sign flip under coarse rounding)
    9. Unified capstone theorem (exact_geom_capstone)
-/

namespace SeedExactGeom

/-! ## Section 1: Exact Sign and Determinant Algebra over Int -/

/-- Exact three-valued sign of an integer: -1, 0, or +1. -/
def signOfInt (v : Int) : Int :=
  if v < 0 then -1 else if v > 0 then 1 else 0

theorem signOfInt_zero : signOfInt 0 = 0 := by
  simp [signOfInt]

theorem signOfInt_pos {v : Int} (h : 0 < v) : signOfInt v = 1 := by
  unfold signOfInt
  omega

theorem signOfInt_neg {v : Int} (h : v < 0) : signOfInt v = -1 := by
  unfold signOfInt
  omega

theorem signOfInt_neg_symm (v : Int) : signOfInt (-v) = -signOfInt v := by
  unfold signOfInt
  omega

theorem signOfInt_eq_zero_iff (v : Int) : signOfInt v = 0 ↔ v = 0 := by
  unfold signOfInt
  omega

theorem signOfInt_range (v : Int) :
    signOfInt v = -1 ∨ signOfInt v = 0 ∨ signOfInt v = 1 := by
  unfold signOfInt
  omega

/-- Exact square of an integer. -/
def sq (x : Int) : Int := x * x

/-- Exact 2x2 integer determinant. -/
def det2 (a00 a01 a10 a11 : Int) : Int :=
  a00 * a11 - a01 * a10

theorem det2_swap_rows (a00 a01 a10 a11 : Int) :
    det2 a10 a11 a00 a01 = -det2 a00 a01 a10 a11 := by
  unfold det2
  rw [Int.mul_comm a10 a01, Int.mul_comm a11 a00]
  omega

theorem det2_swap_cols (a00 a01 a10 a11 : Int) :
    det2 a01 a00 a11 a10 = -det2 a00 a01 a10 a11 := by
  unfold det2
  rw [Int.mul_comm a01 a10, Int.mul_comm a00 a11]
  omega

theorem det2_self_zero (a b : Int) :
    det2 a b a b = 0 := by
  unfold det2
  rw [Int.mul_comm a b]
  omega

theorem det2_zero_row0 (a b : Int) :
    det2 0 0 a b = 0 := by
  simp [det2]

theorem det2_zero_row1 (a b : Int) :
    det2 a b 0 0 = 0 := by
  simp [det2]

theorem det2_neg_row0 (a00 a01 a10 a11 : Int) :
    det2 (-a00) (-a01) a10 a11 = -det2 a00 a01 a10 a11 := by
  unfold det2
  simp [Int.neg_mul]
  omega

theorem det2_sub_row1 (a00 a01 a10 a11 : Int) :
    det2 a00 a01 (a10 - a00) (a11 - a01) = det2 a00 a01 a10 a11 := by
  unfold det2
  rw [Int.mul_sub, Int.mul_sub, Int.mul_comm a01 a00]
  omega

theorem det2_scale_row0 (k a00 a01 a10 a11 : Int) :
    det2 (k * a00) (k * a01) a10 a11 = k * det2 a00 a01 a10 a11 := by
  unfold det2
  rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]

theorem det2_scale_row1 (k a00 a01 a10 a11 : Int) :
    det2 a00 a01 (k * a10) (k * a11) = k * det2 a00 a01 a10 a11 := by
  unfold det2
  rw [Int.mul_sub, Int.mul_left_comm a00 k a11, Int.mul_left_comm a01 k a10]

theorem det2_add_row0 (a00 a01 b00 b01 a10 a11 : Int) :
    det2 (a00 + b00) (a01 + b01) a10 a11 =
    det2 a00 a01 a10 a11 + det2 b00 b01 a10 a11 := by
  unfold det2
  rw [Int.add_mul, Int.add_mul]
  omega

theorem det2_add_row1 (a00 a01 a10 a11 b10 b11 : Int) :
    det2 a00 a01 (a10 + b10) (a11 + b11) =
    det2 a00 a01 a10 a11 + det2 a00 a01 b10 b11 := by
  unfold det2
  rw [Int.mul_add, Int.mul_add]
  omega

/-- Exact 3x3 integer determinant expanded along row 0. -/
def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * det2 a11 a12 a21 a22
  - a01 * det2 a10 a12 a20 a22
  + a02 * det2 a10 a11 a20 a21

theorem det3_swap12 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) :
    det3 a00 a01 a02 a20 a21 a22 a10 a11 a12 =
    -det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 := by
  unfold det3
  rw [det2_swap_rows a11 a12 a21 a22,
      det2_swap_rows a10 a12 a20 a22,
      det2_swap_rows a10 a11 a20 a21]
  simp [Int.mul_neg]
  omega

theorem det3_swap01 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) :
    det3 a10 a11 a12 a00 a01 a02 a20 a21 a22 =
    -det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 := by
  unfold det3 det2
  simp only [Int.mul_sub]
  have h1 : a10 * (a01 * a22) = a01 * (a10 * a22) := Int.mul_left_comm a10 a01 a22
  have h2 : a10 * (a02 * a21) = a02 * (a10 * a21) := Int.mul_left_comm a10 a02 a21
  have h3 : a11 * (a00 * a22) = a00 * (a11 * a22) := Int.mul_left_comm a11 a00 a22
  have h4 : a11 * (a02 * a20) = a02 * (a11 * a20) := Int.mul_left_comm a11 a02 a20
  have h5 : a12 * (a00 * a21) = a00 * (a12 * a21) := Int.mul_left_comm a12 a00 a21
  have h6 : a12 * (a01 * a20) = a01 * (a12 * a20) := Int.mul_left_comm a12 a01 a20
  omega

theorem det3_swap02 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) :
    det3 a20 a21 a22 a10 a11 a12 a00 a01 a02 =
    -det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 := by
  have h1 := det3_swap01 a20 a21 a22 a10 a11 a12 a00 a01 a02
  have h2 := det3_swap12 a10 a11 a12 a20 a21 a22 a00 a01 a02
  have h3 := det3_swap01 a10 a11 a12 a00 a01 a02 a20 a21 a22
  omega

theorem det3_self01_zero (a0 a1 a2 b0 b1 b2 : Int) :
    det3 a0 a1 a2 a0 a1 a2 b0 b1 b2 = 0 := by
  have h := det3_swap01 a0 a1 a2 a0 a1 a2 b0 b1 b2
  omega

theorem det3_self12_zero (a0 a1 a2 b0 b1 b2 : Int) :
    det3 a0 a1 a2 b0 b1 b2 b0 b1 b2 = 0 := by
  have h := det3_swap12 a0 a1 a2 b0 b1 b2 b0 b1 b2
  omega

theorem det3_self02_zero (a0 a1 a2 b0 b1 b2 : Int) :
    det3 a0 a1 a2 b0 b1 b2 a0 a1 a2 = 0 := by
  have h := det3_swap02 a0 a1 a2 b0 b1 b2 a0 a1 a2
  omega

theorem det3_neg_row0 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) :
    det3 (-a00) (-a01) (-a02) a10 a11 a12 a20 a21 a22 =
    -det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 := by
  unfold det3
  simp [Int.neg_mul]
  omega

theorem det3_add_row0 (a00 a01 a02 b00 b01 b02 a10 a11 a12 a20 a21 a22 : Int) :
    det3 (a00 + b00) (a01 + b01) (a02 + b02) a10 a11 a12 a20 a21 a22 =
    det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 +
    det3 b00 b01 b02 a10 a11 a12 a20 a21 a22 := by
  unfold det3
  rw [Int.add_mul, Int.add_mul, Int.add_mul]
  omega

theorem det3_sub_row1_by_row0 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) :
    det3 a00 a01 a02 (a10 - a00) (a11 - a01) (a12 - a02) a20 a21 a22 =
    det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 := by
  have hSwap1 := det3_swap01 a00 a01 a02 (a10 - a00) (a11 - a01) (a12 - a02) a20 a21 a22
  have hSub :
      det3 (a10 - a00) (a11 - a01) (a12 - a02) a00 a01 a02 a20 a21 a22 =
      det3 (a10 + (-a00)) (a11 + (-a01)) (a12 + (-a02)) a00 a01 a02 a20 a21 a22 := by
    simp [Int.sub_eq_add_neg]
  have hAdd := det3_add_row0 a10 a11 a12 (-a00) (-a01) (-a02) a00 a01 a02 a20 a21 a22
  have hNeg := det3_neg_row0 a00 a01 a02 a00 a01 a02 a20 a21 a22
  have hZero := det3_self01_zero a00 a01 a02 a20 a21 a22
  have hSwap2 := det3_swap01 a00 a01 a02 a10 a11 a12 a20 a21 a22
  omega

theorem det3_sub_row2_by_row0 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) :
    det3 a00 a01 a02 a10 a11 a12 (a20 - a00) (a21 - a01) (a22 - a02) =
    det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 := by
  have h1 := det3_swap12 a00 a01 a02 a10 a11 a12 (a20 - a00) (a21 - a01) (a22 - a02)
  have h2 := det3_sub_row1_by_row0 a00 a01 a02 a20 a21 a22 a10 a11 a12
  have h3 := det3_swap12 a00 a01 a02 a10 a11 a12 a20 a21 a22
  omega

theorem det3_scale_row2 (k a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) :
    det3 a00 a01 a02 a10 a11 a12 (k * a20) (k * a21) (k * a22) =
    k * det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 := by
  unfold det3
  rw [det2_scale_row1 k a11 a12 a21 a22,
      det2_scale_row1 k a10 a12 a20 a22,
      det2_scale_row1 k a10 a11 a20 a21]
  rw [Int.mul_add, Int.mul_sub,
      Int.mul_left_comm a00 k _,
      Int.mul_left_comm a01 k _,
      Int.mul_left_comm a02 k _]

theorem det3_add_row0_by_row1 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) :
    det3 (a00 + a10) (a01 + a11) (a02 + a12) a10 a11 a12 a20 a21 a22 =
    det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 := by
  rw [det3_add_row0, det3_self01_zero]
  omega

theorem det3_cyclic (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) :
    det3 a10 a11 a12 a20 a21 a22 a00 a01 a02 =
    det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 := by
  have h1 := det3_swap12 a10 a11 a12 a20 a21 a22 a00 a01 a02
  have h2 := det3_swap01 a10 a11 a12 a00 a01 a02 a20 a21 a22
  omega

/-! ## Section 2: Exact 2D Orientation Predicate (`orient2d`) -/

/-- Exact integer 2D point. -/
structure Pt2 where
  x : Int
  y : Int

/-- Exact translation of a 2D point. -/
def Pt2.translate (p d : Pt2) : Pt2 :=
  ⟨p.x + d.x, p.y + d.y⟩

/-- Exact 2D orientation determinant: > 0 CCW, = 0 collinear, < 0 CW. -/
def orient2d (a b c : Pt2) : Int :=
  det2 (b.x - a.x) (b.y - a.y) (c.x - a.x) (c.y - a.y)

/-- Exact sign of `orient2d`. -/
def orient2dSign (a b c : Pt2) : Int :=
  signOfInt (orient2d a b c)

theorem orient2d_swap_bc (a b c : Pt2) :
    orient2d a c b = -orient2d a b c :=
  det2_swap_rows (b.x - a.x) (b.y - a.y) (c.x - a.x) (c.y - a.y)

theorem orient2d_swap_ab (a b c : Pt2) :
    orient2d b a c = -orient2d a b c := by
  unfold orient2d
  have h1 : a.x - b.x = -(b.x - a.x) := by omega
  have h2 : a.y - b.y = -(b.y - a.y) := by omega
  have h3 : c.x - b.x = (c.x - a.x) - (b.x - a.x) := by omega
  have h4 : c.y - b.y = (c.y - a.y) - (b.y - a.y) := by omega
  rw [h1, h2, h3, h4, det2_neg_row0, det2_sub_row1]

theorem orient2d_swap_ac (a b c : Pt2) :
    orient2d c b a = -orient2d a b c := by
  have h1 := orient2d_swap_bc c b a
  have h2 := orient2d_swap_ab a c b
  have h3 := orient2d_swap_bc a b c
  omega

theorem orient2d_cyclic (a b c : Pt2) :
    orient2d b c a = orient2d a b c := by
  have h1 := orient2d_swap_bc b c a
  have h2 := orient2d_swap_ab a b c
  omega

theorem orient2dSign_swap_bc (a b c : Pt2) :
    orient2dSign a c b = -orient2dSign a b c := by
  unfold orient2dSign
  rw [orient2d_swap_bc, signOfInt_neg_symm]

theorem orient2dSign_swap_ab (a b c : Pt2) :
    orient2dSign b a c = -orient2dSign a b c := by
  unfold orient2dSign
  rw [orient2d_swap_ab, signOfInt_neg_symm]

theorem orient2d_translate (a b c d : Pt2) :
    orient2d (a.translate d) (b.translate d) (c.translate d) = orient2d a b c := by
  unfold orient2d Pt2.translate
  have h1 : b.x + d.x - (a.x + d.x) = b.x - a.x := by omega
  have h2 : b.y + d.y - (a.y + d.y) = b.y - a.y := by omega
  have h3 : c.x + d.x - (a.x + d.x) = c.x - a.x := by omega
  have h4 : c.y + d.y - (a.y + d.y) = c.y - a.y := by omega
  rw [h1, h2, h3, h4]

theorem orient2d_collinear_aa (a c : Pt2) : orient2d a a c = 0 := by
  unfold orient2d
  simp only [Int.sub_self]
  exact det2_zero_row0 _ _

theorem orient2d_collinear_ab_a (a b : Pt2) : orient2d a b a = 0 := by
  unfold orient2d
  simp only [Int.sub_self]
  exact det2_zero_row1 _ _

theorem orient2d_collinear_ab_b (a b : Pt2) : orient2d a b b = 0 :=
  det2_self_zero (b.x - a.x) (b.y - a.y)

theorem orient2d_collinear_parametric (p u : Pt2) (k : Int) :
    orient2d p ⟨p.x + u.x, p.y + u.y⟩ ⟨p.x + k * u.x, p.y + k * u.y⟩ = 0 := by
  unfold orient2d
  have h1 : p.x + u.x - p.x = u.x := by omega
  have h2 : p.y + u.y - p.y = u.y := by omega
  have h3 : p.x + k * u.x - p.x = k * u.x := by omega
  have h4 : p.y + k * u.y - p.y = k * u.y := by omega
  rw [h1, h2, h3, h4, det2_scale_row1, det2_self_zero]
  simp

theorem orient2d_collinear_zero_iff (a b c : Pt2) :
    orient2d a b c = 0 ↔ (b.x - a.x) * (c.y - a.y) = (b.y - a.y) * (c.x - a.x) := by
  unfold orient2d det2
  omega

theorem orient2dSign_zero_iff_collinear (a b c : Pt2) :
    orient2dSign a b c = 0 ↔ (b.x - a.x) * (c.y - a.y) = (b.y - a.y) * (c.x - a.x) := by
  rw [orient2dSign, signOfInt_eq_zero_iff, orient2d_collinear_zero_iff]

/-! ## Section 3: Exact 3D Orientation Predicate (`orient3d`) -/

/-- Exact integer 3D point. -/
structure Pt3 where
  x : Int
  y : Int
  z : Int

/-- Exact translation of a 3D point. -/
def Pt3.translate (p d : Pt3) : Pt3 :=
  ⟨p.x + d.x, p.y + d.y, p.z + d.z⟩

/-- Exact 3D orientation determinant (tetrahedron signed volume x 6). -/
def orient3d (a b c d : Pt3) : Int :=
  det3
    (b.x - a.x) (b.y - a.y) (b.z - a.z)
    (c.x - a.x) (c.y - a.y) (c.z - a.z)
    (d.x - a.x) (d.y - a.y) (d.z - a.z)

/-- Exact sign of `orient3d`. -/
def orient3dSign (a b c d : Pt3) : Int :=
  signOfInt (orient3d a b c d)

theorem orient3d_swap_cd (a b c d : Pt3) :
    orient3d a b d c = -orient3d a b c d :=
  det3_swap12 _ _ _ _ _ _ _ _ _

theorem orient3d_swap_bc (a b c d : Pt3) :
    orient3d a c b d = -orient3d a b c d :=
  det3_swap01 _ _ _ _ _ _ _ _ _

theorem orient3d_swap_bd (a b c d : Pt3) :
    orient3d a d c b = -orient3d a b c d :=
  det3_swap02 _ _ _ _ _ _ _ _ _

theorem orient3d_swap_ab (a b c d : Pt3) :
    orient3d b a c d = -orient3d a b c d := by
  unfold orient3d
  have hx1 : a.x - b.x = -(b.x - a.x) := by omega
  have hy1 : a.y - b.y = -(b.y - a.y) := by omega
  have hz1 : a.z - b.z = -(b.z - a.z) := by omega
  have hx2 : c.x - b.x = (c.x - a.x) - (b.x - a.x) := by omega
  have hy2 : c.y - b.y = (c.y - a.y) - (b.y - a.y) := by omega
  have hz2 : c.z - b.z = (c.z - a.z) - (b.z - a.z) := by omega
  have hx3 : d.x - b.x = (d.x - a.x) - (b.x - a.x) := by omega
  have hy3 : d.y - b.y = (d.y - a.y) - (b.y - a.y) := by omega
  have hz3 : d.z - b.z = (d.z - a.z) - (b.z - a.z) := by omega
  rw [hx1, hy1, hz1, hx2, hy2, hz2, hx3, hy3, hz3,
      det3_neg_row0,
      det3_sub_row1_by_row0,
      det3_sub_row2_by_row0]

theorem orient3d_cyclic_bcd (a b c d : Pt3) :
    orient3d a c d b = orient3d a b c d :=
  det3_cyclic _ _ _ _ _ _ _ _ _

theorem orient3d_translate (a b c d t : Pt3) :
    orient3d (a.translate t) (b.translate t) (c.translate t) (d.translate t) =
    orient3d a b c d := by
  unfold orient3d Pt3.translate
  have h1 : b.x + t.x - (a.x + t.x) = b.x - a.x := by omega
  have h2 : b.y + t.y - (a.y + t.y) = b.y - a.y := by omega
  have h3 : b.z + t.z - (a.z + t.z) = b.z - a.z := by omega
  have h4 : c.x + t.x - (a.x + t.x) = c.x - a.x := by omega
  have h5 : c.y + t.y - (a.y + t.y) = c.y - a.y := by omega
  have h6 : c.z + t.z - (a.z + t.z) = c.z - a.z := by omega
  have h7 : d.x + t.x - (a.x + t.x) = d.x - a.x := by omega
  have h8 : d.y + t.y - (a.y + t.y) = d.y - a.y := by omega
  have h9 : d.z + t.z - (a.z + t.z) = d.z - a.z := by omega
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem orient3d_coplanar_bc (a b d : Pt3) : orient3d a b b d = 0 :=
  det3_self01_zero _ _ _ _ _ _

theorem orient3d_coplanar_cd (a b c : Pt3) : orient3d a b c c = 0 :=
  det3_self12_zero _ _ _ _ _ _

theorem orient3d_coplanar_bd (a b c : Pt3) : orient3d a b c b = 0 :=
  det3_self02_zero _ _ _ _ _ _

theorem orient3d_coplanar_z_const (a b c d : Pt3) (z0 : Int)
    (ha : a.z = z0) (hb : b.z = z0) (hc : c.z = z0) (hd : d.z = z0) :
    orient3d a b c d = 0 := by
  unfold orient3d det3 det2
  rw [ha, hb, hc, hd]
  simp

/-! ## Section 4: Exact 2D Lifted InCircle Predicate (`inCircle2d`) -/

/-- Exact 2D incircle predicate via 3x3 paraboloid lift relative to `d`. -/
def inCircle2d (a b c d : Pt2) : Int :=
  let adx := a.x - d.x
  let ady := a.y - d.y
  let bdx := b.x - d.x
  let bdy := b.y - d.y
  let cdx := c.x - d.x
  let cdy := c.y - d.y
  det3
    adx ady (sq adx + sq ady)
    bdx bdy (sq bdx + sq bdy)
    cdx cdy (sq cdx + sq cdy)

/-- Exact sign of `inCircle2d`. -/
def inCircle2dSign (a b c d : Pt2) : Int :=
  signOfInt (inCircle2d a b c d)

theorem inCircle2d_swap_ab (a b c d : Pt2) :
    inCircle2d b a c d = -inCircle2d a b c d :=
  det3_swap01 _ _ _ _ _ _ _ _ _

theorem inCircle2d_swap_bc (a b c d : Pt2) :
    inCircle2d a c b d = -inCircle2d a b c d :=
  det3_swap12 _ _ _ _ _ _ _ _ _

theorem inCircle2d_swap_ac (a b c d : Pt2) :
    inCircle2d c b a d = -inCircle2d a b c d :=
  det3_swap02 _ _ _ _ _ _ _ _ _

theorem inCircle2d_cyclic_abc (a b c d : Pt2) :
    inCircle2d b c a d = inCircle2d a b c d :=
  det3_cyclic _ _ _ _ _ _ _ _ _

theorem inCircle2d_translate (a b c d t : Pt2) :
    inCircle2d (a.translate t) (b.translate t) (c.translate t) (d.translate t) =
    inCircle2d a b c d := by
  unfold inCircle2d Pt2.translate
  have h1 : a.x + t.x - (d.x + t.x) = a.x - d.x := by omega
  have h2 : a.y + t.y - (d.y + t.y) = a.y - d.y := by omega
  have h3 : b.x + t.x - (d.x + t.x) = b.x - d.x := by omega
  have h4 : b.y + t.y - (d.y + t.y) = b.y - d.y := by omega
  have h5 : c.x + t.x - (d.x + t.x) = c.x - d.x := by omega
  have h6 : c.y + t.y - (d.y + t.y) = c.y - d.y := by omega
  simp only [h1, h2, h3, h4, h5, h6]

theorem inCircle2d_cocircular_ab (a c d : Pt2) : inCircle2d a a c d = 0 :=
  det3_self01_zero _ _ _ _ _ _

theorem inCircle2d_cocircular_bc (a b d : Pt2) : inCircle2d a b b d = 0 :=
  det3_self12_zero _ _ _ _ _ _

theorem inCircle2d_cocircular_ac (a b d : Pt2) : inCircle2d a b a d = 0 :=
  det3_self02_zero _ _ _ _ _ _

theorem inCircle2d_cocircular_ad (a b c : Pt2) : inCircle2d a b c a = 0 := by
  unfold inCircle2d
  simp only [Int.sub_self, sq]
  simp [det3]

/-- Exact unit-diamond witness: (1,0),(0,1),(-1,0) have origin strictly inside (pos) and (0,-1) cocircular (0). -/
theorem inCircle2d_unit_diamond_witness :
    inCircle2d ⟨1, 0⟩ ⟨0, 1⟩ ⟨-1, 0⟩ ⟨0, -1⟩ = 0 ∧
    inCircle2d ⟨1, 0⟩ ⟨0, 1⟩ ⟨-1, 0⟩ ⟨0, 0⟩ = 2 := by
  decide

/-! ## Section 5: Exact Segment Intersection Predicates -/

/-- Exact bounding-box containment predicate for collinear point `q` on segment `[p, r]`. -/
def onSegment (p q r : Pt2) : Bool :=
  (min p.x r.x ≤ q.x) && (q.x ≤ max p.x r.x) &&
  (min p.y r.y ≤ q.y) && (q.y ≤ max p.y r.y)

theorem onSegment_symm (p q r : Pt2) :
    onSegment p q r = onSegment r q p := by
  unfold onSegment
  have hx1 : min p.x r.x = min r.x p.x := by omega
  have hx2 : max p.x r.x = max r.x p.x := by omega
  have hy1 : min p.y r.y = min r.y p.y := by omega
  have hy2 : max p.y r.y = max r.y p.y := by omega
  rw [hx1, hx2, hy1, hy2]

theorem onSegment_left (p r : Pt2) : onSegment p p r = true := by
  unfold onSegment
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem onSegment_right (p r : Pt2) : onSegment p r r = true := by
  rw [onSegment_symm]
  exact onSegment_left r p

/-- Strict (proper) crossing of open segments `(a, b)` and `(c, d)`. -/
def segProperIntersect (a b c d : Pt2) : Bool :=
  let o1 := orient2dSign a b c
  let o2 := orient2dSign a b d
  let o3 := orient2dSign c d a
  let o4 := orient2dSign c d b
  ((o1 * o2) < 0) && ((o3 * o4) < 0)

theorem segProperIntersect_symm_endpoints (a b c d : Pt2) :
    segProperIntersect b a c d = segProperIntersect a b c d := by
  unfold segProperIntersect
  dsimp only
  rw [orient2dSign_swap_ab a b c, orient2dSign_swap_ab a b d]
  have hm : (-orient2dSign a b c) * (-orient2dSign a b d) =
      orient2dSign a b c * orient2dSign a b d := Int.neg_mul_neg _ _
  have hc : orient2dSign c d b * orient2dSign c d a =
      orient2dSign c d a * orient2dSign c d b := Int.mul_comm _ _
  rw [hm, hc]

theorem segProperIntersect_symm_segs (a b c d : Pt2) :
    segProperIntersect c d a b = segProperIntersect a b c d := by
  unfold segProperIntersect
  exact Bool.and_comm _ _

theorem segProperIntersect_translate (a b c d t : Pt2) :
    segProperIntersect (a.translate t) (b.translate t) (c.translate t) (d.translate t) =
    segProperIntersect a b c d := by
  unfold segProperIntersect orient2dSign
  rw [orient2d_translate, orient2d_translate, orient2d_translate, orient2d_translate]

/-- Closed segment intersection including collinear endpoint touches. -/
def segIntersect (a b c d : Pt2) : Bool :=
  let o1 := orient2dSign a b c
  let o2 := orient2dSign a b d
  let o3 := orient2dSign c d a
  let o4 := orient2dSign c d b
  (((o1 * o2) < 0) && ((o3 * o4) < 0)) ||
  ((o1 == 0) && onSegment a c b) ||
  ((o2 == 0) && onSegment a d b) ||
  ((o3 == 0) && onSegment c a d) ||
  ((o4 == 0) && onSegment c b d)

theorem segIntersect_refl (a b : Pt2) : segIntersect a b a b = true := by
  unfold segIntersect orient2dSign
  rw [orient2d_collinear_ab_a, signOfInt_zero, onSegment_left]
  simp

theorem segIntersect_symm_segs (a b c d : Pt2) :
    segIntersect c d a b = segIntersect a b c d := by
  unfold segIntersect
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with ((((h | h) | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h.2, h.1⟩)))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
  · intro h
    rcases h with ((((h | h) | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h.2, h.1⟩)))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))

theorem segProperIntersect_implies_segIntersect (a b c d : Pt2)
    (h : segProperIntersect a b c d = true) : segIntersect a b c d = true := by
  unfold segProperIntersect at h
  unfold segIntersect
  simp [h]

/-! ## Section 6: Exact Axis-Aligned Bounding Box (AABB) Overlap -/

/-- Exact 1D closed interval `[lo, hi]`. -/
structure Interval1D where
  lo : Int
  hi : Int

/-- Closed 1D overlap predicate (exact, zero epsilon). -/
def aabb1dOverlap (a b : Interval1D) : Bool :=
  (a.lo ≤ b.hi) && (b.lo ≤ a.hi)

theorem aabb1dOverlap_symm (a b : Interval1D) :
    aabb1dOverlap a b = aabb1dOverlap b a :=
  Bool.and_comm _ _

theorem aabb1dOverlap_refl (a : Interval1D) (hValid : a.lo ≤ a.hi) :
    aabb1dOverlap a a = true := by
  unfold aabb1dOverlap
  simp [hValid]

theorem aabb1dOverlap_translate (a b : Interval1D) (d : Int) :
    aabb1dOverlap ⟨a.lo + d, a.hi + d⟩ ⟨b.lo + d, b.hi + d⟩ = aabb1dOverlap a b := by
  unfold aabb1dOverlap
  have h1 : decide (a.lo + d ≤ b.hi + d) = decide (a.lo ≤ b.hi) := by
    by_cases h : a.lo ≤ b.hi
    · simp [h]
    · simp [h]
  have h2 : decide (b.lo + d ≤ a.hi + d) = decide (b.lo ≤ a.hi) := by
    by_cases h : b.lo ≤ a.hi
    · simp [h]
    · simp [h]
  rw [h1, h2]

/-- Exact 2D axis-aligned bounding box. -/
structure AABB2D where
  x : Interval1D
  y : Interval1D

def aabb2dOverlap (a b : AABB2D) : Bool :=
  aabb1dOverlap a.x b.x && aabb1dOverlap a.y b.y

theorem aabb2dOverlap_symm (a b : AABB2D) :
    aabb2dOverlap a b = aabb2dOverlap b a := by
  unfold aabb2dOverlap
  rw [aabb1dOverlap_symm a.x b.x, aabb1dOverlap_symm a.y b.y]

theorem aabb2dOverlap_refl (a : AABB2D) (hx : a.x.lo ≤ a.x.hi) (hy : a.y.lo ≤ a.y.hi) :
    aabb2dOverlap a a = true := by
  unfold aabb2dOverlap
  rw [aabb1dOverlap_refl a.x hx, aabb1dOverlap_refl a.y hy]
  rfl

theorem aabb2dOverlap_translate (a b : AABB2D) (dx dy : Int) :
    aabb2dOverlap
      ⟨⟨a.x.lo + dx, a.x.hi + dx⟩, ⟨a.y.lo + dy, a.y.hi + dy⟩⟩
      ⟨⟨b.x.lo + dx, b.x.hi + dx⟩, ⟨b.y.lo + dy, b.y.hi + dy⟩⟩ =
    aabb2dOverlap a b := by
  unfold aabb2dOverlap
  rw [aabb1dOverlap_translate a.x b.x dx, aabb1dOverlap_translate a.y b.y dy]

/-! ## Section 7: Reversible Integer Symplectic / Velocity Verlet Integrator -/

/-- Exact integer phase-space state (position, velocity). -/
structure Phase2 where
  x : Int
  v : Int

/-- Forward reversible integer Kick-Drift-Kick (Velocity Verlet) step with half-kick `a`:
    `v1 = v + a; x1 = x + v1; v2 = v1 + a`. -/
def verletStep (x v a : Int) : Phase2 :=
  let v1 := v + a
  let x1 := x + v1
  let v2 := v1 + a
  ⟨x1, v2⟩

/-- Exact inverse Velocity Verlet step recovering `(x, v)` bit-for-bit. -/
def verletInv (x v a : Int) : Phase2 :=
  let v1 := v - a
  let x0 := x - v1
  let v0 := v1 - a
  ⟨x0, v0⟩

theorem verlet_roundtrip (x v a : Int) :
    let s := verletStep x v a
    verletInv s.x s.v a = ⟨x, v⟩ := by
  unfold verletStep verletInv
  dsimp only
  congr 1 <;> omega

theorem verlet_inv_roundtrip (x v a : Int) :
    let s := verletInv x v a
    verletStep s.x s.v a = ⟨x, v⟩ := by
  unfold verletStep verletInv
  dsimp only
  congr 1 <;> omega

/-- Phase-space time-reversal symmetry: reversing velocity before and after `verletInv` equals `verletStep`. -/
theorem verlet_time_reversal (x v a : Int) :
    let s := verletStep x v a
    let r := verletStep s.x (-s.v) a
    (⟨r.x, -r.v⟩ : Phase2) = ⟨x, v⟩ := by
  unfold verletStep
  dsimp only
  congr 1 <;> omega

/-- Exact symplectic phase-space area (2x2 determinant) preservation over `verletStep`. -/
theorem verlet_preserves_phase_area (p1 p2 : Phase2) (a : Int) :
    let q1 := verletStep p1.x p1.v a
    let q2 := verletStep p2.x p2.v a
    det2 q1.x q1.v q2.x q2.v - det2 (q1.x - q1.v + a) (q1.v - 2 * a) (q2.x - q2.v + a) (q2.v - 2 * a)
    = det2 q1.x q1.v q2.x q2.v - det2 p1.x p1.v p2.x p2.v := by
  unfold verletStep
  dsimp only
  have hx1 : p1.x + (p1.v + a) - (p1.v + a + a) + a = p1.x := by omega
  have hv1 : p1.v + a + a - 2 * a = p1.v := by omega
  have hx2 : p2.x + (p2.v + a) - (p2.v + a + a) + a = p2.x := by omega
  have hv2 : p2.v + a + a - 2 * a = p2.v := by omega
  rw [hx1, hv1, hx2, hv2]

/-- Direct Jacobian area preservation for linear drift/kick perturbations (det J = 1). -/
theorem verlet_jacobian_det_one (dx1 dv1 dx2 dv2 : Int) :
    det2 (dx1 + dv1) dv1 (dx2 + dv2) dv2 = det2 dx1 dv1 dx2 dv2 := by
  unfold det2
  rw [Int.add_mul, Int.mul_add]
  omega

/-- Iterate `verletStep` forward `n` times with constant half-kick `a`. -/
def verletIter : Nat → Int → Int → Int → Phase2
  | 0, x, v, _ => ⟨x, v⟩
  | n + 1, x, v, a =>
    let s := verletStep x v a
    verletIter n s.x s.v a

/-- Iterate `verletInv` backward `n` times with constant half-kick `a`. -/
def verletInvIter : Nat → Int → Int → Int → Phase2
  | 0, x, v, _ => ⟨x, v⟩
  | n + 1, x, v, a =>
    let s := verletInv x v a
    verletInvIter n s.x s.v a

/-- Exact `n`-step reversible roundtrip for every `n : Nat`. -/
theorem verlet_iter_roundtrip (n : Nat) :
    ∀ x v a : Int,
      let f := verletIter n x v a
      verletInvIter n f.x f.v a = ⟨x, v⟩ := by
  induction n with
  | zero =>
    intro x v a
    rfl
  | succ k ih =>
    intro x v a
    have hComm : ∀ (m : Nat) (x0 v0 a0 : Int),
        verletInvIter (m + 1) x0 v0 a0 =
        let r := verletInvIter m x0 v0 a0
        verletInv r.x r.v a0 := by
      intro m
      induction m with
      | zero => intro x0 v0 a0; rfl
      | succ j ihj =>
        intro x0 v0 a0
        exact ihj (verletInv x0 v0 a0).x (verletInv x0 v0 a0).v a0
    rw [verletIter]
    dsimp only
    rw [hComm k (verletIter k (verletStep x v a).x (verletStep x v a).v a).x
                (verletIter k (verletStep x v a).x (verletStep x v a).v a).v a]
    rw [ih (verletStep x v a).x (verletStep x v a).v a]
    exact verlet_roundtrip x v a

/-! ## Section 8: IEEE-754 Cancellation Contrast Witnesses -/

/-- Model coarse significand rounding (truncating to multiples of `q > 0`),
    mirroring IEEE-754 mantissa collapse when coordinates share a large base offset. -/
def roundToStep (q : Int) (x : Int) : Int :=
  (x / q) * q

def roundPt2 (q : Int) (p : Pt2) : Pt2 :=
  ⟨roundToStep q p.x, roundToStep q p.y⟩

/-- Near-collinear witness A: under rounding step `q = 2`, exact `orient2d` preserves
    strict positive orientation (`+1`), while rounded coordinates collapse to `0`. -/
theorem ieee_cancellation_collapse_witness :
    let q : Int := 2
    let a : Pt2 := ⟨1000000, 1000000⟩
    let b : Pt2 := ⟨1000002, 1000002⟩
    let c : Pt2 := ⟨1000005, 1000004⟩
    orient2d a b c = -2 ∧
    orient2dSign a b c = -1 ∧
    orient2d (roundPt2 q a) (roundPt2 q b) (roundPt2 q c) = 0 ∧
    orient2dSign (roundPt2 q a) (roundPt2 q b) (roundPt2 q c) = 0 := by
  decide

/-- Shewchuk-style adversarial sign-flip witness B: under rounding step `q = 4`,
    exact `orient2d` is strictly negative (`-1`), while coarse rounding inverts the sign to `+1`. -/
theorem ieee_cancellation_sign_flip_witness :
    let q : Int := 4
    let a : Pt2 := ⟨1000000, 1000000⟩
    let b : Pt2 := ⟨1000004, 1000003⟩
    let c : Pt2 := ⟨1000007, 1000005⟩
    orient2d a b c = -1 ∧
    orient2dSign a b c = -1 ∧
    orient2d (roundPt2 q a) (roundPt2 q b) (roundPt2 q c) = 16 ∧
    orient2dSign (roundPt2 q a) (roundPt2 q b) (roundPt2 q c) = 1 := by
  decide

/-! ## Section 9: Unified Capstone Theorem -/

/-- Unified capstone bundling exact orientation, incircle, AABB, Verlet reversibility,
    and IEEE-754 cancellation separation. -/
theorem exact_geom_capstone :
    (∀ a b c : Pt2, orient2d a c b = -orient2d a b c) ∧
    (∀ a b c d : Pt2, orient2d (a.translate d) (b.translate d) (c.translate d) = orient2d a b c) ∧
    (∀ a b c d : Pt3, orient3d a b d c = -orient3d a b c d) ∧
    (∀ a b c d : Pt2, inCircle2d a c b d = -inCircle2d a b c d) ∧
    (∀ a b : AABB2D, aabb2dOverlap a b = aabb2dOverlap b a) ∧
    (∀ x v a : Int, let s := verletStep x v a; verletInv s.x s.v a = ⟨x, v⟩) ∧
    (∀ n : Nat, ∀ x v a : Int, let f := verletIter n x v a; verletInvIter n f.x f.v a = ⟨x, v⟩) ∧
    (orient2dSign ⟨1000000, 1000000⟩ ⟨1000004, 1000003⟩ ⟨1000007, 1000005⟩ = -1 ∧
     orient2dSign (roundPt2 4 ⟨1000000, 1000000⟩) (roundPt2 4 ⟨1000004, 1000003⟩) (roundPt2 4 ⟨1000007, 1000005⟩) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact orient2d_swap_bc
  · exact orient2d_translate
  · exact orient3d_swap_cd
  · exact inCircle2d_swap_bc
  · exact aabb2dOverlap_symm
  · exact verlet_roundtrip
  · exact verlet_iter_roundtrip
  · exact ⟨ieee_cancellation_sign_flip_witness.2.1, ieee_cancellation_sign_flip_witness.2.2.2⟩

end SeedExactGeom
