/-
  Seed.SeedMeasurement — Optimal Continuous-to-Discrete Measurement &
  Decoherence Interface
  ================================================================================
  Standalone Pure-Init Lean 4 formalization:
    - zero import, zero sorry, zero admit, zero axiom, zero native_decide
    - zero set_option, zero unsafe/partial/extern, zero custom datatypes
    - zero .olean artifacts

  Formalizes:
    1. Memoryless truncation secular drift (`truncQ q x := (x / q) * q`)
       accumulating exact linear drift `T * (q - 1)` on constant sub-LSB input.
    2. Exact 1st-order Sigma-Delta error-feedback conservation:
       exact telescoping identity `sumDiff xs qs = e_T - e_0` for ALL horizons `T`
       and universal O(1) bounded cumulative error `|sumDiff| <= 2 * bound`
       (strict asymptotic separation vs. O(T) naive truncation).
    3. Schmitt-Trigger hysteresis noise immunity:
       `2 * Delta` deadband guarantees zero chattering under `|eta| <= Delta`
       vs. constructive zero-hysteresis chatter witness.
    4. Quantized discrete Lyapunov stability threshold:
       `q + 2 * Delta < alpha * |x|` guarantees strict Lyapunov decay outside
       the deadband and finite-step entry into the ultimate-bound ball.
    5. Walsh-4 conjugate-basis pre-rotation measurement erasure savings &
       unified capstone theorem (`measurement_interface_capstone`).
-/

namespace SeedMeasurement

/-! ## Shared Integer Magnitude & Sequence Helpers -/

/-- Exact integer absolute value. -/
def iabs (x : Int) : Int :=
  if x ≥ 0 then x else -x

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs
  omega

theorem iabs_le_iff (x b : Int) : iabs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold iabs
  omega

theorem iabs_sub_le (a b : Int) : iabs (a - b) ≤ iabs a + iabs b := by
  unfold iabs
  omega

theorem iabs_add_le (a b : Int) : iabs (a + b) ≤ iabs a + iabs b := by
  unfold iabs
  omega

/-- Floor-to-grid quantization with step size `q` (Euclidean `Int.ediv`).
    For `q = 2^k`, this matches two's-complement arithmetic right shift
    `ashr(x, k) << k` identically across all positive and negative integers. -/
def truncQ (q x : Int) : Int :=
  (x / q) * q

/-- Cumulative signed difference `sum_t (x_t - y_t)`. -/
def sumDiff : List Int → List Int → Int
  | x :: xs, y :: ys => (x - y) + sumDiff xs ys
  | _, _ => 0

theorem sumDiff_nil_left (ys : List Int) : sumDiff [] ys = 0 := by
  cases ys <;> rfl

theorem sumDiff_nil_right (xs : List Int) : sumDiff xs [] = 0 := by
  cases xs <;> rfl

theorem sumDiff_cons (x y : Int) (xs ys : List Int) :
    sumDiff (x :: xs) (y :: ys) = (x - y) + sumDiff xs ys := rfl

/-- Constant-input horizon stream of length `T`. -/
def constStream : Nat → Int → List Int
  | 0, _ => []
  | n + 1, c => c :: constStream n c

@[simp] theorem constStream_length (T : Nat) (c : Int) :
    (constStream T c).length = T := by
  induction T with
  | zero => rfl
  | succ n ih => simp [constStream, ih]

/-! ## Section 1: Memoryless Truncation Secular Drift -/

/-- Run memoryless truncation pointwise over a stream. -/
def truncRun (q : Int) : List Int → List Int
  | [] => []
  | x :: xs => truncQ q x :: truncRun q xs

theorem truncRun_length (q : Int) (xs : List Int) :
    (truncRun q xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [truncRun, ih]

/-- For `q > 0`, `truncQ q x` never exceeds `x` and leaves residual in `[0, q)`. -/
theorem truncQ_residual_bounds (q x : Int) (hq : 0 < q) :
    0 ≤ x - truncQ q x ∧ x - truncQ q x < q := by
  unfold truncQ
  have hdiv : x % q + q * (x / q) = x := Int.emod_add_mul_ediv x q
  have hcomm : (x / q) * q = q * (x / q) := Int.mul_comm (x / q) q
  have hmod_lo : 0 ≤ x % q := Int.emod_nonneg x (by omega)
  have hmod_hi : x % q < q := Int.emod_lt_of_pos x hq
  omega

/-- Any non-negative sub-LSB input `0 ≤ x < q` truncates identically to zero. -/
theorem truncQ_sub_lsb_zero (q x : Int) (hx0 : 0 ≤ x) (hxq : x < q) :
    truncQ q x = 0 := by
  unfold truncQ
  have hd : x / q = 0 := Int.ediv_eq_zero_of_lt hx0 hxq
  rw [hd]
  omega

/-- Memoryless truncation preserves exact multiples of `q`. -/
theorem truncQ_multiple_exact (q m : Int) (hq : 0 < q) :
    truncQ q (m * q) = m * q := by
  unfold truncQ
  rw [Int.mul_ediv_cancel m (by omega)]

/-- On any constant sub-LSB input `0 ≤ c < q`, memoryless truncation accumulates
    exact linear drift `T * c` across horizon `T`. -/
theorem naive_trunc_const_drift (q c : Int) (T : Nat) (hc0 : 0 ≤ c) (hcq : c < q) :
    sumDiff (constStream T c) (truncRun q (constStream T c)) = (T : Int) * c := by
  induction T with
  | zero =>
    simp [constStream, truncRun, sumDiff]
  | succ n ih =>
    simp only [constStream, truncRun, sumDiff]
    rw [truncQ_sub_lsb_zero q c hc0 hcq, ih]
    have hsucc : ((n + 1 : Nat) : Int) * c = c + (n : Int) * c := by
      have : ((n + 1 : Nat) : Int) = 1 + (n : Int) := by omega
      rw [this, Int.add_mul, Int.one_mul]
    omega

/-- Special case `c = q - 1`: exact secular drift `T * (q - 1)` for all horizons `T`. -/
theorem naive_trunc_secular_drift (q : Int) (T : Nat) (hq : 0 < q) :
    sumDiff (constStream T (q - 1)) (truncRun q (constStream T (q - 1))) =
      (T : Int) * (q - 1) :=
  naive_trunc_const_drift q (q - 1) T (by omega) (by omega)

/-- Every stream processed by memoryless truncation incurs non-negative cumulative drift. -/
theorem naive_trunc_drift_nonneg (q : Int) (xs : List Int) (hq : 0 < q) :
    0 ≤ sumDiff xs (truncRun q xs) := by
  induction xs with
  | nil => simp [sumDiff]
  | cons x xs ih =>
    simp only [truncRun, sumDiff]
    have hb := (truncQ_residual_bounds q x hq).1
    omega

/-- Unbounded O(T) drift: for any `q ≥ 2` and any constant threshold `B ≥ 0`,
    there exists a horizon `T` where naive truncation drift strictly exceeds `B`. -/
theorem naive_trunc_unbounded_drift (q B : Int) (hq : 2 ≤ q) (hB : 0 ≤ B) :
    ∃ T : Nat,
      B < sumDiff (constStream T (q - 1)) (truncRun q (constStream T (q - 1))) := by
  refine ⟨B.toNat + 1, ?_⟩
  rw [naive_trunc_secular_drift q (B.toNat + 1) (by omega)]
  have h1 : (B.toNat : Int) = B := Int.toNat_of_nonneg hB
  have h2 : 1 ≤ q - 1 := by omega
  have h3 : ((B.toNat + 1 : Nat) : Int) = B + 1 := by omega
  rw [h3]
  exact Int.lt_of_lt_of_le (by omega) (Int.mul_le_mul_of_nonneg_left h2 (by omega))

/-! ## Section 2: Exact 1st-Order Sigma-Delta Error-Feedback Conservation -/

/-- Single 1st-order Sigma-Delta error-feedback quantization step:
    returns `(q_out, err_next)` where `u = x + err_in`, `q_out = truncQ q u`,
    and `err_next = u - q_out`. -/
def sd1Step (q x errIn : Int) : Int × Int :=
  let u := x + errIn
  let y := truncQ q u
  (y, u - y)

/-- Single-step exact conservation law: `x + errIn = q_out + err_next` for ALL inputs. -/
theorem sd1_step_conservation (q x errIn : Int) :
    (sd1Step q x errIn).1 + (sd1Step q x errIn).2 = x + errIn := by
  simp only [sd1Step]
  omega

/-- Equivalent difference form: `x - q_out = err_next - errIn`. -/
theorem sd1_step_diff_eq (q x errIn : Int) :
    x - (sd1Step q x errIn).1 = (sd1Step q x errIn).2 - errIn := by
  simp only [sd1Step]
  omega

/-- Single-step exact residual bound: `0 ≤ err_next < q` for ALL `x, errIn` when `q > 0`. -/
theorem sd1_step_residual_bounds (q x errIn : Int) (hq : 0 < q) :
    0 ≤ (sd1Step q x errIn).2 ∧ (sd1Step q x errIn).2 < q := by
  simp only [sd1Step]
  exact truncQ_residual_bounds q (x + errIn) hq

/-- Multi-step 1st-order Sigma-Delta execution returning `(quantized_stream, final_error)`. -/
def sd1Run (q err0 : Int) : List Int → List Int × Int
  | [] => ([], err0)
  | x :: xs =>
    let p := sd1Step q x err0
    let rest := sd1Run q p.2 xs
    (p.1 :: rest.1, rest.2)

theorem sd1Run_length (q err0 : Int) (xs : List Int) :
    (sd1Run q err0 xs).1.length = xs.length := by
  induction xs generalizing err0 with
  | nil => rfl
  | cons x xs ih =>
    simp only [sd1Run, List.length_cons]
    exact congrArg (· + 1) (ih (sd1Step q x err0).2)

/-- Exact telescoping identity for ALL input streams `xs` and ALL horizons `T`:
    `sumDiff xs qs = e_T - e_0`. -/
theorem sd1_exact_telescoping (q err0 : Int) (xs : List Int) :
    sumDiff xs (sd1Run q err0 xs).1 = (sd1Run q err0 xs).2 - err0 := by
  induction xs generalizing err0 with
  | nil =>
    simp [sd1Run, sumDiff]
  | cons x xs ih =>
    simp only [sd1Run, sumDiff]
    have hstep := sd1_step_diff_eq q x err0
    have hrest := ih (sd1Step q x err0).2
    omega

/-- Residual invariant across arbitrary horizons: for non-empty streams,
    `0 ≤ e_T < q`; for empty streams, `e_T = e_0`. -/
theorem sd1_final_err_bounds (q err0 : Int) (xs : List Int) (hq : 0 < q)
    (he0 : 0 ≤ err0 ∧ err0 < q) :
    0 ≤ (sd1Run q err0 xs).2 ∧ (sd1Run q err0 xs).2 < q := by
  induction xs generalizing err0 with
  | nil => exact he0
  | cons x xs ih =>
    simp only [sd1Run]
    exact ih (sd1Step q x err0).2 (sd1_step_residual_bounds q x err0 hq)

/-- Sharp O(1) cumulative error bound: starting from `0 ≤ e_0 < q`,
    `|sumDiff xs qs| < q` for ALL streams and ALL horizons `T`. -/
theorem sd1_sharp_bounded_error (q err0 : Int) (xs : List Int) (hq : 0 < q)
    (he0 : 0 ≤ err0 ∧ err0 < q) :
    iabs (sumDiff xs (sd1Run q err0 xs).1) < q := by
  rw [sd1_exact_telescoping]
  have hf := sd1_final_err_bounds q err0 xs hq he0
  unfold iabs
  omega

/-- Universal O(1) bounded cumulative error: if `|e_0| ≤ bound` and `0 < q ≤ bound`,
    then `|sumDiff xs qs| ≤ 2 * bound` for ALL streams `xs` and ALL horizons `T`. -/
theorem sd1_universal_bounded_error (q err0 bound : Int) (xs : List Int)
    (hq : 0 < q) (hqb : q ≤ bound) (he0 : iabs err0 ≤ bound) :
    iabs (sumDiff xs (sd1Run q err0 xs).1) ≤ 2 * bound := by
  rw [sd1_exact_telescoping]
  have hfinal : iabs (sd1Run q err0 xs).2 ≤ bound := by
    cases xs with
    | nil =>
      simpa [sd1Run] using he0
    | cons x rest =>
      simp only [sd1Run]
      have hs := sd1_step_residual_bounds q x err0 hq
      have hrest := sd1_final_err_bounds q (sd1Step q x err0).2 rest hq hs
      unfold iabs
      omega
  have htri := iabs_sub_le (sd1Run q err0 xs).2 err0
  omega

/-- Constant-horizon wrapper confirming exact telescoping over `T` samples. -/
theorem sd1_const_bounded_error (q err0 bound c : Int) (T : Nat)
    (hq : 0 < q) (hqb : q ≤ bound) (he0 : iabs err0 ≤ bound) :
    iabs (sumDiff (constStream T c) (sd1Run q err0 (constStream T c)).1) ≤ 2 * bound :=
  sd1_universal_bounded_error q err0 bound (constStream T c) hq hqb he0

/-- Strict asymptotic separation: for every `q ≥ 2`, `bound ≥ q`, and `|e_0| ≤ bound`,
    there exists a horizon `T` where naive truncation drift strictly exceeds `2 * bound`
    while Sigma-Delta cumulative error on the exact same stream stays `≤ 2 * bound`. -/
theorem sd1_asymptotic_separation (q err0 bound : Int)
    (hq : 2 ≤ q) (hqb : q ≤ bound) (he0 : iabs err0 ≤ bound) :
    ∃ T : Nat,
      2 * bound < sumDiff (constStream T (q - 1)) (truncRun q (constStream T (q - 1))) ∧
      iabs (sumDiff (constStream T (q - 1)) (sd1Run q err0 (constStream T (q - 1))).1) ≤ 2 * bound := by
  have hb0 : 0 ≤ 2 * bound := by omega
  obtain ⟨T, hdrift⟩ := naive_trunc_unbounded_drift q (2 * bound) hq hb0
  exact ⟨T, hdrift, sd1_const_bounded_error q err0 bound (q - 1) T (by omega) hqb he0⟩

/-- Sigma-Delta on zero initial error and constant multiple `m * q` is exact at every step. -/
theorem sd1_zero_error_on_multiples (q m : Int) (hq : 0 < q) :
    sd1Step q (m * q) 0 = (m * q, 0) := by
  simp only [sd1Step, Int.add_zero]
  have hm := truncQ_multiple_exact q m hq
  rw [hm]
  simp

/-! ## Section 3: Schmitt-Trigger Hysteresis Noise Immunity -/

/-- Schmitt-Trigger step with lower threshold `lowTh` and upper threshold `highTh`.
    Inside the closed deadband `[lowTh, highTh]`, state is strictly preserved. -/
def schmittStep (lowTh highTh sample : Int) (prev : Bool) : Bool :=
  if prev then
    if sample < lowTh then false else true
  else
    if sample > highTh then true else false

/-- Run Schmitt-Trigger over a stream, returning final state. -/
def schmittRun (lowTh highTh : Int) (prev : Bool) : List Int → Bool
  | [] => prev
  | s :: ss => schmittRun lowTh highTh (schmittStep lowTh highTh s prev) ss

/-- Count state transitions (toggles) across a Schmitt-Trigger run. -/
def schmittToggles (lowTh highTh : Int) (prev : Bool) : List Int → Nat
  | [] => 0
  | s :: ss =>
    let nxt := schmittStep lowTh highTh s prev
    (if nxt == prev then 0 else 1) + schmittToggles lowTh highTh nxt ss

/-- Single-step deadband immunity: any sample inside `[lowTh, highTh]` causes zero toggle. -/
theorem schmitt_step_immune (lowTh highTh sample : Int) (prev : Bool)
    (hlo : lowTh ≤ sample) (hhi : sample ≤ highTh) :
    schmittStep lowTh highTh sample prev = prev := by
  unfold schmittStep
  cases prev <;> simp only [↓reduceIte, Bool.false_eq_true]
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega)]

/-- Genuine high excursion `sample > highTh` switches state to `true`. -/
theorem schmitt_switches_high (lowTh highTh sample : Int) (prev : Bool)
    (hlo : lowTh ≤ highTh) (hhi : sample > highTh) :
    schmittStep lowTh highTh sample prev = true := by
  unfold schmittStep
  cases prev <;> simp only [↓reduceIte, Bool.false_eq_true]
  · rw [ite_eq_left hhi]
  · rw [ite_eq_right (by omega)]

/-- Genuine low excursion `sample < lowTh` switches state to `false`. -/
theorem schmitt_switches_low (lowTh highTh sample : Int) (prev : Bool)
    (hlo : lowTh ≤ highTh) (hlow : sample < lowTh) :
    schmittStep lowTh highTh sample prev = false := by
  unfold schmittStep
  cases prev <;> simp only [↓reduceIte, Bool.false_eq_true]
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left hlow]

/-- Multi-step deadband immunity: for ANY noise stream bounded by `|eta| ≤ delta`,
    a Schmitt-Trigger with deadband `[thresh - delta, thresh + delta]` of width
    `2 * delta` preserves its state identically. -/
theorem schmitt_deadband_preserves_state (thresh delta : Int) (prev : Bool)
    (etas : List Int) (hbound : ∀ η ∈ etas, iabs η ≤ delta) :
    schmittRun (thresh - delta) (thresh + delta) prev (etas.map (fun η => thresh + η)) = prev := by
  induction etas with
  | nil => rfl
  | cons η rest ih =>
    simp only [List.map_cons, schmittRun]
    have hη := hbound η (by simp)
    rw [iabs_le_iff] at hη
    rw [schmitt_step_immune (thresh - delta) (thresh + delta) (thresh + η) prev
          (by omega) (by omega)]
    exact ih (fun e he => hbound e (by simp [he]))

/-- Zero chattering theorem: `2 * delta` deadband produces EXACTLY 0 toggles under
    ALL bounded noise streams `|eta| ≤ delta`, for ALL horizons. -/
theorem schmitt_zero_chatter (thresh delta : Int) (prev : Bool)
    (etas : List Int) (hbound : ∀ η ∈ etas, iabs η ≤ delta) :
    schmittToggles (thresh - delta) (thresh + delta) prev (etas.map (fun η => thresh + η)) = 0 := by
  induction etas with
  | nil => rfl
  | cons η rest ih =>
    simp only [List.map_cons, schmittToggles]
    have hη := hbound η (by simp)
    rw [iabs_le_iff] at hη
    rw [schmitt_step_immune (thresh - delta) (thresh + delta) (thresh + η) prev
          (by omega) (by omega)]
    simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (fun e he => hbound e (by simp [he]))

/-- Alternating bounded noise stream `[+1, -1, +1, -1, ...]` of length `2 * k`. -/
def altNoise : Nat → List Int
  | 0 => []
  | k + 1 => 1 :: (-1) :: altNoise k

theorem altNoise_bounded (k : Nat) (delta : Int) (hd : 1 ≤ delta) :
    ∀ η ∈ altNoise k, iabs η ≤ delta := by
  induction k with
  | zero => intro _ h; cases h
  | succ n ih =>
    intro η hη
    simp only [altNoise, List.mem_cons] at hη
    rcases hη with rfl | rfl | hrest
    · unfold iabs; omega
    · unfold iabs; omega
    · exact ih η hrest

/-- Zero-hysteresis comparator is the degenerate case `lowTh = thresh, highTh = thresh`. -/
theorem zero_hyst_alt_toggles (thresh : Int) (k : Nat) :
    schmittToggles thresh thresh false ((altNoise k).map (fun η => thresh + η)) = 2 * k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [altNoise, List.map_cons, schmittToggles]
    have h1 : schmittStep thresh thresh (thresh + 1) false = true :=
      schmitt_switches_high thresh thresh (thresh + 1) false (by omega) (by omega)
    have h2 : schmittStep thresh thresh (thresh + -1) true = false :=
      schmitt_switches_low thresh thresh (thresh + -1) true (by omega) (by omega)
    rw [h1, h2]
    have ht1 : (if (true == false) = true then 0 else 1) = 1 := rfl
    have ht2 : (if (false == true) = true then 0 else 1) = 1 := rfl
    rw [ht1, ht2, ih]
    omega

/-- Constructive noise-immunity separation: for any `delta ≥ 1` and any `k ≥ 1`,
    bounded alternating noise `|η| ≤ delta` causes `2 * k` toggles on a zero-hysteresis
    comparator while `schmitt_zero_chatter` yields EXACTLY `0` toggles. -/
theorem schmitt_vs_zero_hyst_witness (thresh delta : Int) (k : Nat)
    (hd : 1 ≤ delta) (hk : 1 ≤ k) :
    let etas := altNoise k
    schmittToggles (thresh - delta) (thresh + delta) false (etas.map (fun η => thresh + η)) = 0 ∧
    schmittToggles thresh thresh false (etas.map (fun η => thresh + η)) = 2 * k ∧
    0 < schmittToggles thresh thresh false (etas.map (fun η => thresh + η)) := by
  refine ⟨?_, zero_hyst_alt_toggles thresh k, ?_⟩
  · exact schmitt_zero_chatter thresh delta false (altNoise k) (altNoise_bounded k delta hd)
  · rw [zero_hyst_alt_toggles]; omega

/-! ## Section 4: Quantized Discrete Lyapunov Stability Threshold -/

/-- Exact integer Lyapunov decay theorem:
    If the closed-loop state satisfies `|xNext| ≤ |x| - alpha * |x| + |err| + |noise|`
    with quantization error `|err| ≤ q` and bounded hysteresis/sensor noise `|noise| ≤ 2 * delta`,
    then strictly outside the deadband (`q + 2 * delta < alpha * |x|`), the Lyapunov function
    `V(x) = |x|` strictly decreases: `|xNext| < |x|`. -/
theorem lyap_strict_decay (x xNext alpha q delta err noise : Int)
    (herr : iabs err ≤ q)
    (hnoise : iabs noise ≤ 2 * delta)
    (hplant : iabs xNext ≤ iabs x - alpha * iabs x + iabs err + iabs noise)
    (hthresh : q + 2 * delta < alpha * iabs x) :
    iabs xNext < iabs x := by
  omega

/-- Rational-free scaled version (`alpha = alphaNum / scale`, `scale > 0`):
    if `scale * |xNext| ≤ (scale - alphaNum) * |x| + scale * (q + 2 * delta)`
    and `scale * (q + 2 * delta) < alphaNum * |x|`, then `|xNext| < |x|`. -/
theorem lyap_strict_decay_scaled (scale alphaNum x xNext q delta err noise : Int)
    (hscale : 0 < scale)
    (herr : iabs err ≤ q)
    (hnoise : iabs noise ≤ 2 * delta)
    (hplant : scale * iabs xNext ≤ (scale - alphaNum) * iabs x + scale * (iabs err + iabs noise))
    (hthresh : scale * (q + 2 * delta) < alphaNum * iabs x) :
    iabs xNext < iabs x := by
  have h1 : scale * (iabs err + iabs noise) ≤ scale * (q + 2 * delta) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h2 : (scale - alphaNum) * iabs x = scale * iabs x - alphaNum * iabs x :=
    Int.sub_mul scale alphaNum (iabs x)
  have h3 : scale * iabs xNext < scale * iabs x := by omega
  exact Int.lt_of_mul_lt_mul_left h3 (by omega)

/-- Concrete quantized proportional controller matching `adc_shaper.seed`:
    `target = x / 2` (gain `alpha = 1/2`, i.e. `alphaNum = 1, scale = 2`),
    shaped through 1st-order Sigma-Delta `sd1Step q target errIn`, applied to plant
    `xNext = x - u + noise`. -/
def lyapCtrlStep (q x errIn noise : Int) : Int :=
  let target := x / 2
  let u := (sd1Step q target errIn).1
  x - u + noise

/-- Exact Lyapunov contraction for the concrete Sigma-Delta proportional controller
    when `|errIn| < q`, `|noise| ≤ 2 * delta`, and `2 * (q + 2 * delta) < |x|`
    (i.e. `q + 2 * delta < (1/2) * |x|`, exact `alpha = 1/2` threshold). -/
theorem lyap_ctrl_strict_decay (q delta x errIn noise : Int)
    (hq : 0 < q) (_hd : 0 ≤ delta)
    (he : 0 ≤ errIn ∧ errIn < q)
    (hnoise : iabs noise ≤ 2 * delta)
    (hbig : 2 * (q + 2 * delta) < iabs x) :
    iabs (lyapCtrlStep q x errIn noise) < iabs x := by
  unfold lyapCtrlStep sd1Step
  dsimp only
  have hres := truncQ_residual_bounds q (x / 2 + errIn) hq
  have hdiv : x % 2 + 2 * (x / 2) = x := Int.emod_add_mul_ediv x 2
  have hm0 : 0 ≤ x % 2 := Int.emod_nonneg x (by omega)
  have hm1 : x % 2 < 2 := Int.emod_lt_of_pos x (by omega)
  rw [iabs_le_iff] at hnoise
  unfold iabs at hbig ⊢
  omega

/-- Iterate an integer transition function `n` times from initial state `x`. -/
def iterInt (stepFn : Int → Int) : Nat → Int → Int
  | 0, x => x
  | n + 1, x => iterInt stepFn n (stepFn x)

theorem iterInt_step_comm (stepFn : Int → Int) (n : Nat) (x : Int) :
    iterInt stepFn (n + 1) x = stepFn (iterInt stepFn n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ m ih => exact ih (stepFn x)

/-- Finite-step descent: any Lyapunov function that strictly decreases by at least 1
    while strictly above deadband radius `R` reaches `|x| ≤ R` in at most `|x_0| - R` steps. -/
theorem lyap_reaches_deadband (stepFn : Int → Int) (R : Int) (_hR : 0 ≤ R)
    (hdec : ∀ x : Int, R < iabs x → iabs (stepFn x) < iabs x) :
    ∀ (k : Nat) (x : Int), iabs x ≤ R + k → ∃ n : Nat, n ≤ k ∧ iabs (iterInt stepFn n x) ≤ R := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact ⟨0, Nat.le_refl 0, by simpa [iterInt] using hx⟩
  | succ m ih =>
    intro x hx
    by_cases hle : iabs x ≤ R
    · exact ⟨0, Nat.zero_le _, by simpa [iterInt] using hle⟩
    · have hgt : R < iabs x := by omega
      have hdrop := hdec x hgt
      have hbound : iabs (stepFn x) ≤ R + m := by omega
      obtain ⟨n, hn, hdone⟩ := ih (stepFn x) hbound
      exact ⟨n + 1, Nat.succ_le_succ hn, hdone⟩

/-- Deadband invariance: if a controller keeps states with `|x| ≤ R` inside `|x'| ≤ R`,
    the trajectory stays inside the deadband for all future steps. -/
theorem lyap_deadband_invariant (stepFn : Int → Int) (R : Int)
    (hinv : ∀ x : Int, iabs x ≤ R → iabs (stepFn x) ≤ R) (x : Int) (hx : iabs x ≤ R) :
    ∀ n : Nat, iabs (iterInt stepFn n x) ≤ R := by
  intro n
  induction n with
  | zero => exact hx
  | succ m ih =>
    rw [iterInt_step_comm]
    exact hinv _ ih

/-! ## Section 5: Walsh-4 Conjugate-Basis Pre-Rotation & Unified Capstone -/

/-- Unnormalized 4-channel Walsh-Hadamard transform `H_4` in pure integer arithmetic. -/
def walsh4 (x0 x1 x2 x3 : Int) : Int × Int × Int × Int :=
  (x0 + x1 + x2 + x3,
   x0 - x1 + x2 - x3,
   x0 + x1 - x2 - x3,
   x0 - x1 - x2 + x3)

/-- Exact involution / orthogonality: `H_4 (H_4 x) = 4 • x` (zero rounding loss). -/
theorem walsh4_involutive (x0 x1 x2 x3 : Int) :
    let w := walsh4 x0 x1 x2 x3
    walsh4 w.1 w.2.1 w.2.2.1 w.2.2.2 = (4 * x0, 4 * x1, 4 * x2, 4 * x3) := by
  dsimp only [walsh4]
  refine Prod.ext (by omega) (Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega)))

/-- Exact Parseval energy scaling: `||H_4 x||_2^2 = 4 * ||x||_2^2`. -/
theorem walsh4_parseval_exact (x0 x1 x2 x3 : Int) :
    let w := walsh4 x0 x1 x2 x3
    w.1 * w.1 + w.2.1 * w.2.1 + w.2.2.1 * w.2.2.1 + w.2.2.2 * w.2.2.2 =
      4 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3) := by
  simp only [walsh4]
  grind

/-- Total L1 quantization erasure error of naive per-channel truncation on 4 channels. -/
def naive4Err (q x0 x1 x2 x3 : Int) : Int :=
  (x0 - truncQ q x0) + (x1 - truncQ q x1) + (x2 - truncQ q x2) + (x3 - truncQ q x3)

/-- Total L1 quantization erasure error after Walsh-4 conjugate-basis pre-rotation. -/
def walsh4Err (q x0 x1 x2 x3 : Int) : Int :=
  let w := walsh4 x0 x1 x2 x3
  (w.1 - truncQ q w.1) + (w.2.1 - truncQ q w.2.1) +
    (w.2.2.1 - truncQ q w.2.2.1) + (w.2.2.2 - truncQ q w.2.2.2)

/-- On any coherent / common-mode 4-channel vector `(c, c, c, c)`, Walsh-4 collapses
    all 3 AC modes identically to zero and concentrates all energy into the DC mode `4 * c`. -/
theorem walsh4_coherent_ac_zero (c : Int) :
    walsh4 c c c c = (4 * c, 0, 0, 0) := by
  dsimp only [walsh4]
  refine Prod.ext (by omega) (Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega)))

/-- DC recovery without erasure: when each channel is individually sub-LSB (`0 ≤ c < q`)
    yet coherent sum `4 * c ≥ q`, naive truncation erases all 4 channels to `0`, while
    Walsh-4 pre-rotation preserves a nonzero quantized DC signal `truncQ q (4 * c) ≥ q`. -/
theorem walsh4_dc_no_erasure (q c : Int) (hq : 0 < q) (hc0 : 0 ≤ c) (hcq : c < q) (h4 : q ≤ 4 * c) :
    truncQ q c = 0 ∧ q ≤ truncQ q (walsh4 c c c c).1 := by
  refine ⟨truncQ_sub_lsb_zero q c hc0 hcq, ?_⟩
  rw [walsh4_coherent_ac_zero]
  dsimp only [truncQ]
  have hdiv : 1 ≤ (4 * c) / q := by
    have : q / q ≤ (4 * c) / q := Int.ediv_le_ediv hq h4
    rwa [Int.ediv_self (by omega)] at this
  have hmul : 1 * q ≤ ((4 * c) / q) * q := Int.mul_le_mul_of_nonneg_right hdiv (by omega)
  omega

/-- Strict measurement erasure savings: on any coherent sub-LSB vector `(c, c, c, c)`
    with `q ≤ 4 * c` and `c < q`, Walsh-4 quantization error is strictly smaller than
    naive 4-channel truncation error (`walsh4Err < naive4Err`, saving at least `q`). -/
theorem walsh4_erasure_strict_savings (q c : Int) (hq : 0 < q)
    (hc0 : 0 ≤ c) (hcq : c < q) (h4 : q ≤ 4 * c) :
    walsh4Err q c c c c < naive4Err q c c c c ∧
    walsh4Err q c c c c < q ∧
    naive4Err q c c c c = 4 * c := by
  have hnaive : naive4Err q c c c c = 4 * c := by
    unfold naive4Err
    rw [truncQ_sub_lsb_zero q c hc0 hcq]
    omega
  have hw_eq : walsh4Err q c c c c = 4 * c - truncQ q (4 * c) := by
    unfold walsh4Err
    rw [walsh4_coherent_ac_zero]
    dsimp only
    have h0 : truncQ q 0 = 0 := truncQ_sub_lsb_zero q 0 (by omega) hq
    rw [h0]
    omega
  have hwb : 0 ≤ 4 * c - truncQ q (4 * c) ∧ 4 * c - truncQ q (4 * c) < q :=
    truncQ_residual_bounds q (4 * c) hq
  refine ⟨?_, ?_, hnaive⟩ <;> omega

/-- Exact zero-error recovery at quarter-LSB amplitude `c = q / 4` (with `4 ∣ q`):
    naive truncation erases 100% of signal (`error = q`), while Walsh-4 recovers `0` error. -/
theorem walsh4_exact_zero_error_quarter_lsb (k : Int) (hk : 0 < k) :
    let q := 4 * k
    walsh4Err q k k k k = 0 ∧ naive4Err q k k k k = q := by
  have hq : 0 < 4 * k := by omega
  have hnaive : naive4Err (4 * k) k k k k = 4 * k := by
    unfold naive4Err
    rw [truncQ_sub_lsb_zero (4 * k) k (by omega) (by omega)]
    omega
  have hw : walsh4Err (4 * k) k k k k = 0 := by
    unfold walsh4Err
    rw [walsh4_coherent_ac_zero]
    dsimp only
    have h0 : truncQ (4 * k) 0 = 0 := truncQ_sub_lsb_zero (4 * k) 0 (by omega) hq
    have h1 : truncQ (4 * k) (4 * k) = 4 * k := by
      have hm := truncQ_multiple_exact (4 * k) 1 hq
      simpa using hm
    rw [h0, h1]
    omega
  exact ⟨hw, hnaive⟩

/-- Unified capstone theorem tying all 5 pillars of the continuous-to-discrete
    measurement & decoherence interface together. -/
theorem measurement_interface_capstone (q err0 bound thresh delta x errIn noise c : Int)
    (xs : List Int) (k : Nat)
    (hq : 2 ≤ q) (hqb : q ≤ bound) (he0 : iabs err0 ≤ bound)
    (hd : 1 ≤ delta) (hk : 1 ≤ k)
    (he_step : 0 ≤ errIn ∧ errIn < q)
    (hnoise : iabs noise ≤ 2 * delta)
    (hbig : 2 * (q + 2 * delta) < iabs x)
    (hc0 : 0 ≤ c) (hcq : c < q) (h4 : q ≤ 4 * c) :
    -- (1) Naive truncation secular drift grows linearly without bound
    (∃ T : Nat, 2 * bound < sumDiff (constStream T (q - 1)) (truncRun q (constStream T (q - 1)))) ∧
    -- (2) Sigma-Delta satisfies exact telescoping conservation & universal O(1) bound
    (sumDiff xs (sd1Run q err0 xs).1 = (sd1Run q err0 xs).2 - err0 ∧
      iabs (sumDiff xs (sd1Run q err0 xs).1) ≤ 2 * bound) ∧
    -- (3) Schmitt-Trigger achieves 0 toggles vs 2*k toggles on zero-hysteresis
    (schmittToggles (thresh - delta) (thresh + delta) false
      ((altNoise k).map (fun η => thresh + η)) = 0 ∧
      schmittToggles thresh thresh false
        ((altNoise k).map (fun η => thresh + η)) = 2 * k) ∧
    -- (4) Concrete quantized Lyapunov controller strictly contracts outside deadband
    (iabs (lyapCtrlStep q x errIn noise) < iabs x) ∧
    -- (5) Walsh-4 pre-rotation prevents sub-LSB erasure with strictly lower error
    (truncQ q c = 0 ∧ q ≤ truncQ q (walsh4 c c c c).1 ∧
      walsh4Err q c c c c < naive4Err q c c c c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact naive_trunc_unbounded_drift q (2 * bound) hq (by omega)
  · exact ⟨sd1_exact_telescoping q err0 xs,
      sd1_universal_bounded_error q err0 bound xs (by omega) hqb he0⟩
  · have hs := schmitt_vs_zero_hyst_witness thresh delta k hd hk
    exact ⟨hs.1, hs.2.1⟩
  · exact lyap_ctrl_strict_decay q delta x errIn noise (by omega) (by omega) he_step hnoise hbig
  · have hd_rec := walsh4_dc_no_erasure q c (by omega) hc0 hcq h4
    have hw_sav := walsh4_erasure_strict_savings q c (by omega) hc0 hcq h4
    exact ⟨hd_rec.1, hd_rec.2, hw_sav.1⟩

end SeedMeasurement
