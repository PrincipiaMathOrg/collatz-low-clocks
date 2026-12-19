import Collatz.Community.Ledger.CosInterpolation

/-!
# Fourier coefficients of `|cos πx|` on `[0, 1]` (n-5bd0d09f3d)

The `s = 1/2` Fourier input requested in `lean-eaa00bb6ed20`:

* `integral_abs_cos`: `∫₀¹ |cos(πx)| dx = 2/π`.
* `integral_abs_cos_mul_cos`: for `k ≥ 1`,
  `∫₀¹ |cos(πx)| cos(2πkx) dx = (2/π) (-1)^{k+1} / (4k² - 1)`.
* `integral_abs_cos_mul_sin`: the sine coefficients vanish.
* `cosCoeff_div_ratio`: the ratio of the `k`-th cosine coefficient to the
  constant coefficient is `CosInterpolation.ratio k` for every `k : ℤ`
  (with the coefficient at `|k|`), completing the identification used by
  `CosInterpolation.sum_abs_ratio`.

Proof: split `[0, 1]` at `1/2`, where `cos(πx)` changes sign; on each half
use product-to-sum and the endpoints `sin((2k±1)π/2) = ∓(-1)^k`,
`sin((2k±1)π) = 0`, `cos((2k±1)π/2) = 0`, `cos((2k±1)π) = -1`.
-/

namespace CollatzConjecture.CosFourierCoefficients

open intervalIntegral

/-- Antiderivative form of `∫ cos(cx)`. -/
theorem integral_cos_mul (c a b : ℝ) (hc : c ≠ 0) :
    ∫ x in a..b, Real.cos (c * x) = (Real.sin (c * b) - Real.sin (c * a)) / c := by
  have hHas : ∀ x : ℝ, HasDerivAt (fun y => Real.sin (c * y) / c) (Real.cos (c * x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have h2 := (Real.hasDerivAt_sin (c * x)).comp x h1
    have h3 := h2.div_const c
    simpa only [Function.comp_def, mul_div_cancel_right₀ _ hc] using h3
  have hderiv : deriv (fun y => Real.sin (c * y) / c) = fun x => Real.cos (c * x) :=
    funext fun x => (hHas x).deriv
  have hdiff : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ (fun y => Real.sin (c * y) / c) x :=
    fun x _ => (hHas x).differentiableAt
  have hcont : ContinuousOn (fun x => Real.cos (c * x)) (Set.uIcc a b) := by fun_prop
  rw [intervalIntegral.integral_deriv_eq_sub' _ hderiv hdiff hcont, sub_div]

/-- Antiderivative form of `∫ sin(cx)`. -/
theorem integral_sin_mul (c a b : ℝ) (hc : c ≠ 0) :
    ∫ x in a..b, Real.sin (c * x) = (Real.cos (c * a) - Real.cos (c * b)) / c := by
  have hHas : ∀ x : ℝ, HasDerivAt (fun y => -Real.cos (c * y) / c) (Real.sin (c * x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have h2 := (Real.hasDerivAt_cos (c * x)).comp x h1
    have h3 := h2.neg.div_const c
    simpa only [Function.comp_def, Pi.neg_apply, neg_mul, neg_neg,
      mul_div_cancel_right₀ _ hc] using h3
  have hderiv : deriv (fun y => -Real.cos (c * y) / c) = fun x => Real.sin (c * x) :=
    funext fun x => (hHas x).deriv
  have hdiff : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ (fun y => -Real.cos (c * y) / c) x :=
    fun x _ => (hHas x).differentiableAt
  have hcont : ContinuousOn (fun x => Real.sin (c * x)) (Set.uIcc a b) := by fun_prop
  rw [intervalIntegral.integral_deriv_eq_sub' _ hderiv hdiff hcont]
  field_simp [hc] <;> ring

/-- Product-to-sum for cosines. -/
theorem cos_mul_cos (A B : ℝ) :
    Real.cos A * Real.cos B = (Real.cos (A + B) + Real.cos (A - B)) / 2 := by
  rw [Real.cos_add, Real.cos_sub]; ring

/-- Product-to-sum for `cos * sin`. -/
theorem sin_mul_cos (A B : ℝ) :
    Real.cos A * Real.sin B = (Real.sin (B + A) + Real.sin (B - A)) / 2 := by
  rw [Real.sin_add, Real.sin_sub]; ring

theorem abs_cos_of_mem_left {x : ℝ} (hx : x ∈ Set.uIcc 0 (1 / 2)) :
    |Real.cos (Real.pi * x)| = Real.cos (Real.pi * x) := by
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
  obtain ⟨hx0, hx1⟩ := hx
  apply abs_of_nonneg
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · have h0 : (0 : ℝ) ≤ Real.pi * x := mul_nonneg Real.pi_pos.le hx0
    have h1 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
    linarith
  · calc Real.pi * x ≤ Real.pi * (1 / 2) :=
        mul_le_mul_of_nonneg_left hx1 Real.pi_pos.le
      _ = Real.pi / 2 := by ring

theorem abs_cos_of_mem_right {x : ℝ} (hx : x ∈ Set.uIcc (1 / 2) 1) :
    |Real.cos (Real.pi * x)| = -Real.cos (Real.pi * x) := by
  rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
  obtain ⟨hx0, hx1⟩ := hx
  apply abs_of_nonpos
  have hθ : Real.pi * (1 - x) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · have h0 : (0 : ℝ) ≤ Real.pi * (1 - x) :=
        mul_nonneg Real.pi_pos.le (by linarith)
      have h1 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
      linarith
    · calc Real.pi * (1 - x) ≤ Real.pi * (1 - 1 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
        _ = Real.pi / 2 := by ring
  have hcos : 0 ≤ Real.cos (Real.pi * (1 - x)) := Real.cos_nonneg_of_mem_Icc hθ
  have heq : Real.pi * x = Real.pi - Real.pi * (1 - x) := by ring
  rw [heq, Real.cos_pi_sub]
  linarith

theorem ig_cos (c a b : ℝ) :
    IntervalIntegrable (fun x => Real.cos (c * x)) MeasureTheory.volume a b :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b

theorem ig_sin (c a b : ℝ) :
    IntervalIntegrable (fun x => Real.sin (c * x)) MeasureTheory.volume a b :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable a b

theorem ig_abs_cos (a b : ℝ) :
    IntervalIntegrable (fun x => |Real.cos (Real.pi * x)|) MeasureTheory.volume a b :=
  (continuous_abs.comp
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable a b

theorem integral_abs_cos : ∫ x in (0 : ℝ)..(1 : ℝ), |Real.cos (Real.pi * x)| = 2 / Real.pi := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (ig_abs_cos 0 (1 / 2)) (ig_abs_cos (1 / 2) 1)]
  rw [intervalIntegral.integral_congr (fun x hx => abs_cos_of_mem_left hx),
    intervalIntegral.integral_congr (fun x hx => abs_cos_of_mem_right hx),
    intervalIntegral.integral_neg,
    integral_cos_mul Real.pi 0 (1 / 2) Real.pi_ne_zero,
    integral_cos_mul Real.pi (1 / 2) 1 Real.pi_ne_zero]
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    show Real.pi * (1 : ℝ) = Real.pi by ring, Real.sin_pi,
    show Real.pi * (0 : ℝ) = 0 by ring, Real.sin_zero,
    sub_zero, zero_sub, neg_div, neg_neg, ← add_div]
  norm_num

theorem sin_odd_half_plus (k : ℕ) :
    Real.sin (((2 * (k : ℝ) + 1) * Real.pi) * (1 / 2)) = (-1) ^ k := by
  rw [show ((2 * (k : ℝ) + 1) * Real.pi) * (1 / 2) = (k : ℝ) * Real.pi + Real.pi / 2 by ring,
    Real.sin_add]
  simp [Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem sin_odd_half_minus (k : ℕ) :
    Real.sin (((2 * (k : ℝ) - 1) * Real.pi) * (1 / 2)) = -((-1) ^ k) := by
  rw [show ((2 * (k : ℝ) - 1) * Real.pi) * (1 / 2) = (k : ℝ) * Real.pi - Real.pi / 2 by ring,
    Real.sin_sub]
  simp [Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem sin_odd_pi_plus (k : ℕ) :
    Real.sin (((2 * (k : ℝ) + 1) * Real.pi) * 1) = 0 := by
  rw [show ((2 * (k : ℝ) + 1) * Real.pi) * 1 = ((2 * k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi]

theorem sin_odd_pi_minus (k : ℕ) :
    Real.sin (((2 * (k : ℝ) - 1) * Real.pi) * 1) = 0 := by
  have hA : (2 * (k : ℝ)) * Real.pi = ((2 * k : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [show ((2 * (k : ℝ) - 1) * Real.pi) * 1 = (2 * (k : ℝ)) * Real.pi - Real.pi by ring,
    hA, Real.sin_sub]
  simp only [Real.sin_nat_mul_pi, Real.cos_pi, Real.sin_pi, mul_zero, zero_mul, sub_zero]

theorem cos_odd_half_plus (k : ℕ) :
    Real.cos (((2 * (k : ℝ) + 1) * Real.pi) * (1 / 2)) = 0 := by
  rw [show ((2 * (k : ℝ) + 1) * Real.pi) * (1 / 2) = (k : ℝ) * Real.pi + Real.pi / 2 by ring,
    Real.cos_add]
  simp [Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem cos_odd_half_minus (k : ℕ) :
    Real.cos (((2 * (k : ℝ) - 1) * Real.pi) * (1 / 2)) = 0 := by
  rw [show ((2 * (k : ℝ) - 1) * Real.pi) * (1 / 2) = (k : ℝ) * Real.pi - Real.pi / 2 by ring,
    Real.cos_sub]
  simp [Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem cos_odd_pi_plus (k : ℕ) :
    Real.cos (((2 * (k : ℝ) + 1) * Real.pi) * 1) = -1 := by
  rw [show ((2 * (k : ℝ) + 1) * Real.pi) * 1 = ((2 * k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.cos_nat_mul_pi]
  simp [pow_succ, pow_mul]

theorem cos_odd_pi_minus (k : ℕ) :
    Real.cos (((2 * (k : ℝ) - 1) * Real.pi) * 1) = -1 := by
  have hA : (2 * (k : ℝ)) * Real.pi = ((2 * k : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [show ((2 * (k : ℝ) - 1) * Real.pi) * 1 = (2 * (k : ℝ)) * Real.pi - Real.pi by ring,
    hA, Real.cos_sub]
  simp only [Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, Real.cos_pi, Real.sin_pi, mul_zero,
    add_zero]
  rw [pow_mul]
  norm_num

theorem ig_half_cos (a c lo hi : ℝ) :
    IntervalIntegrable (fun x => a * Real.cos (c * x)) MeasureTheory.volume lo hi :=
  (continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable lo hi

theorem ig_half_sin (a c lo hi : ℝ) :
    IntervalIntegrable (fun x => a * Real.sin (c * x)) MeasureTheory.volume lo hi :=
  (continuous_const.mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable lo hi

/-- The cosine coefficients of `|cos πx|`. -/
theorem integral_abs_cos_mul_cos (k : ℕ) (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..(1 : ℝ), |Real.cos (Real.pi * x)| * Real.cos (2 * Real.pi * (k : ℝ) * x)
      = 2 / Real.pi * (-1 : ℝ) ^ (k + 1) / (4 * (k : ℝ) ^ 2 - 1) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc1 : ((2 * (k : ℝ) + 1) * Real.pi) ≠ 0 := by
    apply mul_ne_zero _ Real.pi_ne_zero
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hc2 : ((2 * (k : ℝ) - 1) * Real.pi) ≠ 0 := by
    apply mul_ne_zero _ Real.pi_ne_zero
    linarith
  have hc1' : (2 * (k : ℝ) + 1) ≠ 0 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hc2' : (2 * (k : ℝ) - 1) ≠ 0 := by linarith
  have hI : ∀ a b : ℝ, IntervalIntegrable
      (fun x => |Real.cos (Real.pi * x)| * Real.cos (2 * Real.pi * (k : ℝ) * x))
      MeasureTheory.volume a b := by
    intro a b
    apply Continuous.intervalIntegrable
    exact (continuous_abs.comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      (Real.continuous_cos.comp ((continuous_const.mul continuous_const).mul continuous_id))
  have hptL : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
      |Real.cos (Real.pi * x)| * Real.cos (2 * Real.pi * (k : ℝ) * x)
        = (1 / 2) * Real.cos (((2 * (k : ℝ) + 1) * Real.pi) * x)
          + (1 / 2) * Real.cos (((2 * (k : ℝ) - 1) * Real.pi) * x) := by
    intro x hx
    rw [abs_cos_of_mem_left hx, cos_mul_cos,
      show Real.pi * x + 2 * Real.pi * (k : ℝ) * x = ((2 * (k : ℝ) + 1) * Real.pi) * x by ring,
      show Real.pi * x - 2 * Real.pi * (k : ℝ) * x = -(((2 * (k : ℝ) - 1) * Real.pi) * x) by ring,
      Real.cos_neg]
    ring
  have hptR : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
      |Real.cos (Real.pi * x)| * Real.cos (2 * Real.pi * (k : ℝ) * x)
        = (-(1 / 2) : ℝ) * Real.cos (((2 * (k : ℝ) + 1) * Real.pi) * x)
          + (-(1 / 2) : ℝ) * Real.cos (((2 * (k : ℝ) - 1) * Real.pi) * x) := by
    intro x hx
    have hneg : (-Real.cos (Real.pi * x)) * Real.cos (2 * Real.pi * (k : ℝ) * x)
        = -(Real.cos (Real.pi * x) * Real.cos (2 * Real.pi * (k : ℝ) * x)) := by ring
    rw [abs_cos_of_mem_right hx, hneg, cos_mul_cos,
      show Real.pi * x + 2 * Real.pi * (k : ℝ) * x = ((2 * (k : ℝ) + 1) * Real.pi) * x by ring,
      show Real.pi * x - 2 * Real.pi * (k : ℝ) * x = -(((2 * (k : ℝ) - 1) * Real.pi) * x) by ring,
      Real.cos_neg]
    ring
  have hL : ∫ x in (0 : ℝ)..(1 / 2),
        |Real.cos (Real.pi * x)| * Real.cos (2 * Real.pi * (k : ℝ) * x)
      = (1 / 2) * (((-1 : ℝ) ^ k) / ((2 * (k : ℝ) + 1) * Real.pi))
        + (1 / 2) * ((-((-1 : ℝ) ^ k)) / ((2 * (k : ℝ) - 1) * Real.pi)) := by
    rw [intervalIntegral.integral_congr hptL,
      intervalIntegral.integral_add (ig_half_cos _ _ _ _) (ig_half_cos _ _ _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_mul _ _ _ hc1, integral_cos_mul _ _ _ hc2,
      sin_odd_half_plus, sin_odd_half_minus]
    simp only [mul_zero, Real.sin_zero, sub_zero]
  have hR : ∫ x in (1 / 2 : ℝ)..(1 : ℝ),
        |Real.cos (Real.pi * x)| * Real.cos (2 * Real.pi * (k : ℝ) * x)
      = (1 / 2) * (((-1 : ℝ) ^ k) / ((2 * (k : ℝ) + 1) * Real.pi))
        + (1 / 2) * ((-((-1 : ℝ) ^ k)) / ((2 * (k : ℝ) - 1) * Real.pi)) := by
    rw [intervalIntegral.integral_congr hptR,
      intervalIntegral.integral_add (ig_half_cos _ _ _ _) (ig_half_cos _ _ _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_mul _ _ _ hc1, integral_cos_mul _ _ _ hc2,
      sin_odd_pi_plus, sin_odd_half_plus, sin_odd_pi_minus, sin_odd_half_minus]
    simp only [zero_sub, neg_neg]
    ring
  have h4 : (4 * (k : ℝ) ^ 2 - 1) ≠ 0 := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [hkR, sq_nonneg ((k : ℝ) - 1)]
    linarith
  have hfactor : (4 * (k : ℝ) ^ 2 - 1) = (2 * (k : ℝ) + 1) * (2 * (k : ℝ) - 1) := by ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (1 / 2)) (hI (1 / 2) 1), hL, hR,
    pow_succ, hfactor]
  field_simp [Real.pi_ne_zero, hc1, hc2, hc1', hc2'] <;> ring

/-- The sine coefficients of `|cos πx|` vanish. -/
theorem integral_abs_cos_mul_sin (k : ℕ) (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..(1 : ℝ), |Real.cos (Real.pi * x)| * Real.sin (2 * Real.pi * (k : ℝ) * x)
      = 0 := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc1 : ((2 * (k : ℝ) + 1) * Real.pi) ≠ 0 := by
    apply mul_ne_zero _ Real.pi_ne_zero
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hc2 : ((2 * (k : ℝ) - 1) * Real.pi) ≠ 0 := by
    apply mul_ne_zero _ Real.pi_ne_zero
    linarith
  have hI : ∀ a b : ℝ, IntervalIntegrable
      (fun x => |Real.cos (Real.pi * x)| * Real.sin (2 * Real.pi * (k : ℝ) * x))
      MeasureTheory.volume a b := by
    intro a b
    apply Continuous.intervalIntegrable
    exact (continuous_abs.comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      (Real.continuous_sin.comp ((continuous_const.mul continuous_const).mul continuous_id))
  have hptL : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
      |Real.cos (Real.pi * x)| * Real.sin (2 * Real.pi * (k : ℝ) * x)
        = (1 / 2) * Real.sin (((2 * (k : ℝ) + 1) * Real.pi) * x)
          + (1 / 2) * Real.sin (((2 * (k : ℝ) - 1) * Real.pi) * x) := by
    intro x hx
    rw [abs_cos_of_mem_left hx, sin_mul_cos,
      show 2 * Real.pi * (k : ℝ) * x + Real.pi * x = ((2 * (k : ℝ) + 1) * Real.pi) * x by ring,
      show 2 * Real.pi * (k : ℝ) * x - Real.pi * x = ((2 * (k : ℝ) - 1) * Real.pi) * x by ring]
    ring
  have hptR : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
      |Real.cos (Real.pi * x)| * Real.sin (2 * Real.pi * (k : ℝ) * x)
        = (-(1 / 2) : ℝ) * Real.sin (((2 * (k : ℝ) + 1) * Real.pi) * x)
          + (-(1 / 2) : ℝ) * Real.sin (((2 * (k : ℝ) - 1) * Real.pi) * x) := by
    intro x hx
    have hneg : (-Real.cos (Real.pi * x)) * Real.sin (2 * Real.pi * (k : ℝ) * x)
        = -(Real.cos (Real.pi * x) * Real.sin (2 * Real.pi * (k : ℝ) * x)) := by ring
    rw [abs_cos_of_mem_right hx, hneg, sin_mul_cos,
      show 2 * Real.pi * (k : ℝ) * x + Real.pi * x = ((2 * (k : ℝ) + 1) * Real.pi) * x by ring,
      show 2 * Real.pi * (k : ℝ) * x - Real.pi * x = ((2 * (k : ℝ) - 1) * Real.pi) * x by ring]
    ring
  have hL : ∫ x in (0 : ℝ)..(1 / 2),
        |Real.cos (Real.pi * x)| * Real.sin (2 * Real.pi * (k : ℝ) * x)
      = (1 / 2) * (1 / ((2 * (k : ℝ) + 1) * Real.pi))
        + (1 / 2) * (1 / ((2 * (k : ℝ) - 1) * Real.pi)) := by
    rw [intervalIntegral.integral_congr hptL,
      intervalIntegral.integral_add (ig_half_sin _ _ _ _) (ig_half_sin _ _ _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_mul _ _ _ hc1, integral_sin_mul _ _ _ hc2,
      cos_odd_half_plus, cos_odd_half_minus]
    simp only [mul_zero, Real.cos_zero, sub_zero]
  have hR : ∫ x in (1 / 2 : ℝ)..(1 : ℝ),
        |Real.cos (Real.pi * x)| * Real.sin (2 * Real.pi * (k : ℝ) * x)
      = (-(1 / 2) : ℝ) * (1 / ((2 * (k : ℝ) + 1) * Real.pi))
        + (-(1 / 2) : ℝ) * (1 / ((2 * (k : ℝ) - 1) * Real.pi)) := by
    rw [intervalIntegral.integral_congr hptR,
      intervalIntegral.integral_add (ig_half_sin _ _ _ _) (ig_half_sin _ _ _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_mul _ _ _ hc1, integral_sin_mul _ _ _ hc2,
      cos_odd_half_plus, cos_odd_pi_plus, cos_odd_half_minus, cos_odd_pi_minus]
    simp only [zero_sub, neg_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (1 / 2)) (hI (1 / 2) 1), hL, hR]
  ring

/-- For every `k : ℤ`, the `|k|`-th cosine coefficient divided by the constant
coefficient is `CosInterpolation.ratio k`. -/
theorem cosCoeff_div_ratio (z : ℤ) :
    (∫ x in (0 : ℝ)..(1 : ℝ), |Real.cos (Real.pi * x)|
        * Real.cos (2 * Real.pi * (z.natAbs : ℝ) * x))
      / (∫ x in (0 : ℝ)..(1 : ℝ), |Real.cos (Real.pi * x)|)
      = CollatzConjecture.CosInterpolation.ratio z := by
  rcases eq_or_ne z.natAbs 0 with hz | hz
  · have hz0 : z = 0 := Int.natAbs_eq_zero.mp hz
    subst hz0
    simp only [hz, Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
    rw [integral_abs_cos]
    have h1 : (2 : ℝ) / Real.pi ≠ 0 := div_ne_zero two_ne_zero Real.pi_ne_zero
    simp [CollatzConjecture.CosInterpolation.ratio, h1]
  · have hk : 1 ≤ z.natAbs := by omega
    rw [integral_abs_cos, integral_abs_cos_mul_cos z.natAbs hk]
    have hsq : (4 * (z : ℝ) ^ 2 - 1) = 4 * (z.natAbs : ℝ) ^ 2 - 1 := by
      have h : ((z.natAbs : ℤ)) ^ 2 = z ^ 2 := Int.natAbs_sq z
      have h2 : (((z.natAbs : ℤ)) : ℝ) ^ 2 = (z : ℝ) ^ 2 := by exact_mod_cast h
      rw [Int.cast_natCast] at h2
      linarith [h2]
    have h4 : (4 * (z.natAbs : ℝ) ^ 2 - 1) ≠ 0 := by
      have hkR : (1 : ℝ) ≤ (z.natAbs : ℝ) := by exact_mod_cast hk
      have h1 : (1 : ℝ) ≤ (z.natAbs : ℝ) ^ 2 := by
        nlinarith [hkR, sq_nonneg ((z.natAbs : ℝ) - 1)]
      linarith
    unfold CollatzConjecture.CosInterpolation.ratio
    rw [hsq]
    field_simp [Real.pi_ne_zero, h4] <;> ring

end CollatzConjecture.CosFourierCoefficients
