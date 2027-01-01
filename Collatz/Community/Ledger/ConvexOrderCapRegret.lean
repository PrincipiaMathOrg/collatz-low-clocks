import Mathlib

/-!
# Convex-order cap regret, common threshold, Jensen coefficient, envelope

Abstract reals only; no census identification.  Cap laws on `[m-s, m+s]`
(mean `m`, half-width `s > 0`): triangular, uniform, two-point.
`R_law x = E[(x-c)+]` is given by its closed form.  The gain is
`g x = E(a0,b0) - E(a0,b0-x)` with `E(a,b) = (10+10a)/(1-b)`, written
with `K = 10+10a0` and `D = 1-b0` as `g x = K/D - K/(D+x)`, so
`g'(x) = K/(D+x)^2` and `g''(x) = -2K/(D+x)^3`.

Proved: (1) `R_tri ≤ R_unif ≤ R_2pt` pointwise and the three variances
`s^2/6, s^2/3, s^2` (integral forms); (2) at `w = 2 g'(m)`, `x = m`
maximises `g - w R` for all three laws; (3) the uniform Jensen gap is
sandwiched by the quadratic coefficient `-g''(m)/24` (NOT `/2`) times
`h^2`, `h = 2s`, with the exact endpoint denominators; (4) the
measurement envelope in algebraic sandwich form plus the exact
`h`-derivative of the uniform regret, `-V'(h) = w y (h-y)/(2 h^2)` at
an interior optimiser.  Persistence/instantiation are NOT established.
-/

namespace CollatzConjecture.ConvexOrderCapRegret

open intervalIntegral

/-- Triangular-law regret `E[(x-c)+]`, closed form. -/
noncomputable def Rtri (m s x : ℝ) : ℝ :=
  if x ≤ m - s then 0
  else if x ≤ m then (x - (m - s)) ^ 3 / (6 * s ^ 2)
  else if x ≤ m + s then (x - m) + (m + s - x) ^ 3 / (6 * s ^ 2)
  else x - m

/-- Uniform-law regret `E[(x-c)+]`, closed form. -/
noncomputable def Runif (m s x : ℝ) : ℝ :=
  if x ≤ m - s then 0
  else if x ≤ m + s then (x - (m - s)) ^ 2 / (4 * s)
  else x - m

/-- Two-point-law regret `E[(x-c)+]`, closed form. -/
noncomputable def R2pt (m s x : ℝ) : ℝ :=
  if x ≤ m - s then 0
  else if x ≤ m + s then (x - (m - s)) / 2
  else x - m

/-- Gain `g x = K/D - K/(D+x)` with `K = 10 + 10 a0`, `D = 1 - b0`. -/
noncomputable def gfun (K D x : ℝ) : ℝ := K / D - K / (D + x)

/-- `g'(x) = K/(D+x)^2`. -/
noncomputable def gprime (K D x : ℝ) : ℝ := K / (D + x) ^ 2

/-- `g''(x) = -2K/(D+x)^3`. -/
noncomputable def gsecond (K D x : ℝ) : ℝ := -2 * K / (D + x) ^ 3

/-- (1a) Convex order, left half and outside: `R_tri ≤ R_unif`. -/
theorem Rtri_le_Runif {m s : ℝ} (hs : 0 < s) (x : ℝ) :
    Rtri m s x ≤ Runif m s x := by
  unfold Rtri Runif
  by_cases h1 : x ≤ m - s
  · simp [h1]
  by_cases h2 : x ≤ m
  · have hx2 : x ≤ m + s := by linarith
    simp only [h1, h2, hx2, ↓reduceIte]
    rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hu : 0 ≤ x - (m - s) := by linarith
    nlinarith [mul_nonneg hu (sq_nonneg (x - (m - s))),
      mul_nonneg hs.le (sq_nonneg (x - (m - s)))]
  by_cases h3 : x ≤ m + s
  · simp only [h1, h2, h3, ↓reduceIte]
    have hv : 0 ≤ x - m := by linarith
    have ht : 0 ≤ m + s - x := by linarith
    have heq : (x - m) + (m + s - x) ^ 3 / (6 * s ^ 2)
        = (6 * s ^ 2 * (x - m) + (m + s - x) ^ 3) / (6 * s ^ 2) := by
      field_simp <;> ring
    rw [heq, div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hprod := mul_nonneg (mul_nonneg hs.le (sq_nonneg (s - (x - m))))
      (show (0:ℝ) ≤ s + 2 * (x - m) by linarith)
    nlinarith [hprod]
  · simp only [h1, h2, h3, ↓reduceIte]
    linarith

/-- (1b) Convex order: `R_unif ≤ R_2pt`. -/
theorem Runif_le_R2pt {m s : ℝ} (hs : 0 < s) (x : ℝ) :
    Runif m s x ≤ R2pt m s x := by
  unfold Runif R2pt
  by_cases h1 : x ≤ m - s
  · simp [h1]
  by_cases h3 : x ≤ m + s
  · simp only [h1, h3, ↓reduceIte]
    rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hu : 0 ≤ x - (m - s) := by linarith
    have hv : x - (m - s) ≤ 2 * s := by linarith
    nlinarith [mul_nonneg hu (show (0:ℝ) ≤ 2 * s - (x - (m - s)) by linarith)]
  · simp only [h1, h3, ↓reduceIte]
    linarith

/-- Values at the mean: `s/6, s/4, s/2`. -/
theorem R_at_m {m s : ℝ} (hs : 0 < s) :
    Rtri m s m = s / 6 ∧ Runif m s m = s / 4 ∧ R2pt m s m = s / 2 := by
  unfold Rtri Runif R2pt
  have h1 : ¬ m ≤ m - s := by linarith
  have h2 : m ≤ m := le_refl m
  have h3 : m ≤ m + s := by linarith
  simp only [h1, h2, h3, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Slope bound left of the mean, triangular law:
`R(m) - R(x) ≤ (m - x)/2` for `x ≤ m` (CDF `≤ 1/2` there). -/
theorem Rtri_slope_left {m s : ℝ} (hs : 0 < s) {x : ℝ} (hx : x ≤ m) :
    Rtri m s m - Rtri m s x ≤ (m - x) / 2 := by
  rw [(R_at_m hs).1]
  unfold Rtri
  by_cases h1 : x ≤ m - s
  · simp only [h1, ↓reduceIte]
    linarith
  · simp only [h1, hx, ↓reduceIte]
    have hu : 0 ≤ x - (m - s) := by linarith
    have hus : x - (m - s) ≤ s := by linarith
    have heq : s / 6 - (x - (m - s)) ^ 3 / (6 * s ^ 2)
        = (s ^ 3 - (x - (m - s)) ^ 3) / (6 * s ^ 2) := by
      field_simp <;> ring
    rw [heq, div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hu (sq_nonneg (s - (x - (m - s)))),
      sq_nonneg (x - (m - s)), mul_pos hs hs,
      mul_nonneg (show (0:ℝ) ≤ s - (x - (m - s)) by linarith)
        (sq_nonneg (x - (m - s)))]

/-- Slope bound right of the mean, triangular law:
`(x - m)/2 ≤ R(x) - R(m)` for `m ≤ x` (CDF `≥ 1/2` there). -/
theorem Rtri_slope_right {m s : ℝ} (hs : 0 < s) {x : ℝ} (hx : m ≤ x) :
    (x - m) / 2 ≤ Rtri m s x - Rtri m s m := by
  rw [(R_at_m hs).1]
  unfold Rtri
  by_cases h1 : x ≤ m - s
  · simp only [h1, ↓reduceIte]
    linarith
  by_cases h2 : x ≤ m
  · have hxm : x = m := by linarith
    simp only [h1, h2, ↓reduceIte]
    rw [hxm]
    have heq : (m - (m - s)) ^ 3 / (6 * s ^ 2) = s / 6 := by
      field_simp <;> ring
    rw [heq]
    linarith
  by_cases h3 : x ≤ m + s
  · simp only [h1, h2, h3, ↓reduceIte]
    have ht : 0 ≤ m + s - x := by linarith
    have hts : m + s - x ≤ s := by linarith
    have heq : (x - m) + (m + s - x) ^ 3 / (6 * s ^ 2) - s / 6
        = (6 * s ^ 2 * (x - m) + (m + s - x) ^ 3 - s ^ 3) / (6 * s ^ 2) := by
      field_simp <;> ring
    rw [heq, div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg ht (sq_nonneg (s - (m + s - x))),
      sq_nonneg (m + s - x), mul_pos hs hs]
  · simp only [h1, h2, h3, ↓reduceIte]
    linarith

/-- Slope bound left of the mean, uniform law. -/
theorem Runif_slope_left {m s : ℝ} (hs : 0 < s) {x : ℝ} (hx : x ≤ m) :
    Runif m s m - Runif m s x ≤ (m - x) / 2 := by
  rw [(R_at_m hs).2.1]
  unfold Runif
  by_cases h1 : x ≤ m - s
  · simp only [h1, ↓reduceIte]
    linarith
  · have hx3 : x ≤ m + s := by linarith
    simp only [h1, hx3, ↓reduceIte]
    have hu : 0 ≤ x - (m - s) := by linarith
    have hus : x - (m - s) ≤ s := by linarith
    have heq : s / 4 - (x - (m - s)) ^ 2 / (4 * s)
        = (s ^ 2 - (x - (m - s)) ^ 2) / (4 * s) := by
      field_simp <;> ring
    rw [heq, div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (s - (x - (m - s))), mul_pos hs hs]

/-- Slope bound right of the mean, uniform law. -/
theorem Runif_slope_right {m s : ℝ} (hs : 0 < s) {x : ℝ} (hx : m ≤ x) :
    (x - m) / 2 ≤ Runif m s x - Runif m s m := by
  rw [(R_at_m hs).2.1]
  unfold Runif
  by_cases h1 : x ≤ m - s
  · simp only [h1, ↓reduceIte]
    linarith
  by_cases h3 : x ≤ m + s
  · simp only [h1, h3, ↓reduceIte]
    have hu : s ≤ x - (m - s) := by linarith
    have heq : (x - (m - s)) ^ 2 / (4 * s) - s / 4
        = ((x - (m - s)) ^ 2 - s ^ 2) / (4 * s) := by
      field_simp <;> ring
    rw [heq, div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x - (m - s) - s), mul_pos hs hs]
  · simp only [h1, h3, ↓reduceIte]
    linarith

/-- Slope bound left of the mean, two-point law (slope exactly `1/2`
on `(c1, c2)`). -/
theorem R2pt_slope_left {m s : ℝ} (hs : 0 < s) {x : ℝ} (hx : x ≤ m) :
    R2pt m s m - R2pt m s x ≤ (m - x) / 2 := by
  rw [(R_at_m hs).2.2]
  unfold R2pt
  by_cases h1 : x ≤ m - s
  · simp only [h1, ↓reduceIte]
    linarith
  · have hx3 : x ≤ m + s := by linarith
    simp only [h1, hx3, ↓reduceIte]
    linarith

/-- Slope bound right of the mean, two-point law. -/
theorem R2pt_slope_right {m s : ℝ} (hs : 0 < s) {x : ℝ} (hx : m ≤ x) :
    (x - m) / 2 ≤ R2pt m s x - R2pt m s m := by
  rw [(R_at_m hs).2.2]
  unfold R2pt
  by_cases h1 : x ≤ m - s
  · simp only [h1, ↓reduceIte]
    linarith
  by_cases h3 : x ≤ m + s
  · simp only [h1, h3, ↓reduceIte]
    linarith
  · simp only [h1, h3, ↓reduceIte]
    linarith

/-- Gain difference identity. -/
theorem gfun_sub {K D m x : ℝ} (hD : D ≠ 0) (hDm : D + m ≠ 0)
    (hDx : D + x ≠ 0) :
    gfun K D x - gfun K D m = K * (x - m) / ((D + m) * (D + x)) := by
  unfold gfun
  field_simp <;> ring

/-- (2) Common threshold, generic form: any regret `R` whose slope is
`≤ 1/2` left of `m` and `≥ 1/2` right of `m` (the `F(m) = 1/2`
condition) is maximised at `x = m` when `w = 2 g'(m)`, on the domain
`D + x > 0`. -/
theorem maximiser_at_m {K D m : ℝ} (hK : 0 < K) (hD : 0 < D)
    (hDm : 0 < D + m) (R : ℝ → ℝ)
    (hleft : ∀ x ≤ m, R m - R x ≤ (m - x) / 2)
    (hright : ∀ x, m ≤ x → (x - m) / 2 ≤ R x - R m)
    {x : ℝ} (hDx : 0 < D + x) :
    gfun K D x - (2 * gprime K D m) * R x
      ≤ gfun K D m - (2 * gprime K D m) * R m := by
  have hw : 0 < 2 * gprime K D m := by
    unfold gprime
    positivity
  have hdiff := gfun_sub (K := K) (D := D) (m := m) (x := x)
    hD.ne' hDm.ne' hDx.ne'
  by_cases hx : x ≤ m
  · have h1 : (2 * gprime K D m) * (R m - R x)
        ≤ (2 * gprime K D m) * ((m - x) / 2) :=
      mul_le_mul_of_nonneg_left (hleft x hx) hw.le
    have h2 : (2 * gprime K D m) * ((m - x) / 2)
        = K * (m - x) / (D + m) ^ 2 := by
      unfold gprime
      field_simp <;> ring
    have h3 : K * (m - x) / (D + m) ^ 2
        ≤ K * (m - x) / ((D + m) * (D + x)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have : D + x ≤ D + m := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this hDm.le]
    have h4 : gfun K D m - gfun K D x
        = K * (m - x) / ((D + m) * (D + x)) := by
      have := hdiff
      rw [show K * (x - m) / ((D + m) * (D + x))
          = -(K * (m - x) / ((D + m) * (D + x))) by ring] at this
      linarith
    linarith
  · have hxm : m ≤ x := le_of_not_ge hx
    have h1 : (2 * gprime K D m) * ((x - m) / 2)
        ≤ (2 * gprime K D m) * (R x - R m) :=
      mul_le_mul_of_nonneg_left (hright x hxm) hw.le
    have h2 : (2 * gprime K D m) * ((x - m) / 2)
        = K * (x - m) / (D + m) ^ 2 := by
      unfold gprime
      field_simp <;> ring
    have h3 : K * (x - m) / ((D + m) * (D + x))
        ≤ K * (x - m) / (D + m) ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have : D + m ≤ D + x := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this hDm.le]
    linarith

/-- (2) Common threshold for all three laws at `w = 2 g'(m)`. -/
theorem common_threshold {K D m s : ℝ} (hK : 0 < K) (hD : 0 < D)
    (hDm : 0 < D + m) (hs : 0 < s) {x : ℝ} (hDx : 0 < D + x) :
    gfun K D x - (2 * gprime K D m) * Rtri m s x
        ≤ gfun K D m - (2 * gprime K D m) * Rtri m s m
      ∧ gfun K D x - (2 * gprime K D m) * Runif m s x
        ≤ gfun K D m - (2 * gprime K D m) * Runif m s m
      ∧ gfun K D x - (2 * gprime K D m) * R2pt m s x
        ≤ gfun K D m - (2 * gprime K D m) * R2pt m s m :=
  ⟨maximiser_at_m hK hD hDm _ (fun y hy => Rtri_slope_left hs hy)
      (fun y hy => Rtri_slope_right hs hy) hDx,
    maximiser_at_m hK hD hDm _ (fun y hy => Runif_slope_left hs hy)
      (fun y hy => Runif_slope_right hs hy) hDx,
    maximiser_at_m hK hD hDm _ (fun y hy => R2pt_slope_left hs hy)
      (fun y hy => R2pt_slope_right hs hy) hDx⟩

/-- Uniform variance integral form. -/
noncomputable def varUnif (s : ℝ) : ℝ :=
  (1 / (2 * s)) * ∫ u in (-s)..s, u ^ 2

/-- Triangular variance, split at the mean (pdf `(s-|u|)/s^2`). -/
noncomputable def varTri (s : ℝ) : ℝ :=
  (∫ u in (-s)..0, u ^ 2 * (s + u) / s ^ 2)
    + ∫ u in (0:ℝ)..s, u ^ 2 * (s - u) / s ^ 2

/-- Two-point variance. -/
noncomputable def var2pt (s : ℝ) : ℝ := (s ^ 2 + s ^ 2) / 2

/-- (1c) Variances `s^2/6, s^2/3, s^2`. -/
theorem variances {s : ℝ} (hs : 0 < s) :
    varTri s = s ^ 2 / 6 ∧ varUnif s = s ^ 2 / 3 ∧ var2pt s = s ^ 2 := by
  have hpow2 : ∀ a b : ℝ, ∫ u in a..b, u ^ 2 = (b ^ 3 - a ^ 3) / 3 := by
    intro a b
    rw [integral_pow]
    norm_num
  have hpow3 : ∀ a b : ℝ, ∫ u in a..b, u ^ 3 = (b ^ 4 - a ^ 4) / 4 := by
    intro a b
    rw [integral_pow]
    norm_num
  refine ⟨?_, ?_, by unfold var2pt; ring⟩
  · unfold varTri
    have e1 : (∫ u in (-s)..0, u ^ 2 * (s + u) / s ^ 2)
        = (s * (∫ u in (-s)..0, u ^ 2) + ∫ u in (-s)..0, u ^ 3) / s ^ 2 := by
      have hcong : (∫ u in (-s)..0, u ^ 2 * (s + u) / s ^ 2)
          = ∫ u in (-s)..0, (s * u ^ 2 + u ^ 3) / s ^ 2 := by
        apply integral_congr
        intro u _
        ring
      rw [hcong, integral_div,
        integral_add
          (show IntervalIntegrable (fun u : ℝ => s * u ^ 2)
              MeasureTheory.volume (-s) 0 from
            (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _)
          (show IntervalIntegrable (fun u : ℝ => u ^ 3)
              MeasureTheory.volume (-s) 0 from
            (continuous_pow 3).intervalIntegrable _ _),
        integral_const_mul]
    have e2 : (∫ u in (0:ℝ)..s, u ^ 2 * (s - u) / s ^ 2)
        = (s * (∫ u in (0:ℝ)..s, u ^ 2) - ∫ u in (0:ℝ)..s, u ^ 3) / s ^ 2 := by
      have hcong : (∫ u in (0:ℝ)..s, u ^ 2 * (s - u) / s ^ 2)
          = ∫ u in (0:ℝ)..s, (s * u ^ 2 - u ^ 3) / s ^ 2 := by
        apply integral_congr
        intro u _
        ring
      rw [hcong, integral_div,
        integral_sub
          (show IntervalIntegrable (fun u : ℝ => s * u ^ 2)
              MeasureTheory.volume 0 s from
            (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _)
          (show IntervalIntegrable (fun u : ℝ => u ^ 3)
              MeasureTheory.volume 0 s from
            (continuous_pow 3).intervalIntegrable _ _),
        integral_const_mul]
    rw [e1, e2, hpow2, hpow2, hpow3, hpow3]
    field_simp <;> ring
  · unfold varUnif
    rw [hpow2]
    field_simp <;> ring

/-- Uniform expectation of the gain, centred integral form. -/
noncomputable def EgUnif (K D m s : ℝ) : ℝ :=
  (1 / (2 * s)) * ∫ u in (-s)..s, gfun K D (m + u)

/-- Pointwise Taylor remainder for the gain:
`-(g(m+u) - g(m) - g'(m) u) = K u^2 / ((D+m)^2 (D+m+u))`. -/
theorem taylor_remainder {K D m u : ℝ} (hD : D ≠ 0) (hA : D + m ≠ 0)
    (hAu : D + m + u ≠ 0) :
    -(gfun K D (m + u) - gfun K D m - gprime K D m * u)
      = K * u ^ 2 / ((D + m) ^ 2 * (D + m + u)) := by
  unfold gfun gprime
  have h1 : D + (m + u) = D + m + u := by ring
  rw [h1]
  field_simp <;> ring

/-- (3) Jensen gap sandwich with the quadratic coefficient
`-g''(m)/24` (NOT `/2`): with `h = 2s`,
`K h^2 / (12 (D+m)^2 (D+m+s)) ≤ g(m) - E[g] ≤ K h^2 / (12 (D+m)^2 (D+m-s))`,
and `-g''(m) h^2 / 24 = K h^2 / (12 (D+m)^3)` lies between the bounds.
Requires the whole cap interval inside the gain domain: `0 < D + m - s`. -/
theorem jensen_gap_bounds {K D m s : ℝ} (hK : 0 < K) (hD : 0 < D)
    (hs : 0 < s) (hAms : 0 < D + m - s) :
    K * (2 * s) ^ 2 / (12 * (D + m) ^ 2 * (D + m + s))
        ≤ gfun K D m - EgUnif K D m s
      ∧ gfun K D m - EgUnif K D m s
        ≤ K * (2 * s) ^ 2 / (12 * (D + m) ^ 2 * (D + m - s))
      ∧ K * (2 * s) ^ 2 / (12 * (D + m) ^ 2 * (D + m + s))
        ≤ -gsecond K D m * (2 * s) ^ 2 / 24
      ∧ -gsecond K D m * (2 * s) ^ 2 / 24
        ≤ K * (2 * s) ^ 2 / (12 * (D + m) ^ 2 * (D + m - s)) := by
  have hA : 0 < D + m := by linarith
  have hcoeff : -gsecond K D m * (2 * s) ^ 2 / 24
      = K * (2 * s) ^ 2 / (12 * (D + m) ^ 2 * (D + m)) := by
    unfold gsecond
    field_simp <;> ring
  have hgap : gfun K D m - EgUnif K D m s
      = (1 / (2 * s)) * ∫ u in (-s)..s,
          K * u ^ 2 / ((D + m) ^ 2 * (D + m + u)) := by
    unfold EgUnif
    have hcong : (∫ u in (-s)..s, gfun K D (m + u))
        = ∫ u in (-s)..s, (gfun K D m + gprime K D m * u
            - K * u ^ 2 / ((D + m) ^ 2 * (D + m + u))) := by
      apply integral_congr
      intro u hu
      simp only [Set.mem_uIcc] at hu
      have hAu : D + m + u ≠ 0 := by
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ne_of_gt (by linarith)
        · exact ne_of_gt (by linarith)
      have htr := taylor_remainder (K := K) (D := D) (m := m) (u := u)
        hD.ne' hA.ne' hAu
      linarith
    have hInt3 : IntervalIntegrable
        (fun u => K * u ^ 2 / ((D + m) ^ 2 * (D + m + u)))
        MeasureTheory.volume (-s) s := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div
      · exact continuousOn_const.mul (continuous_pow 2).continuousOn
      · exact continuousOn_const.mul
          (continuousOn_const.add continuousOn_id)
      · intro u hu
        simp only [Set.mem_uIcc] at hu
        have : (0:ℝ) < (D + m) ^ 2 * (D + m + u) := by
          apply mul_pos (by positivity)
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        exact ne_of_gt this
    have hsplit : (∫ u in (-s)..s, (gfun K D m + gprime K D m * u
            - K * u ^ 2 / ((D + m) ^ 2 * (D + m + u))))
        = (∫ u in (-s)..s, (gfun K D m + gprime K D m * u))
          - ∫ u in (-s)..s, K * u ^ 2 / ((D + m) ^ 2 * (D + m + u)) :=
      integral_sub (show IntervalIntegrable
          (fun u : ℝ => gfun K D m + gprime K D m * u)
          MeasureTheory.volume (-s) s from
        (continuous_const.add
          (continuous_const.mul continuous_id)).intervalIntegrable _ _) hInt3
    have hlin : (∫ u in (-s)..s, (gfun K D m + gprime K D m * u))
        = 2 * s * gfun K D m := by
      rw [integral_add
          (show IntervalIntegrable (fun _ : ℝ => gfun K D m)
              MeasureTheory.volume (-s) s from
            continuous_const.intervalIntegrable _ _)
          (show IntervalIntegrable (fun u : ℝ => gprime K D m * u)
              MeasureTheory.volume (-s) s from
            (continuous_const.mul continuous_id).intervalIntegrable _ _),
        integral_const, integral_const_mul, integral_id]
      simp only [smul_eq_mul]
      ring
    rw [hcong, hsplit, hlin]
    field_simp <;> ring
  have hIntSq : IntervalIntegrable (fun u : ℝ => u ^ 2)
      MeasureTheory.volume (-s) s :=
    (continuous_pow 2).intervalIntegrable _ _
  have hIntRem : IntervalIntegrable
      (fun u => K * u ^ 2 / ((D + m) ^ 2 * (D + m + u)))
      MeasureTheory.volume (-s) s := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · exact continuousOn_const.mul (continuous_pow 2).continuousOn
    · exact continuousOn_const.mul
        (continuousOn_const.add continuousOn_id)
    · intro u hu
      simp only [Set.mem_uIcc] at hu
      have : (0:ℝ) < (D + m) ^ 2 * (D + m + u) := by
        apply mul_pos (by positivity)
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      exact ne_of_gt this
  have hsq : ∫ u in (-s)..s, u ^ 2 = 2 * s ^ 3 / 3 := by
    rw [integral_pow]
    norm_num
    ring
  have hlower : (∫ u in (-s)..s,
        (K / ((D + m) ^ 2 * (D + m + s))) * u ^ 2)
      ≤ ∫ u in (-s)..s, K * u ^ 2 / ((D + m) ^ 2 * (D + m + u)) := by
    apply integral_mono_on (by linarith)
      (hIntSq.const_mul _) hIntRem
    intro u hu
    simp only [Set.mem_Icc] at hu
    have hAu : 0 < D + m + u := by linarith [hu.1]
    have hAps : 0 < D + m + s := by linarith
    have h1 : K / ((D + m) ^ 2 * (D + m + s))
        ≤ K / ((D + m) ^ 2 * (D + m + u)) := by
      apply div_le_div_of_nonneg_left hK.le (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [hu.2]
    have h2 : K * u ^ 2 / ((D + m) ^ 2 * (D + m + u))
        = (K / ((D + m) ^ 2 * (D + m + u))) * u ^ 2 := by
      field_simp <;> ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg u)
  have hupper : (∫ u in (-s)..s,
        K * u ^ 2 / ((D + m) ^ 2 * (D + m + u)))
      ≤ ∫ u in (-s)..s, (K / ((D + m) ^ 2 * (D + m - s))) * u ^ 2 := by
    apply integral_mono_on (by linarith) hIntRem (hIntSq.const_mul _)
    intro u hu
    simp only [Set.mem_Icc] at hu
    have hAu : 0 < D + m + u := by linarith [hu.1]
    have h1 : K / ((D + m) ^ 2 * (D + m + u))
        ≤ K / ((D + m) ^ 2 * (D + m - s)) := by
      apply div_le_div_of_nonneg_left hK.le (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [hu.1]
    have h2 : K * u ^ 2 / ((D + m) ^ 2 * (D + m + u))
        = (K / ((D + m) ^ 2 * (D + m + u))) * u ^ 2 := by
      field_simp <;> ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg u)
  rw [integral_const_mul, hsq] at hlower hupper
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hgap]
    have := mul_le_mul_of_nonneg_left hlower
      (show (0:ℝ) ≤ 1 / (2 * s) by positivity)
    refine le_trans ?_ this
    apply le_of_eq
    field_simp <;> ring
  · rw [hgap]
    have := mul_le_mul_of_nonneg_left hupper
      (show (0:ℝ) ≤ 1 / (2 * s) by positivity)
    refine le_trans this ?_
    apply le_of_eq
    field_simp <;> ring
  · rw [hcoeff]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have h1 : (12:ℝ) * (D + m) ^ 2 * (D + m)
        ≤ 12 * (D + m) ^ 2 * (D + m + s) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    linarith
  · rw [hcoeff]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have h1 : (12:ℝ) * (D + m) ^ 2 * (D + m - s)
        ≤ 12 * (D + m) ^ 2 * (D + m) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    linarith

/-- Uniform regret at width `h`, interior form (`y = x - m + h/2`). -/
noncomputable def RunifH (m h x : ℝ) : ℝ := (x - m + h / 2) ^ 2 / (2 * h)

/-- (4a) Exact width derivative of the uniform regret:
`∂R_h/∂h = y (h - y) / (2 h^2)` with `y = x - m + h/2`, so at an
interior optimiser `-V'(h) = w y (h-y)/(2 h^2)`. -/
theorem RunifH_hasDerivAt {m h x : ℝ} (hh : h ≠ 0) :
    HasDerivAt (fun h' => RunifH m h' x)
      ((x - m + h / 2) * (h - (x - m + h / 2)) / (2 * h ^ 2)) h := by
  unfold RunifH
  have hnum : HasDerivAt (fun h' : ℝ => (x - m + h' / 2) ^ 2)
      (2 * (x - m + h / 2) * (1 / 2)) h := by
    have h1 : HasDerivAt (fun h' : ℝ => h' / 2) (1 / 2) h := by
      simpa using (hasDerivAt_id h).div_const 2
    have hbase : HasDerivAt (fun h' : ℝ => x - m + h' / 2) (1 / 2) h := by
      simpa using h1.const_add (x - m)
    have hpow := hbase.pow 2
    simpa [Pi.pow_def] using hpow
  have hden : HasDerivAt (fun h' : ℝ => 2 * h') 2 h := by
    simpa using (hasDerivAt_id h).const_mul 2
  have hdiv := hnum.div hden (by simp [hh])
  convert hdiv using 1
  field_simp <;> ring

/-- (4b) Measurement envelope, algebraic sandwich form: if `xh`, `xh'`
optimise `g - w R_h`, `g - w R_h'` over all `x`, then the value drop
`V(h) - V(h')` is sandwiched by `w` times the regret increase at the
two optimisers.  Combined with `RunifH_hasDerivAt` this gives
`-V'(h) = w y (h-y)/(2 h^2)` in the interior regime. -/
theorem envelope_sandwich {K D m w h h' xh xh' : ℝ}
    (hopt : ∀ x, gfun K D x - w * RunifH m h x
      ≤ gfun K D xh - w * RunifH m h xh)
    (hopt' : ∀ x, gfun K D x - w * RunifH m h' x
      ≤ gfun K D xh' - w * RunifH m h' xh') :
    w * (RunifH m h' xh' - RunifH m h xh')
        ≤ (gfun K D xh - w * RunifH m h xh)
          - (gfun K D xh' - w * RunifH m h' xh')
      ∧ (gfun K D xh - w * RunifH m h xh)
          - (gfun K D xh' - w * RunifH m h' xh')
        ≤ w * (RunifH m h' xh - RunifH m h xh) := by
  have h1 := hopt xh'
  have h2 := hopt' xh
  constructor <;> linarith

/-- Numeric instance: `a0 = 0.637784`, `b0 = 0.288366`, `m = 0.055`
gives common threshold `w = 2 g'(m) = 55.732749…` (within `10^-6`). -/
theorem numeric_threshold :
    |2 * gprime (10 + 10 * (637784 / 1000000)) (1 - 288366 / 1000000)
        (55 / 1000) - 55732749 / 1000000| < 1 / 1000000 := by
  unfold gprime
  norm_num

end CollatzConjecture.ConvexOrderCapRegret
