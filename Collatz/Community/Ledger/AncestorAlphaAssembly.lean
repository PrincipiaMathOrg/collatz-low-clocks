import Mathlib

/- Ancestor alpha assembly (lean-9241b19a9370, source n-042173e310 sec.2).
Abstract explicit-hypothesis interface only: no M_R values, no geometric
theta, no V-sandwich, no cycle/predecessor enumeration, and no alpha bound
at s~105 is proved here. Corrected Occ constant K_corr = 61.59
(n-ca50112dd4); alpha thresholds 0.00162 (Occ < 0.1) and 0.00811
(Occ < 0.5; integrator clarification: 0.00812 does NOT suffice, since
0.0002 + 61.59 * 0.00812 = 0.5003108). -/

namespace AncestorAlphaAssembly

/-- Core assembly: `alpha <= occ / theta` (entry subset + one-step
geometric ratio) and `occ <= M / theta ^ R` (per-word ancestor bounds
summed) give `alpha <= M / theta ^ (R + 1)`. -/
theorem alpha_le_div_pow_succ {alpha occ M theta : ℝ} {R : ℕ}
    (htheta : 0 < theta)
    (halpha : alpha <= occ / theta)
    (hocc : occ <= M / theta ^ R) :
    alpha <= M / theta ^ (R + 1) := by
  have h1 : occ / theta <= (M / theta ^ R) / theta := by
    have h := mul_le_mul_of_nonneg_right hocc (inv_nonneg.mpr htheta.le)
    simpa [div_eq_mul_inv] using h
  have h2 : (M / theta ^ R) / theta = M / theta ^ (R + 1) := by
    rw [pow_succ, div_div]
  exact le_trans halpha (h2 ▸ h1)

/-- Inverse-power form of the assembly: `alpha <= (theta ^ (R+1))⁻¹ * M`,
the `theta^{-(R+1)} M_R` shape quoted in n-042173e310. -/
theorem alpha_le_inv_pow_mul {alpha occ M theta : ℝ} {R : ℕ}
    (htheta : 0 < theta)
    (halpha : alpha <= occ / theta)
    (hocc : occ <= M / theta ^ R) :
    alpha <= (theta ^ (R + 1))⁻¹ * M := by
  have h := alpha_le_div_pow_succ htheta halpha hocc
  rwa [div_eq_inv_mul] at h

/-- Consumer form: if the ancestor mass already beats the geometric
factor, `M <= K * theta ^ (R + 1)`, then `alpha <= K`. This is the form a
future averaged `h_R` bound would feed; no such bound is proved here. -/
theorem alpha_le_of_M_le {alpha occ M K theta : ℝ} {R : ℕ}
    (htheta : 0 < theta)
    (halpha : alpha <= occ / theta)
    (hocc : occ <= M / theta ^ R)
    (hM : M <= K * theta ^ (R + 1)) :
    alpha <= K := by
  have hpow : (0 : ℝ) < theta ^ (R + 1) := pow_pos htheta (R + 1)
  have h := alpha_le_div_pow_succ htheta halpha hocc
  have h2 : M / theta ^ (R + 1) <= K := by
    rw [div_le_iff₀ hpow]
    linarith [hM]
  exact le_trans h h2

/-- The V-ratio factor `f(B) = 1 + max(B - R*p + p, 0) / c` from
WeightedWordShadow.v_sandwich_ratio_le (n-e8cc2f7755), as a function of
the word statistic `B`. -/
noncomputable def vFactor (R p c B : ℝ) : ℝ :=
  1 + max (B - R * p + p) 0 / c

theorem vFactor_nonneg {R p c B : ℝ} (hc : 0 < c) :
    0 <= vFactor R p c B := by
  unfold vFactor
  have h : 0 <= max (B - R * p + p) 0 / c :=
    div_nonneg (le_max_right _ _) hc.le
  linarith

theorem vFactor_mono {R p c B₁ B₂ : ℝ} (hc : 0 < c) (hB : B₁ <= B₂) :
    vFactor R p c B₁ <= vFactor R p c B₂ := by
  unfold vFactor
  have h : max (B₁ - R * p + p) 0 <= max (B₂ - R * p + p) 0 :=
    max_le_max (by linarith) le_rfl
  have h2 : max (B₁ - R * p + p) 0 / c <= max (B₂ - R * p + p) 0 / c := by
    have h3 := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hc.le)
    simpa [div_eq_mul_inv] using h3
  linarith

/-- Secant majorant: the convex piecewise-linear `vFactor` on `[0, R]`
lies below its secant line, `f(B) <= f(0) + B * (f(R) - f(0)) / R`.
This is the majorant used for the secant `M_R` upper bounds in
n-042173e310 sec.2; it bounds the factor, not `M_R` itself. -/
theorem vFactor_le_secant {R p c B : ℝ}
    (hR : 0 < R) (hc : 0 < c) (hB0 : 0 <= B) (hBR : B <= R) :
    vFactor R p c B <=
      vFactor R p c 0 + B * (vFactor R p c R - vFactor R p c 0) / R := by
  set a : ℝ := -R * p + p with ha
  have hf : ∀ x : ℝ, vFactor R p c x = 1 + max (x + a) 0 / c := by
    intro x
    have hx : x - R * p + p = x + a := by ring
    unfold vFactor
    rw [hx]
  rw [hf B, hf 0, hf R]
  by_cases hBa : B + a <= 0
  · -- f(B) = 1 <= f(0) <= secant value, since f(R) >= f(0).
    have hmaxB : max (B + a) 0 = 0 := max_eq_right hBa
    have hmono : max (0 + a) 0 <= max (R + a) 0 :=
      max_le_max (by linarith) le_rfl
    have hslope : 0 <= B * ((1 + max (R + a) 0 / c) - (1 + max (0 + a) 0 / c)) / R := by
      apply div_nonneg _ hR.le
      apply mul_nonneg hB0
      have h2 : max (0 + a) 0 / c <= max (R + a) 0 / c := by
        have h3 := mul_le_mul_of_nonneg_right hmono (inv_nonneg.mpr hc.le)
        simpa [div_eq_mul_inv] using h3
      linarith
    rw [hmaxB]
    simp only [zero_div, add_zero]
    have hf0 : (1 : ℝ) <= 1 + max (0 + a) 0 / c := by
      have h : 0 <= max (0 + a) 0 / c := div_nonneg (le_max_right _ _) hc.le
      linarith
    linarith
  · have hBa : 0 < B + a := lt_of_not_ge hBa
    have hmaxB : max (B + a) 0 = B + a := max_eq_left hBa.le
    by_cases ha0 : 0 <= a
    · -- f is affine on the whole interval: secant equality.
      have hmax0 : max (0 + a) 0 = 0 + a := max_eq_left (by linarith)
      have hmaxR : max (R + a) 0 = R + a := max_eq_left (by linarith)
      rw [hmaxB, hmax0, hmaxR]
      have hR' : R ≠ 0 := ne_of_gt hR
      have hc' : c ≠ 0 := ne_of_gt hc
      have heq : 1 + (B + a) / c =
          1 + (0 + a) / c + B * ((1 + (R + a) / c) - (1 + (0 + a) / c)) / R := by
        field_simp
        ring
      exact le_of_eq heq
    · have ha0 : a < 0 := lt_of_not_ge ha0
      have hmax0 : max (0 + a) 0 = 0 := max_eq_right (by linarith)
      have hRa : 0 < R + a := by linarith
      have hmaxR : max (R + a) 0 = R + a := max_eq_left hRa.le
      rw [hmaxB, hmax0, hmaxR]
      simp only [zero_div, add_zero]
      -- Goal: 1 + (B + a)/c <= 1 + B * ((1 + (R+a)/c) - 1) / R,
      -- i.e. R*(B+a) <= B*(R+a), i.e. a*(R-B) <= 0.
      have hkey : R * (B + a) <= B * (R + a) := by
        have h : a * (R - B) <= 0 :=
          mul_nonpos_of_nonpos_of_nonneg ha0.le (by linarith)
        linarith
      have hgoal : (B + a) / c <= B * ((R + a) / c) / R := by
        rw [div_le_iff₀ hc]
        have hrhs : B * ((R + a) / c) / R * c = B * (R + a) / R := by
          field_simp
        rw [hrhs, le_div_iff₀ hR]
        nlinarith [hkey]
      have hsimp : B * (1 + (R + a) / c - 1) / R = B * ((R + a) / c) / R := by
        ring
      rw [hsimp]
      linarith [hgoal]

/-- Corrected threshold, Occ < 0.1 form: under the explicit hypothesis
`occ <= 0.0002 + 61.59 * alpha` (K_corr = 61.59, n-ca50112dd4),
`alpha <= 0.00162` gives `occ < 0.1`. The hypothesis itself is not
proved here. -/
theorem occ_lt_tenth_of_alpha_le {occ alpha : ℝ}
    (hocc : occ <= 2 / 10000 + 6159 / 100 * alpha)
    (halpha : alpha <= 162 / 100000) :
    occ < 1 / 10 := by
  have h : 2 / 10000 + 6159 / 100 * alpha <=
      2 / 10000 + 6159 / 100 * (162 / 100000) := by
    have h2 : (6159 : ℝ) / 100 * alpha <= 6159 / 100 * (162 / 100000) :=
      mul_le_mul_of_nonneg_left halpha (by norm_num)
    linarith
  have hnum : 2 / 10000 + 6159 / 100 * (162 / 100000 : ℝ) < 1 / 10 := by
    norm_num
  linarith

/-- Corrected threshold, Occ < 0.5 form: `alpha <= 0.00811` (not
0.00812: `0.0002 + 61.59 * 0.00812 = 0.5003108 >= 0.5`) gives
`occ < 0.5` under the same explicit K_corr hypothesis. -/
theorem occ_lt_half_of_alpha_le {occ alpha : ℝ}
    (hocc : occ <= 2 / 10000 + 6159 / 100 * alpha)
    (halpha : alpha <= 811 / 100000) :
    occ < 1 / 2 := by
  have h : 2 / 10000 + 6159 / 100 * alpha <=
      2 / 10000 + 6159 / 100 * (811 / 100000) := by
    have h2 : (6159 : ℝ) / 100 * alpha <= 6159 / 100 * (811 / 100000) :=
      mul_le_mul_of_nonneg_left halpha (by norm_num)
    linarith
  have hnum : 2 / 10000 + 6159 / 100 * (811 / 100000 : ℝ) < 1 / 2 := by
    norm_num
  linarith

/-- The 0.00812 figure quoted in the delegate goal does not suffice for
Occ < 0.5 under K_corr = 61.59; recorded so the correction is checkable. -/
theorem alpha_threshold_812_insufficient :
    ¬ (2 / 10000 + 6159 / 100 * (812 / 100000 : ℝ) < 1 / 2) := by
  norm_num

end AncestorAlphaAssembly
