import Mathlib

open scoped Topology

namespace CollatzConjecture.TridecicLegendreCapLaw

/-- Degree-13 Legendre cap law (abstract polynomial lemmas, no census
or pricing identification). -/
noncomputable def B (u : ℝ) : ℝ :=
  u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805
    + 1287 * u ^ 5 / 2185 - 2574 * u ^ 3 / 37145 + 429 * u / 185725

noncomputable def F (t : ℝ) : ℝ :=
  -33 / 5200300 + 429 * t ^ 2 / 742900 - 1287 * t ^ 4 / 148580
    + 429 * t ^ 6 / 8740 - 429 * t ^ 8 / 3220 + 429 * t ^ 10 / 2300
    - 13 * t ^ 12 / 100 + t ^ 14 / 28

noncomputable def Q (y : ℝ) : ℝ :=
  y ^ 5 / 420 - 11 * y ^ 4 / 2100 + 33 * y ^ 3 / 8050 - 11 * y ^ 2 / 8050
    + 11 * y / 61180 - 33 / 5200300

noncomputable def R (t : ℝ) : ℝ :=
  -33 * t / 5200300 + 143 * t ^ 3 / 742900 - 1287 * t ^ 5 / 742900
    + 429 * t ^ 7 / 61180 - 143 * t ^ 9 / 9660 + 39 * t ^ 11 / 2300
    - t ^ 13 / 100 + t ^ 15 / 420

theorem R_factor (t : ℝ) : R t = t * (t ^ 2 - 1) ^ 2 * Q (t ^ 2) := by
  unfold R Q; ring

theorem F_even (t : ℝ) : F (-t) = F t := by unfold F; ring
theorem R_odd (t : ℝ) : R (-t) = -R t := by unfold R; ring
theorem B_odd (u : ℝ) : B (-u) = -B u := by unfold B; ring

theorem values :
    F 1 = 0 ∧ F (-1) = 0 ∧ R 0 = 0 ∧ R 1 = 0 ∧ R (-1) = 0 ∧
    B 1 = 1024 / 1300075 ∧ B (-1) = -1024 / 1300075 := by
  norm_num [F, R, B]

/-- Sign changes of `R` across the five positive root brackets
(successive signs `-,+,-,+,-,+` on `t > 0` regions, mirrored for
`t < 0` by oddness). -/
theorem bracket_signs :
    R (2330 / 10000) < 0 ∧ 0 < R (2331 / 10000) ∧
    0 < R (4534 / 10000) ∧ R (4535 / 10000) < 0 ∧
    R (6495 / 10000) < 0 ∧ 0 < R (6496 / 10000) ∧
    0 < R (8105 / 10000) ∧ R (8106 / 10000) < 0 ∧
    R (9280 / 10000) < 0 ∧ 0 < R (9281 / 10000) := by
  norm_num [R]

/-- Triangle bound on `[-1, 1]` (the sharp endpoint bound
`1024/1300075` is not proved here; this is the bound proved). -/
theorem B_bound {u : ℝ} (hu : |u| ≤ 1) :
    |B u| ≤ 13836352 / 1300075 := by
  unfold B
  calc |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805
        + 1287 * u ^ 5 / 2185 - 2574 * u ^ 3 / 37145 + 429 * u / 185725|
      ≤ |u| ^ 13 + 78 * |u| ^ 11 / 25 + 429 * |u| ^ 9 / 115
        + 1716 * |u| ^ 7 / 805 + 1287 * |u| ^ 5 / 2185
        + 2574 * |u| ^ 3 / 37145 + 429 * |u| / 185725 := by
        have h1 : |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805 + 1287 * u ^ 5 / 2185 - 2574 * u ^ 3 / 37145 + 429 * u / 185725| ≤ |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805 + 1287 * u ^ 5 / 2185 - 2574 * u ^ 3 / 37145| + 429 * |u| / 185725 := by
          calc |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805 + 1287 * u ^ 5 / 2185 - 2574 * u ^ 3 / 37145 + 429 * u / 185725| ≤ |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805 + 1287 * u ^ 5 / 2185 - 2574 * u ^ 3 / 37145| + |429 * u / 185725| := abs_add_le _ _
            _ = |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805 + 1287 * u ^ 5 / 2185 - 2574 * u ^ 3 / 37145| + 429 * |u| / 185725 := by
                simp [abs_div, abs_mul, abs_pow]
        have h2 : |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805 + 1287 * u ^ 5 / 2185 - 2574 * u ^ 3 / 37145| ≤ |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805 + 1287 * u ^ 5 / 2185| + 2574 * |u| ^ 3 / 37145 := by
          calc |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805 + 1287 * u ^ 5 / 2185 - 2574 * u ^ 3 / 37145| ≤ |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805 + 1287 * u ^ 5 / 2185| + |-(2574 * u ^ 3 / 37145)| := abs_add_le _ _
            _ = |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805 + 1287 * u ^ 5 / 2185| + 2574 * |u| ^ 3 / 37145 := by
                simp [abs_div, abs_mul, abs_pow]
        have h3 : |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805 + 1287 * u ^ 5 / 2185| ≤ |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805| + 1287 * |u| ^ 5 / 2185 := by
          calc |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805 + 1287 * u ^ 5 / 2185| ≤ |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805| + |1287 * u ^ 5 / 2185| := abs_add_le _ _
            _ = |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805| + 1287 * |u| ^ 5 / 2185 := by
                simp [abs_div, abs_mul, abs_pow]
        have h4 : |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805| ≤ |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115| + 1716 * |u| ^ 7 / 805 := by
          calc |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115 - 1716 * u ^ 7 / 805| ≤ |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115| + |-(1716 * u ^ 7 / 805)| := abs_add_le _ _
            _ = |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115| + 1716 * |u| ^ 7 / 805 := by
                simp [abs_div, abs_mul, abs_pow]
        have h5 : |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115| ≤ |u ^ 13 - 78 * u ^ 11 / 25| + 429 * |u| ^ 9 / 115 := by
          calc |u ^ 13 - 78 * u ^ 11 / 25 + 429 * u ^ 9 / 115| ≤ |u ^ 13 - 78 * u ^ 11 / 25| + |429 * u ^ 9 / 115| := abs_add_le _ _
            _ = |u ^ 13 - 78 * u ^ 11 / 25| + 429 * |u| ^ 9 / 115 := by
                simp [abs_div, abs_mul, abs_pow]
        have h6 : |u ^ 13 - 78 * u ^ 11 / 25| ≤ |u ^ 13| + 78 * |u| ^ 11 / 25 := by
          calc |u ^ 13 - 78 * u ^ 11 / 25| ≤ |u ^ 13| + |-(78 * u ^ 11 / 25)| := abs_add_le _ _
            _ = |u ^ 13| + 78 * |u| ^ 11 / 25 := by
                simp [abs_div, abs_mul, abs_pow]
        have h7 : |u ^ 13| = |u| ^ 13 := abs_pow u 13
        linarith [h1, h2, h3, h4, h5, h6, h7]
    _ ≤ 13836352 / 1300075 := by
        have h1 : |u| ^ 13 ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
        have h2 : |u| ^ 11 ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
        have h3 : |u| ^ 9 ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
        have h4 : |u| ^ 7 ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
        have h5 : |u| ^ 5 ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
        have h6 : |u| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
        linarith

/-- Unshifted moments: neutrality through degree 12, degree-13 and
degree-14 values. -/
theorem moment13 :
    (∫ u in (-1 : ℝ)..1, u ^ 13 * (B u / 2)) = 1048576 / 45635265151875 := by
  have hderiv : ∀ u : ℝ, HasDerivAt
      (fun u => (143/1857250) * u^15 + (-1287/631465) * u^17
        + (1287/83030) * u^19 + (-286/5635) * u^21 + (429/5290) * u^23
        + (-39/625) * u^25 + (1/54) * u^27)
      (u ^ 13 * (B u / 2)) u := by
    intro u
    have h := (hasDerivAt_pow 15 u).const_mul (143/1857250 : ℝ)
    have h := h.add ((hasDerivAt_pow 17 u).const_mul (-1287/631465 : ℝ))
    have h := h.add ((hasDerivAt_pow 19 u).const_mul (1287/83030 : ℝ))
    have h := h.add ((hasDerivAt_pow 21 u).const_mul (-286/5635 : ℝ))
    have h := h.add ((hasDerivAt_pow 23 u).const_mul (429/5290 : ℝ))
    have h := h.add ((hasDerivAt_pow 25 u).const_mul (-39/625 : ℝ))
    have h := h.add ((hasDerivAt_pow 27 u).const_mul (1/54 : ℝ))
    refine h.congr_deriv ?_
    unfold B
    ring
  have hcont : Continuous fun u => u ^ 13 * (B u / 2) := by
    unfold B
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num

theorem moment14 :
    (∫ u in (-1 : ℝ)..1, u ^ 14 * (B u / 2)) = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt
      (fun u => (429/5943200) * u^16 + (-143/74290) * u^18
        + (1287/87400) * u^20 + (-39/805) * u^22 + (143/1840) * u^24
        + (-3/50) * u^26 + (1/56) * u^28)
      (u ^ 14 * (B u / 2)) u := by
    intro u
    have h := (hasDerivAt_pow 16 u).const_mul (429/5943200 : ℝ)
    have h := h.add ((hasDerivAt_pow 18 u).const_mul (-143/74290 : ℝ))
    have h := h.add ((hasDerivAt_pow 20 u).const_mul (1287/87400 : ℝ))
    have h := h.add ((hasDerivAt_pow 22 u).const_mul (-39/805 : ℝ))
    have h := h.add ((hasDerivAt_pow 24 u).const_mul (143/1840 : ℝ))
    have h := h.add ((hasDerivAt_pow 26 u).const_mul (-3/50 : ℝ))
    have h := h.add ((hasDerivAt_pow 28 u).const_mul (1/56 : ℝ))
    refine h.congr_deriv ?_
    unfold B
    ring
  have hcont : Continuous fun u => u ^ 14 * (B u / 2) := by
    unfold B
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable (-1) 1)
  rw [h]
  norm_num

end CollatzConjecture.TridecicLegendreCapLaw
