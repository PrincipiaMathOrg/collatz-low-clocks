import Mathlib

/- Sharp ratio-TV bound (lean-73f28a85b6e0, source n-ca7b18f398 secs.1-3).
Abstract layer only: no census constants, no invariant-class gamma value
is proved here. Key identity, with S = p + b and gamma' = p' / (p' + b'):
p / S - p' / (p' + b') = ((1 - gamma') * (p - p') - gamma' * (b - b')) / S. -/

namespace RatioTV

theorem ratio_sub_eq {p b p' b' : ℝ} (hS : p + b ≠ 0) (hS' : p' + b' ≠ 0) :
    p / (p + b) - p' / (p' + b') =
      ((1 - p' / (p' + b')) * (p - p') - (p' / (p' + b')) * (b - b')) / (p + b) := by
  field_simp [hS, hS']
  ring

theorem gamma'_mem {p' b' : ℝ} (hp' : 0 ≤ p') (hb' : 0 ≤ b')
    (hS' : 0 < p' + b') : 0 ≤ p' / (p' + b') ∧ p' / (p' + b') ≤ 1 := by
  constructor
  · exact div_nonneg hp' hS'.le
  · rw [div_le_one hS']; linarith

/-- (a) Sharp ratio-TV bound. -/
theorem ratio_tv_le {p b p' b' d : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hp' : 0 ≤ p') (hb' : 0 ≤ b') (hS : 0 < p + b) (hS' : 0 < p' + b')
    (hd : |p - p'| + |b - b'| + |(p + b) - (p' + b')| ≤ 2 * d) :
    |p / (p + b) - p' / (p' + b')| ≤ d / (p + b) := by
  obtain ⟨hg0, hg1⟩ := gamma'_mem hp' hb' hS'
  have hweighted : (1 - p' / (p' + b')) * |p - p'| + p' / (p' + b') * |b - b'| ≤ d := by
    have hdecomp : (1 - p' / (p' + b')) * |p - p'| + p' / (p' + b') * |b - b'| =
        (|p - p'| + |b - b'|) / 2 + (1 / 2 - p' / (p' + b')) * (|p - p'| - |b - b'|) := by ring
    have hcoef : |1 / 2 - p' / (p' + b')| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hrev : |(|p - p'| - |b - b'|)| ≤ |(p + b) - (p' + b')| := by
      have h1 : |(|p - p'| - |b - b'|)| ≤ |(p - p') + (b - b')| := by
        have h := abs_abs_sub_abs_le_abs_sub (p - p') (-(b - b'))
        rw [abs_neg, sub_neg_eq_add] at h
        exact h
      have h2 : (p - p') + (b - b') = (p + b) - (p' + b') := by ring
      rwa [h2] at h1
    have hprod : |(1 / 2 - p' / (p' + b')) * (|p - p'| - |b - b'|)| ≤
        |(p + b) - (p' + b')| / 2 := by
      rw [abs_mul]
      have := mul_le_mul hcoef hrev (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1 / 2)
      linarith [this]
    have hle := le_abs_self ((1 / 2 - p' / (p' + b')) * (|p - p'| - |b - b'|))
    rw [hdecomp]
    linarith [hd, hprod, hle]
  rw [ratio_sub_eq (ne_of_gt hS) (ne_of_gt hS'), abs_div, abs_of_pos hS]
  rw [div_le_iff₀ hS, div_mul_cancel₀ d (ne_of_gt hS)]
  calc |(1 - p' / (p' + b')) * (p - p') - p' / (p' + b') * (b - b')|
      ≤ |(1 - p' / (p' + b')) * (p - p')| + |p' / (p' + b') * (b - b')| := abs_sub _ _
    _ = (1 - p' / (p' + b')) * |p - p'| + p' / (p' + b') * |b - b'| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - p' / (p' + b')),
          abs_of_nonneg hg0]
    _ ≤ d := hweighted

/-- Sharpness example for (a): shifting mass `d` from `b` to `p`. -/
theorem ratio_tv_sharp {p b d : ℝ} (hS : 0 < p + b) (hd : 0 ≤ d) :
    |(p + d) / (p + d + (b - d)) - p / (p + b)| = d / (p + b) := by
  have h1 : p + d + (b - d) = p + b := by ring
  rw [h1]
  have h2 : (p + d) / (p + b) - p / (p + b) = d / (p + b) := by
    rw [← sub_div]
    congr 1
    ring
  rw [h2, abs_of_nonneg (div_nonneg hd hS.le)]

/-- (b) Kernel-drift form, weighted. -/
theorem ratio_kernel_drift_le {p b p' b' d kg kb : ℝ}
    (hp' : 0 ≤ p') (hb' : 0 ≤ b') (hS : 0 < p + b) (hS' : 0 < p' + b')
    (hp_d : |p - p'| ≤ d + kg) (hb_d : |b - b'| ≤ d + kb) :
    |p / (p + b) - p' / (p' + b')| ≤
      ((1 - p' / (p' + b')) * (d + kg) + (p' / (p' + b')) * (d + kb)) / (p + b) := by
  obtain ⟨hg0, hg1⟩ := gamma'_mem hp' hb' hS'
  rw [ratio_sub_eq (ne_of_gt hS) (ne_of_gt hS'), abs_div, abs_of_pos hS]
  rw [div_le_iff₀ hS,
    div_mul_cancel₀ ((1 - p' / (p' + b')) * (d + kg) + p' / (p' + b') * (d + kb)) (ne_of_gt hS)]
  calc |(1 - p' / (p' + b')) * (p - p') - p' / (p' + b') * (b - b')|
      ≤ |(1 - p' / (p' + b')) * (p - p')| + |p' / (p' + b') * (b - b')| := abs_sub _ _
    _ = (1 - p' / (p' + b')) * |p - p'| + p' / (p' + b') * |b - b'| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - p' / (p' + b')),
          abs_of_nonneg hg0]
    _ ≤ (1 - p' / (p' + b')) * (d + kg) + p' / (p' + b') * (d + kb) := by
        have h1 : (1 - p' / (p' + b')) * |p - p'| ≤ (1 - p' / (p' + b')) * (d + kg) :=
          mul_le_mul_of_nonneg_left hp_d (by linarith)
        have h2 : p' / (p' + b') * |b - b'| ≤ p' / (p' + b') * (d + kb) :=
          mul_le_mul_of_nonneg_left hb_d hg0
        linarith

/-- (b) corollary: `≤ (d + max kg kb) / S`. -/
theorem ratio_kernel_drift_le_max {p b p' b' d kg kb : ℝ}
    (hp' : 0 ≤ p') (hb' : 0 ≤ b') (hS : 0 < p + b) (hS' : 0 < p' + b')
    (hp_d : |p - p'| ≤ d + kg) (hb_d : |b - b'| ≤ d + kb) :
    |p / (p + b) - p' / (p' + b')| ≤ (d + max kg kb) / (p + b) := by
  have hw := ratio_kernel_drift_le hp' hb' hS hS' hp_d hb_d
  obtain ⟨hg0, hg1⟩ := gamma'_mem hp' hb' hS'
  have hmax : (1 - p' / (p' + b')) * (d + kg) + (p' / (p' + b')) * (d + kb) ≤
      d + max kg kb := by
    have hkg : kg ≤ max kg kb := le_max_left _ _
    have hkb : kb ≤ max kg kb := le_max_right _ _
    nlinarith [mul_nonneg (sub_nonneg.mpr hg1) (sub_nonneg.mpr hkg),
      mul_nonneg hg0 (sub_nonneg.mpr hkb)]
  have hdiv : ((1 - p' / (p' + b')) * (d + kg) + (p' / (p' + b')) * (d + kb)) / (p + b) ≤
      (d + max kg kb) / (p + b) := by
    have h := mul_le_mul_of_nonneg_right hmax (inv_nonneg.mpr hS.le)
    simpa [div_eq_mul_inv] using h
  linarith [hw, hdiv]

/-- (c) Uplift form: initial gamma difference `≤ d` plus (a). -/
theorem uplift_diff_le {p b p' b' d gi gi' : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hp' : 0 ≤ p') (hb' : 0 ≤ b') (hS : 0 < p + b) (hS' : 0 < p' + b')
    (hd : |p - p'| + |b - b'| + |(p + b) - (p' + b')| ≤ 2 * d)
    (hgi : |gi - gi'| ≤ d) :
    |(p / (p + b) - gi) - (p' / (p' + b') - gi')| ≤ d * (1 + 1 / (p + b)) := by
  have ha := ratio_tv_le hp hb hp' hb' hS hS' hd
  have htri : |(p / (p + b) - gi) - (p' / (p' + b') - gi')| ≤
      |p / (p + b) - p' / (p' + b')| + |gi - gi'| := by
    have h : (p / (p + b) - gi) - (p' / (p' + b') - gi') =
        (p / (p + b) - p' / (p' + b')) - (gi - gi') := by ring
    rw [h]
    exact abs_sub _ _
  rw [mul_add, mul_one, mul_one_div]
  linarith [htri, ha, hgi]

/-- (a) exactly as delegated: no S' > 0 hypothesis (S' = 0 case included). -/
theorem ratio_tv_le_full {p b p' b' d : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hp' : 0 ≤ p') (hb' : 0 ≤ b') (hS : 0 < p + b) (hd0 : 0 ≤ d)
    (hd : |p - p'| + |b - b'| + |(p + b) - (p' + b')| ≤ 2 * d) :
    |p / (p + b) - p' / (p' + b')| ≤ d / (p + b) := by
  by_cases hS' : 0 < p' + b'
  · exact ratio_tv_le hp hb hp' hb' hS hS' hd
  · have hp'0 : p' = 0 := le_antisymm (by linarith) hp'
    have hb'0 : b' = 0 := le_antisymm (by linarith) hb'
    subst hp'0; subst hb'0
    simp only [sub_zero, add_zero, zero_div] at hd ⊢
    rw [abs_of_nonneg hp, abs_of_nonneg hb, abs_of_pos hS] at hd
    rw [abs_of_nonneg (div_nonneg hp hS.le), div_le_iff₀ hS,
      div_mul_cancel₀ d (ne_of_gt hS)]
    linarith

/-- (b) exactly as delegated: no S' > 0 hypothesis. -/
theorem ratio_kernel_drift_le_full {p b p' b' d kg kb : ℝ}
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (hb' : 0 ≤ b') (hS : 0 < p + b)
    (hkg : 0 ≤ kg) (hkb : 0 ≤ kb)
    (hp_d : |p - p'| ≤ d + kg) (hb_d : |b - b'| ≤ d + kb) :
    |p / (p + b) - p' / (p' + b')| ≤
      ((1 - p' / (p' + b')) * (d + kg) + (p' / (p' + b')) * (d + kb)) / (p + b) := by
  by_cases hS' : 0 < p' + b'
  · exact ratio_kernel_drift_le hp' hb' hS hS' hp_d hb_d
  · have hp'0 : p' = 0 := le_antisymm (by linarith) hp'
    have hb'0 : b' = 0 := le_antisymm (by linarith) hb'
    subst hp'0; subst hb'0
    simp only [sub_zero, add_zero, zero_div] at hp_d ⊢
    rw [abs_of_nonneg hp] at hp_d
    have hRHS : (1 * (d + kg) + 0 * (d + kb)) / (p + b)
        = (d + kg) / (p + b) := by ring
    rw [hRHS, abs_of_nonneg (div_nonneg hp hS.le), div_le_iff₀ hS,
      div_mul_cancel₀ (d + kg) (ne_of_gt hS)]
    exact hp_d

/-- (c) exactly as delegated, via the full (a). -/
theorem uplift_diff_le_full {p b p' b' d gi gi' : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hp' : 0 ≤ p') (hb' : 0 ≤ b') (hS : 0 < p + b) (hd0 : 0 ≤ d)
    (hd : |p - p'| + |b - b'| + |(p + b) - (p' + b')| ≤ 2 * d)
    (hgi : |gi - gi'| ≤ d) :
    |(p / (p + b) - gi) - (p' / (p' + b') - gi')| ≤ d * (1 + 1 / (p + b)) := by
  have ha := ratio_tv_le_full hp hb hp' hb' hS hd0 hd
  have htri : |(p / (p + b) - gi) - (p' / (p' + b') - gi')| ≤
      |p / (p + b) - p' / (p' + b')| + |gi - gi'| := by
    have h : (p / (p + b) - gi) - (p' / (p' + b') - gi') =
        (p / (p + b) - p' / (p' + b')) - (gi - gi') := by ring
    rw [h]
    exact abs_sub _ _
  rw [mul_add, mul_one, mul_one_div]
  linarith [htri, ha, hgi]

end RatioTV
