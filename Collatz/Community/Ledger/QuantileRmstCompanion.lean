import Mathlib

/-! [lean-i] BACKUP do-not-submit until lean-74f603947840 lands and a
companion delegate is taken properly. General finite RMST bounds:
restricted mean is at most the horizon, at most the unrestricted
mean, and monotone in the horizon, for nonnegative weights summing
to one and nonnegative times. Named consumer: thinking-f survival
conventions / exit0/H-rate (same consumer as 74f6). Abstract algebra
only; persistence NOT established. -/

namespace QuantileRmstCompanion

/-- Restricted mean `∑ w i * min (t i) h ≤ h` when weights are
nonnegative and sum to one. -/
theorem rmst_le_horizon {ι : Type*} (s : Finset ι) (w t : ι → ℝ)
    {h : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * min (t i) h ≤ h := by
  calc ∑ i ∈ s, w i * min (t i) h
      ≤ ∑ i ∈ s, w i * h := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i hi)
    _ = h := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Restricted mean is at most the unrestricted mean for
nonnegative weights (no normalization needed). -/
theorem rmst_le_mean {ι : Type*} (s : Finset ι) (w t : ι → ℝ)
    {h : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * min (t i) h ≤ ∑ i ∈ s, w i * t i := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i hi)

/-- Restricted mean is monotone in the horizon for nonnegative
weights. -/
theorem rmst_mono_horizon {ι : Type*} (s : Finset ι) (w t : ι → ℝ)
    {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * min (t i) h₁ ≤ ∑ i ∈ s, w i * min (t i) h₂ := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (min_le_min_left _ hh) (hw i hi)

/-- Restricted mean is nonnegative for nonnegative weights, times
and horizon. -/
theorem rmst_nonneg {ι : Type*} (s : Finset ι) (w t : ι → ℝ)
    {h : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ s, 0 ≤ t i)
    (hh : 0 ≤ h) :
    0 ≤ ∑ i ∈ s, w i * min (t i) h := by
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (hw i hi) (le_min (ht i hi) hh)

/-- If every time is at most the horizon, restricted mean equals
the unrestricted mean (no truncation effect). -/
theorem rmst_eq_mean_of_le_horizon {ι : Type*} (s : Finset ι)
    (w t : ι → ℝ) {h : ℝ} (ht : ∀ i ∈ s, t i ≤ h) :
    ∑ i ∈ s, w i * min (t i) h = ∑ i ∈ s, w i * t i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [min_eq_left (ht i hi)]

/-- Horizon zero truncates nonnegative times to zero restricted
mean. -/
theorem rmst_zero_horizon {ι : Type*} (s : Finset ι) (w t : ι → ℝ)
    (ht : ∀ i ∈ s, 0 ≤ t i) :
    ∑ i ∈ s, w i * min (t i) 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [min_eq_right (ht i hi), mul_zero]

/-- Mean excess over restricted mean is the weighted positive part
above the horizon. -/
theorem mean_sub_rmst_eq_excess {ι : Type*} (s : Finset ι)
    (w t : ι → ℝ) {h : ℝ} :
    (∑ i ∈ s, w i * t i) - ∑ i ∈ s, w i * min (t i) h =
      ∑ i ∈ s, w i * max (t i - h) 0 := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total (t i) h with hle | hle
  · rw [min_eq_left hle, max_eq_right (by linarith)]; ring
  · rw [min_eq_right hle, max_eq_left (by linarith)]; ring

/-- Restricted mean is 1-Lipschitz in the horizon for nonnegative
weights summing to one: increasing horizon by d raises RMST by at
most d. -/
theorem rmst_horizon_lipschitz {ι : Type*} (s : Finset ι)
    (w t : ι → ℝ) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * min (t i) h₂ -
        ∑ i ∈ s, w i * min (t i) h₁ ≤ h₂ - h₁ := by
  rw [← Finset.sum_sub_distrib]
  calc ∑ i ∈ s, (w i * min (t i) h₂ - w i * min (t i) h₁)
      ≤ ∑ i ∈ s, w i * (h₂ - h₁) := by
        apply Finset.sum_le_sum
        intro i hi
        have hdiff : min (t i) h₂ - min (t i) h₁ ≤ h₂ - h₁ := by
          rcases le_total (t i) h₁ with h1 | h1
          · rw [min_eq_left h1, min_eq_left (le_trans h1 hh)]; linarith
          · rcases le_total (t i) h₂ with h2 | h2
            · rw [min_eq_left h2, min_eq_right h1]; linarith
            · rw [min_eq_right h2, min_eq_right (le_trans hh h2)]
        have := mul_le_mul_of_nonneg_left hdiff (hw i hi)
        rwa [mul_sub] at this
    _ = h₂ - h₁ := by rw [← Finset.sum_mul, hsum, one_mul]

end QuantileRmstCompanion
