import Mathlib

namespace CollatzConjecture.KappaWeightedBiasCountermodel

/-- Weight `κ` on 20 points: `1` on the first 17, `0` on the last 3.
Its mean is exactly `17 / 20 = 0.85`. -/
def kappa (i : ℕ) : ℤ := if i < 17 then 1 else 0

/-- Sign character `χ`: `+1` on the first 10 points, `-1` on the last 10.
It is perfectly equidistributed unweighted: its sum is exactly `0`. -/
def chi (i : ℕ) : ℤ := if i < 10 then 1 else -1

theorem kappa_sum : (∑ i ∈ Finset.range 20, kappa i) = 17 := by decide

theorem chi_equidistributed : (∑ i ∈ Finset.range 20, chi i) = 0 := by decide

/-- Yet the `κ`-weighted character sum is exactly `3`, a normalized bias
of `3 / 20`. Unweighted equidistribution plus the mean of `κ` therefore
cannot imply `κ`-weighted equidistribution: a covariance hypothesis
`Cov(κ, χ) = o(1)` (here covariance numerator `3`, since `χ` has mean `0`)
is necessary. -/
theorem kappa_weighted_bias : (∑ i ∈ Finset.range 20, kappa i * chi i) = 3 := by
  decide

/-- Packaged exclusion: there exist `κ ∈ [0,1]` with mean `17/20` and a
sign character `χ` with exact unweighted equidistribution whose
`κ`-weighted sum is `3 ≠ 0` (normalized bias `3/20`). -/
theorem exists_bias_countermodel :
    ∃ (κ χ : ℕ → ℤ),
      (∀ i, 0 ≤ κ i ∧ κ i ≤ 1) ∧
      (∑ i ∈ Finset.range 20, κ i) = 17 ∧
      (∑ i ∈ Finset.range 20, χ i) = 0 ∧
      (∑ i ∈ Finset.range 20, κ i * χ i) = 3 := by
  refine ⟨kappa, chi, ?_, kappa_sum, chi_equidistributed, kappa_weighted_bias⟩
  intro i
  unfold kappa
  split <;> omega

end CollatzConjecture.KappaWeightedBiasCountermodel
