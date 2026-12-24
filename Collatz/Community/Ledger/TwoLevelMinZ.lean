import Mathlib

/-!
# Two-level cycles: `min x_i < Z = K / (3Λ)` (part 29, §1)

For a positive cycle, `Λ = S ln 2 - K ln 3 = ∑_i ln(1 + 1/(3 x_i))` (n-87a4d9ef0f, §1). Since
`ln(1+t) < t`, `Λ < ∑ 1/(3 x_i) ≤ K / (3 min x)` (`lam_lt`), so `min x_i < K / (3Λ) = Z`
(`min_lt_Z`). This `Z` bounds every `|D_j| ≤ 4Z` and fixes `L` by `3^L > 4Z`.
-/

namespace CollatzConjecture.TwoLevelMinZ

open Finset

theorem lam_lt {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℝ) {m : ℝ} (hm : 0 < m)
    (hx : ∀ i ∈ s, m ≤ x i) :
    ∑ i ∈ s, Real.log (1 + 1 / (3 * x i)) < s.card / (3 * m) := by
  have h1 : ∑ i ∈ s, Real.log (1 + 1 / (3 * x i)) < ∑ i ∈ s, 1 / (3 * x i) := by
    apply Finset.sum_lt_sum_of_nonempty hs
    intro i hi
    have hxi : 0 < x i := lt_of_lt_of_le hm (hx i hi)
    have ht : 0 < 1 / (3 * x i) := by positivity
    have := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + 1 / (3 * x i))
      (ne_of_gt (by linarith))
    linarith
  have h2 : ∑ i ∈ s, 1 / (3 * x i) ≤ ∑ i ∈ s, 1 / (3 * m) := by
    apply Finset.sum_le_sum
    intro i hi
    exact one_div_le_one_div_of_le (by positivity) (by linarith [hx i hi])
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have : (s.card : ℝ) * (1 / (3 * m)) = s.card / (3 * m) := by ring
  linarith

theorem min_lt_Z {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℝ) {m Λ : ℝ}
    (hm : 0 < m) (hx : ∀ i ∈ s, m ≤ x i) (hΛ : 0 < Λ)
    (hΛeq : Λ = ∑ i ∈ s, Real.log (1 + 1 / (3 * x i))) :
    m < s.card / (3 * Λ) := by
  have h := lam_lt s hs x hm hx
  rw [← hΛeq, lt_div_iff₀ (by positivity)] at h
  rw [lt_div_iff₀ (by positivity)]
  have : m * (3 * Λ) = Λ * (3 * m) := by ring
  linarith

end CollatzConjecture.TwoLevelMinZ
