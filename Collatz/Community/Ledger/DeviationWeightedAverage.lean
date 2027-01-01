import Mathlib

/-!
# Deviation recursion: weighted-average deficit core

Finite weighted-average facts behind a deviation recursion whose ratio
deficit is a weighted average of side deficits with weights summing
to `1`: the average deficit lies between the side bounds, is at most
`eps` when every side deficit is, and its ratio to `eps` is then at
most `1`. The quantities `psi`, `Delta` and `eps` of the delegating
part are not defined there, so only this abstract finite statement is
formalized; no max-gap or StepOnS conclusion is claimed.
-/

namespace CollatzConjecture.DeviationWeightedAverage

open Finset

variable {ι : Type*} {s : Finset ι} {w d : ι → ℝ} {eps : ℝ}

/-- Weighted-average deficit is at most `eps` when the weights are
nonnegative, sum to `1`, and every side deficit is at most `eps`. -/
theorem weighted_average_le (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) (hd : ∀ i ∈ s, d i ≤ eps) :
    ∑ i ∈ s, w i * d i ≤ eps := by
  calc ∑ i ∈ s, w i * d i ≤ ∑ i ∈ s, w i * eps :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hd i hi) (hw i hi)
    _ = eps := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Weighted-average deficit is at least `eps` when the weights are
nonnegative, sum to `1`, and every side deficit is at least `eps`. -/
theorem le_weighted_average (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) (hd : ∀ i ∈ s, eps ≤ d i) :
    eps ≤ ∑ i ∈ s, w i * d i := by
  calc eps = ∑ i ∈ s, w i * eps := by
        rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ i ∈ s, w i * d i :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hd i hi) (hw i hi)

/-- Ratio form (`Delta / eps` relation): if `eps > 0` and every side
deficit is at most `eps`, the weighted-average deficit divided by
`eps` is at most `1`. -/
theorem weighted_average_div_le_one (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) (hd : ∀ i ∈ s, d i ≤ eps)
    (heps : 0 < eps) :
    (∑ i ∈ s, w i * d i) / eps ≤ 1 := by
  rw [div_le_one heps]
  exact weighted_average_le hw hsum hd

/-- Two-side form: with weight `w ∈ [0, 1]` on the left deficit and
`1 - w` on the right, the average deficit is at most `eps` when both
side deficits are. -/
theorem two_side_weighted_average_le {w dl dr : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hl : dl ≤ eps) (hr : dr ≤ eps) :
    w * dl + (1 - w) * dr ≤ eps := by
  have h1 : w * dl ≤ w * eps := mul_le_mul_of_nonneg_left hl hw0
  have h2 : (1 - w) * dr ≤ (1 - w) * eps :=
    mul_le_mul_of_nonneg_left hr (by linarith)
  linarith

/-- Two-side lower bound, companion to `two_side_weighted_average_le`. -/
theorem le_two_side_weighted_average {w dl dr : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hl : eps ≤ dl) (hr : eps ≤ dr) :
    eps ≤ w * dl + (1 - w) * dr := by
  have h1 : w * eps ≤ w * dl := mul_le_mul_of_nonneg_left hl hw0
  have h2 : (1 - w) * eps ≤ (1 - w) * dr :=
    mul_le_mul_of_nonneg_left hr (by linarith)
  linarith

end CollatzConjecture.DeviationWeightedAverage
