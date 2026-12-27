import Mathlib
import Collatz.Community.Ledger.CycleLogIdentity

/-! # Λ against the cycle's minimum and maximum

From `CycleLogIdentity.bounds`: with `m ≤ x_i ≤ M` on the `r` odd states,
`r/(3M+1) ≤ Λ ≤ r/(3m)`.  So any explicit lower bound `Λ ≥ c > 0` (e.g. a linear-forms-in-logs
input, taken here only as a hypothesis) bounds the cycle minimum: `m ≤ r/(3c)`. -/

namespace CollatzConjecture.CycleLogMinMax


open Finset Real CycleLogIdentity

variable (r : ℕ) (x : ℕ → ℝ) (a : ℕ → ℕ) (hx : ∀ i, 0 < x i)
  (hstep : ∀ i < r, 2 ^ a i * x (i + 1) = 3 * x i + 1) (hcyc : x r = x 0)

include hx hstep hcyc in
theorem le_div_min (m : ℝ) (hm0 : 0 < m) (hm : ∀ i < r, m ≤ x i) :
    ((∑ i ∈ range r, a i : ℕ) : ℝ) * log 2 - r * log 3 ≤ r / (3 * m) := by
  refine (bounds r x a hx hstep hcyc).2.trans ?_
  calc ∑ i ∈ range r, 1 / (3 * x i) ≤ ∑ _i ∈ range r, 1 / (3 * m) :=
        Finset.sum_le_sum (fun i hi => one_div_le_one_div_of_le (by positivity)
          (by have := hm i (mem_range.mp hi); linarith))
    _ = r / (3 * m) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring

include hx hstep hcyc in
theorem div_max_le (M : ℝ) (hM : ∀ i < r, x i ≤ M) :
    r / (3 * M + 1) ≤ ((∑ i ∈ range r, a i : ℕ) : ℝ) * log 2 - r * log 3 := by
  refine le_trans ?_ (bounds r x a hx hstep hcyc).1
  calc (r : ℝ) / (3 * M + 1) = ∑ _i ∈ range r, 1 / (3 * M + 1) := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ i ∈ range r, 1 / (3 * x i + 1) :=
        Finset.sum_le_sum (fun i hi => one_div_le_one_div_of_le (by have := hx i; positivity)
          (by have := hM i (mem_range.mp hi); linarith))

include hx hstep hcyc in
/-- **Conditional minimum bound.** If `Λ ≥ c > 0`, the minimum `m` satisfies `m ≤ r/(3c)`. -/
theorem min_le_of_lower (m c : ℝ) (hm0 : 0 < m) (hm : ∀ i < r, m ≤ x i) (hc : 0 < c)
    (hΛ : c ≤ ((∑ i ∈ range r, a i : ℕ) : ℝ) * log 2 - r * log 3) :
    m ≤ r / (3 * c) := by
  have h := hΛ.trans (le_div_min r x a hx hstep hcyc m hm0 hm)
  rw [le_div_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

end CollatzConjecture.CycleLogMinMax
