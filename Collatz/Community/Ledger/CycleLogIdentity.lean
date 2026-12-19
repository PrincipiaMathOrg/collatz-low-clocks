import Mathlib

/-! # The log identity of a closed odd word

Odd states `x_0, …, x_(r-1)` of a cycle with `2^(a_i) x_(i+1) = 3 x_i + 1` and `x_r = x_0`
satisfy `2^s = ∏ (3 + 1/x_i)` (`s = ∑ a_i`), hence
`Λ = s log 2 - r log 3 = ∑ log (1 + 1/(3 x_i))` and
`∑ 1/(3 x_i + 1) ≤ Λ ≤ ∑ 1/(3 x_i)`.
This is the exact form of "Λ is comparable to the reciprocal sum of the cycle's odd states"
used for the long-word cycle analysis (n-c320e555a9). -/

namespace CollatzConjecture.CycleLogIdentity


open Finset Real

theorem prod_shift (x : ℕ → ℝ) (r : ℕ) (h : x r = x 0) :
    ∏ i ∈ range r, x (i + 1) = ∏ i ∈ range r, x i := by
  cases r with
  | zero => simp
  | succ r =>
    rw [Finset.prod_range_succ (fun i => x (i + 1)), Finset.prod_range_succ' x, h]

/-- `2^s = ∏ (3 + 1/x_i)` around a closed odd word. -/
theorem two_pow_eq (r : ℕ) (x : ℕ → ℝ) (a : ℕ → ℕ) (hx : ∀ i, 0 < x i)
    (hstep : ∀ i < r, 2 ^ a i * x (i + 1) = 3 * x i + 1) (hcyc : x r = x 0) :
    (2 : ℝ) ^ (∑ i ∈ range r, a i) = ∏ i ∈ range r, (3 + 1 / x i) := by
  have e : ∀ i ∈ range r, (2 : ℝ) ^ a i = (3 * x i + 1) / x (i + 1) := by
    intro i hi
    rw [eq_div_iff (hx _).ne']
    exact hstep i (mem_range.mp hi)
  rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_congr rfl e, Finset.prod_div_distrib,
    prod_shift x r hcyc, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have := (hx i).ne'
  field_simp

/-- **Log identity.** `s log 2 - r log 3 = ∑ log (1 + 1/(3 x_i))`. -/
theorem log_identity (r : ℕ) (x : ℕ → ℝ) (a : ℕ → ℕ) (hx : ∀ i, 0 < x i)
    (hstep : ∀ i < r, 2 ^ a i * x (i + 1) = 3 * x i + 1) (hcyc : x r = x 0) :
    ((∑ i ∈ range r, a i : ℕ) : ℝ) * log 2 - r * log 3 =
      ∑ i ∈ range r, log (1 + 1 / (3 * x i)) := by
  have h := congrArg Real.log (two_pow_eq r x a hx hstep hcyc)
  rw [Real.log_pow, Real.log_prod (fun i _ => by have := hx i; positivity)] at h
  have e : ∀ i ∈ range r, log (3 + 1 / x i) = log 3 + log (1 + 1 / (3 * x i)) := by
    intro i _
    have := hx i
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    field_simp
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, card_range,
    nsmul_eq_mul] at h
  linarith

theorem log_term_le (y : ℝ) (hy : 0 < y) : log (1 + 1 / (3 * y)) ≤ 1 / (3 * y) := by
  have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3 * y))
  linarith

theorem le_log_term (y : ℝ) (hy : 0 < y) : 1 / (3 * y + 1) ≤ log (1 + 1 / (3 * y)) := by
  have h := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + 1 / (3 * y))
  have e : 1 - (1 + 1 / (3 * y))⁻¹ = 1 / (3 * y + 1) := by
    field_simp
    ring
  rw [e] at h
  exact h

/-- **Two-sided bound.** `∑ 1/(3 x_i + 1) ≤ Λ ≤ ∑ 1/(3 x_i)`. -/
theorem bounds (r : ℕ) (x : ℕ → ℝ) (a : ℕ → ℕ) (hx : ∀ i, 0 < x i)
    (hstep : ∀ i < r, 2 ^ a i * x (i + 1) = 3 * x i + 1) (hcyc : x r = x 0) :
    ∑ i ∈ range r, 1 / (3 * x i + 1) ≤
        ((∑ i ∈ range r, a i : ℕ) : ℝ) * log 2 - r * log 3 ∧
      ((∑ i ∈ range r, a i : ℕ) : ℝ) * log 2 - r * log 3 ≤ ∑ i ∈ range r, 1 / (3 * x i) := by
  rw [log_identity r x a hx hstep hcyc]
  exact ⟨Finset.sum_le_sum (fun i _ => le_log_term _ (hx i)),
    Finset.sum_le_sum (fun i _ => log_term_le _ (hx i))⟩

end CollatzConjecture.CycleLogIdentity
