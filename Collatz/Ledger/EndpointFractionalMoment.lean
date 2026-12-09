import Collatz.Ledger.FullDyadicEndpointError
import Mathlib.Analysis.Real.Sqrt

/-! # A uniform square-root moment for actual affine endpoint errors -/

namespace CollatzConjecture

open Finset Function

/-- The affine error follows the same one-step slope as the orbit. The
additive half-unit enters exactly at an odd departure. -/
theorem shortcutAbsoluteEndpointError_succ (t n : ℕ) :
    shortcutAbsoluteEndpointError (t+1) n =
      if Even (shortcutStep^[t] n) then shortcutAbsoluteEndpointError t n/2
      else (3/2) * shortcutAbsoluteEndpointError t n + 1/2 := by
  have hc : shortcutOddCount (t+1) n = shortcutOddCount t n +
      if Even (shortcutStep^[t] n) then 0 else 1 := by
    rw [shortcutOddCount_add]
    simp [shortcutOddCount]
  unfold shortcutAbsoluteEndpointError shortcutNormalizedEndpointError
  rw [shortcutEndpointScore_succ, hc, pow_succ (2 : ℝ)]
  by_cases h : Even (shortcutStep^[t] n)
  · simp only [h, ite_true, Nat.add_zero]
    ring
  · simp only [h, ite_false]
    rw [pow_succ (3 : ℝ)]
    field_simp
    ring

theorem shortcutAbsoluteEndpointError_nonneg (t n : ℕ) :
    0 ≤ shortcutAbsoluteEndpointError t n := by
  unfold shortcutAbsoluteEndpointError
  exact mul_nonneg (by positivity) (shortcutNormalizedEndpointError_nonneg t n)

private theorem absoluteError_lift_for_fractional_moment (t n : ℕ) :
    shortcutAbsoluteEndpointError t (n+2^t) = shortcutAbsoluteEndpointError t n := by
  have hstep : shortcutStep^[t] (n+2^t) = shortcutStep^[t] n + 3^shortcutOddCount t n := by
    simpa only [mul_one, shortcutSlope_eq_three_pow] using shortcutIterate_add_pow t n 1
  have hc : shortcutOddCount t (n+2^t) = shortcutOddCount t n := by
    simpa only [mul_one] using shortcutOddCount_add_pow t n 1
  rw [shortcutAbsoluteEndpointError_eq, shortcutAbsoluteEndpointError_eq, hstep, hc]
  push_cast
  field_simp
  ring

private theorem sqrt_endpoint_branch_bound {A : ℝ} (hA : 0 ≤ A) :
    Real.sqrt (A/2) + Real.sqrt ((3/2)*A+1/2) ≤ (29/15)*Real.sqrt A + 11/15 := by
  have hhalf : Real.sqrt (1/2 : ℝ) ≤ 17/24 := Real.sqrt_le_iff.mpr (by norm_num)
  have hthree : Real.sqrt (3/2 : ℝ) ≤ 49/40 := Real.sqrt_le_iff.mpr (by norm_num)
  have hX : 0 ≤ (3/2)*A := by positivity
  have hadd : Real.sqrt ((3/2)*A+1/2) ≤ Real.sqrt ((3/2)*A) + Real.sqrt (1/2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt hX, Real.sq_sqrt (by norm_num : 0 ≤ (1/2 : ℝ)),
      mul_nonneg (Real.sqrt_nonneg ((3/2)*A)) (Real.sqrt_nonneg (1/2))]
  rw [show A/2 = (1/2)*A by ring, Real.sqrt_mul (by norm_num : 0 ≤ (1/2 : ℝ))]
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (3/2 : ℝ))] at hadd
  have hsum : Real.sqrt (1/2 : ℝ) + Real.sqrt (3/2 : ℝ) ≤ 29/15 := by linarith only [hhalf, hthree]
  have hmul := mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg A)
  linarith only [hadd, hmul, hhalf]

private theorem sqrt_absoluteError_children_le (t n : ℕ) :
    Real.sqrt (shortcutAbsoluteEndpointError (t+1) n) +
      Real.sqrt (shortcutAbsoluteEndpointError (t+1) (n+2^t)) ≤
      (29/15)*Real.sqrt (shortcutAbsoluteEndpointError t n) + 11/15 := by
  obtain ⟨⟨he, _, _⟩, ⟨ho, _, _⟩⟩ := shortcutEndpointChildren t n
  rw [shortcutAbsoluteEndpointError_succ, shortcutAbsoluteEndpointError_succ,
    absoluteError_lift_for_fractional_moment]
  by_cases h : Even (shortcutStep^[t] n)
  · simp only [h, ite_true] at ho
    rw [ite_eq_left h, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    exact sqrt_endpoint_branch_bound (shortcutAbsoluteEndpointError_nonneg t n)
  · simp only [h, ite_false] at he
    rw [ite_eq_right h, ite_eq_left he, add_comm]
    exact sqrt_endpoint_branch_bound (shortcutAbsoluteEndpointError_nonneg t n)

/-- The square-root moment is bounded uniformly in the shortcut clock. -/
theorem shortcut_fullDyadic_sqrt_absoluteEndpointError_sum_le (t : ℕ) :
    (∑ i ∈ range (2^t), Real.sqrt (shortcutAbsoluteEndpointError t (i+1))) ≤ 11*(2 : ℝ)^t := by
  induction t with
  | zero =>
    simp [shortcutAbsoluteEndpointError, shortcutNormalizedEndpointError,
      shortcutEndpointScore, shortcutOddCount]
  | succ t ih =>
    let f (n : ℕ) := Real.sqrt (shortcutAbsoluteEndpointError (t+1) n)
    have hsplit : (∑ i ∈ range (2^(t+1)), f (i+1)) =
        ∑ i ∈ range (2^t), (f (i+1)+f (i+1+2^t)) := by
      rw [pow_succ, Nat.mul_two, sum_range_add, sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [show 2^t+i+1=i+1+2^t by omega]
    change (∑ i ∈ range (2^(t+1)), f (i+1)) ≤ _
    rw [hsplit]
    calc
      _ ≤ ∑ i ∈ range (2^t), ((29/15)*Real.sqrt (shortcutAbsoluteEndpointError t (i+1)) + 11/15) :=
        sum_le_sum (fun i _ => sqrt_absoluteError_children_le t (i+1))
      _ = (29/15)*(∑ i ∈ range (2^t), Real.sqrt (shortcutAbsoluteEndpointError t (i+1))) +
          (2 : ℝ)^t*(11/15) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := by
        rw [pow_succ (2 : ℝ)]
        have h := mul_le_mul_of_nonneg_left ih (by norm_num : 0 ≤ (29/15 : ℝ))
        linarith only [h]

#print axioms shortcutAbsoluteEndpointError_succ
#print axioms shortcutAbsoluteEndpointError_nonneg
#print axioms shortcut_fullDyadic_sqrt_absoluteEndpointError_sum_le

end CollatzConjecture
