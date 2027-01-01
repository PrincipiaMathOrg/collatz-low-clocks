import Mathlib

/-!
X-coordinate sqrt drift bound conditional core (part lean-029a95661eb0).
Chain transition hypotheses are explicit: a nonnegative sequence with
one-step drift `a (n+1) <= theta * a n + C`, `theta = 0.96593`, iterates
to the geometric bound; applied to `a n = sqrt |x n|` this is the stated
sqrt-drift form. Definitions of the chain and transition are unproved
inputs. Conditional interface only.
-/

namespace CollatzConjecture.SqrtDriftBound

open Finset

/-- The drift factor from the goal is a strict contraction. -/
theorem theta_lt_one : (96593 : ℝ) / 100000 < 1 := by norm_num

theorem theta_nonneg : (0 : ℝ) ≤ 96593 / 100000 := by norm_num

/-- Iterated drift bound in geometric-sum form. -/
theorem drift_iter (a : ℕ → ℝ) {θ C : ℝ} (hθ : 0 ≤ θ)
    (hstep : ∀ n, a (n + 1) ≤ θ * a n + C) :
    ∀ n, a n ≤ θ ^ n * a 0 + C * ∑ k ∈ Finset.range n, θ ^ k := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
      have h1 : a (m + 1) ≤ θ * (θ ^ m * a 0 + C * ∑ k ∈ Finset.range m, θ ^ k) + C :=
        le_trans (hstep m) (by linarith [mul_le_mul_of_nonneg_left ih hθ])
      rw [Finset.sum_range_succ', pow_succ']
      have hsum : (∑ k ∈ Finset.range m, θ ^ (k + 1))
          = θ * ∑ k ∈ Finset.range m, θ ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hsum]
      simp only [pow_zero]
      linarith [h1]

/-- Crude uniform bound: geometric sum is at most `n` when `θ ≤ 1`. -/
theorem drift_iter_crude (a : ℕ → ℝ) {θ C : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hC : 0 ≤ C) (hstep : ∀ n, a (n + 1) ≤ θ * a n + C) (n : ℕ) :
    a n ≤ θ ^ n * a 0 + C * n := by
  refine le_trans (drift_iter a hθ hstep n) ?_
  have hsum : ∑ k ∈ Finset.range n, θ ^ k ≤ n := by
    calc ∑ k ∈ Finset.range n, θ ^ k
        ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          exact pow_le_one₀ hθ hθ1
      _ = n := by simp
  have := mul_le_mul_of_nonneg_left hsum hC
  linarith

/-- Sqrt form: a one-step sqrt drift bound squares to an `|x|` bound. -/
theorem sqrt_drift_sq {x x' θ C : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (h : Real.sqrt |x'| ≤ θ * Real.sqrt |x| + C) :
    |x'| ≤ (θ * Real.sqrt |x| + C) ^ 2 := by
  have hnn : 0 ≤ θ * Real.sqrt |x| + C :=
    add_nonneg (mul_nonneg hθ (Real.sqrt_nonneg _)) hC
  calc |x'| = (Real.sqrt |x'|) ^ 2 := (Real.sq_sqrt (abs_nonneg x')).symm
    _ ≤ (θ * Real.sqrt |x| + C) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

end CollatzConjecture.SqrtDriftBound
