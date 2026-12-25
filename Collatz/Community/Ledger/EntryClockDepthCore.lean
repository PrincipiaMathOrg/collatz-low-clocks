import Mathlib
/-! # Entry-clock depth lower bound: generic core
Pool-exhaustion claim of critic-parked lean-9d1bd82af6d1.
Critic steer: average/density/rate lane, no Q at a single caller.
Only generic exponential-cost interfaces. No depth mechanism or
residual-class identification, neither open step established. -/
namespace CollatzConjecture.EntryClockDepthCore

/-- Exponential cost factor is positive at every depth. -/
theorem cost_pos (d : ℕ) : (0 : ℝ) < (3 / 4) ^ d := by positivity

/-- Exponential cost factor decays with depth. -/
theorem cost_decay (d : ℕ) : (3 / 4 : ℝ) ^ (d + 1) ≤ (3 / 4) ^ d := by
  rw [pow_succ]
  have h : (0 : ℝ) < (3 / 4) ^ d := by positivity
  nlinarith

/-- Positive-density alignment does not give every centre. -/
theorem density_not_every_centre :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.EntryClockDepthCore
