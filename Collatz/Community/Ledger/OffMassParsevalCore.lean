import Mathlib
/-! # OFF MASS Parseval AVG-P definitions: generic core
Pool-exhaustion claim of critic-parked lean-40e4ba08e9e2.
Critic steer: averaged lane, no statement at every Source parent.
Only generic finite Parseval/cancellation interfaces. No OFF/Phi
identification, neither open step established. -/
namespace CollatzConjecture.OffMassParsevalCore

/-- Finite Parseval energy is nonnegative. -/
theorem energy_nonneg (s : Finset ℕ) (f : ℕ → ℝ) :
    0 ≤ ∑ i ∈ s, (f i) ^ 2 :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

/-- Signed cancellation: absolute sum bounded by sum of absolutes. -/
theorem signed_cancellation (s : Finset ℕ) (f : ℕ → ℝ) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| :=
  Finset.abs_sum_le_sum_abs f s

/-- Averaged rate does not give a pointwise rate. -/
theorem average_not_pointwise :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.OffMassParsevalCore
