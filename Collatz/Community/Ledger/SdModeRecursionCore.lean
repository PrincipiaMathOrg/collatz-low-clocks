import Mathlib
/-! # S D mode recursion: generic core
Pool-exhaustion claim of critic-parked lean-db07a15f1c83.
Critic steer: averaged lane, no statement at every Source
parent. Only generic recursion/PSD-style persistence
interfaces. No S/D mode identification, no diagonal PSD
for the actual system, neither open step established. -/
namespace CollatzConjecture.SdModeRecursionCore

/-- Mode recursion with factor at most 1 does not grow. -/
theorem mode_nonincreasing {x : ℕ → ℝ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : ∀ k, 0 ≤ x k) (hrec : ∀ k, x (k+1) ≤ r * x k)
    (k : ℕ) : x (k+1) ≤ x k := by
  have h : r * x k ≤ 1 * x k :=
    mul_le_mul_of_nonneg_right hr1 (hx k)
  linarith [hrec k, h]

/-- Diagonal quadratic form with nonnegative weights is
nonnegative (PSD persistence model). -/
theorem diag_psd (s : Finset ℕ) {w v : ℕ → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ ∑ i ∈ s, w i * (v i) ^ 2 := by
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (hw i hi) (sq_nonneg _)

/-- Bottom imprint: recursion base value persists under
identity steps. -/
theorem bottom_persists {x : ℕ → ℝ} (h : ∀ k, x (k+1) = x k)
    (k : ℕ) : x k = x 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [h k, ih]

/-- Average does not give every Source parent. -/
theorem average_not_every :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by
  norm_num

end CollatzConjecture.SdModeRecursionCore
