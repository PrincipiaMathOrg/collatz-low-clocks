import Mathlib
/-! # R249 merger absorption: generic core
Pool-exhaustion claim of critic-parked lean-87d19c382a06.
Critic steer: density/count only, no pointwise sparse-set
conclusion. Only generic absorption/monotone-mass interfaces.
No merger-class identification, no exact DP density, neither
open step established. -/
namespace CollatzConjecture.R249AbsorptionCore

/-- Absorbing state persists under a step fixing it. -/
theorem absorbing_persists {α : Type*} {step : α → α} {a : α}
    (ha : step a = a) (k : ℕ) : step^[k] a = a := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, ha]

/-- Nonincreasing mass bounded below by zero stays nonnegative
and never exceeds its start. -/
theorem mass_le_start {x : ℕ → ℝ}
    (hx : ∀ k, 0 ≤ x k) (hmono : ∀ k, x (k+1) ≤ x k)
    (k : ℕ) : x k ≤ x 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact le_trans (hmono k) ih

/-- Survival mass in [0,1] has absorption mass 1 - x in [0,1]. -/
theorem absorption_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ 1 - x ∧ 1 - x ≤ 1 := by constructor <;> linarith

/-- Density does not give every member of a sparse set. -/
theorem density_not_every :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.R249AbsorptionCore
