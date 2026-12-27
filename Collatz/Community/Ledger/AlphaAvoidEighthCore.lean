import Mathlib
import Collatz.Community.Ledger.AlphaAvoidSeventhCore

/- Alpha-avoidance, eighth staged slice
(part lean-38b23be1b413). Staged-remainder
claiming under clean-pool exhaustion disclosed;
no buyer claim.

Required values at further scales, powers of
three vanish mod 27 from exponent three,
deficit ratio at shifted scale, strict
exact-slope ceiling, slope gap positivity.

AlphaAvoid remains explicit hypothesis, NOT a
theorem about actual alpha', beta, or Q0.
NOT established: ALPHA-AVOID, identification,
row-314 transfer, either open step.
Collatz is not proved. -/

namespace CollatzConjecture.AlphaAvoidEighthCore

open CollatzConjecture.AlphaAvoidCore
open CollatzConjecture.AlphaAvoidFifthCore
open CollatzConjecture.AlphaAvoidSixthCore
open CollatzConjecture.AlphaAvoidSeventhCore

/-- Required supply at further scales exact. -/
theorem required_more_scales :
    417 * (10000 : ℝ) / 1000 = 4170
      ∧ 417 * (500 : ℝ) / 1000 = 417 / 2 := by
  norm_num

/-- Powers of three vanish mod 27 from exponent
three. -/
theorem pow_three_mod27 {t : ℕ} (ht : 3 ≤ t) :
    3 ^ t % 27 = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [pow_add]
  show (27 * 3 ^ s) % 27 = 0
  rw [Nat.mul_comm]
  exact Nat.mul_mod_left (3 ^ s) 27

/-- Deficit ratio floor at shifted scale. -/
theorem deficit_ratio_shift {a b : ℝ}
    (supply : ℕ → ℝ)
    (hs : ∀ k : ℕ, supply k ≤ a * k + b) (k : ℕ) :
    417 / 1000 - a - b / ((k + 1000 : ℕ) : ℝ)
      ≤ (417 * ((k + 1000 : ℕ) : ℝ) / 1000
          - supply (k + 1000))
        / ((k + 1000 : ℕ) : ℝ) :=
  deficit_ratio_ge supply hs (by omega)

/-- Exact slope with negative intercept: supply
strictly below required at every scale. -/
theorem exact_slope_neg_intercept_lt {b : ℝ}
    (hb : b < 0) (supply : ℕ → ℝ)
    (hs : ∀ k : ℕ, supply k ≤ 417 * k / 1000 + b)
    (k : ℕ) :
    supply k < 417 * k / 1000 := by
  have := hs k
  linarith

/-- Sub-rate slope gap is positive. -/
theorem slope_gap_pos {a : ℝ} (ha : a < 417 / 1000) :
    (0 : ℝ) < 417 / 1000 - a := by
  linarith

end CollatzConjecture.AlphaAvoidEighthCore
