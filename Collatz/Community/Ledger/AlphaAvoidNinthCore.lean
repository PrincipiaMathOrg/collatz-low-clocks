import Mathlib
import Collatz.Community.Ledger.AlphaAvoidEighthCore

/- Alpha-avoidance, ninth staged slice
(part lean-38b23be1b413). Staged-remainder
claiming under clean-pool exhaustion disclosed;
no buyer claim.

Required values at more scales, powers of three
vanish mod 81 from exponent four, deficit ratio
at doubly shifted scale, slope gap scaling.

AlphaAvoid remains explicit hypothesis, NOT a
theorem about actual alpha', beta, or Q0.
NOT established: ALPHA-AVOID, identification,
row-314 transfer, either open step.
Collatz is not proved. -/

namespace CollatzConjecture.AlphaAvoidNinthCore

open CollatzConjecture.AlphaAvoidCore
open CollatzConjecture.AlphaAvoidFifthCore
open CollatzConjecture.AlphaAvoidSixthCore
open CollatzConjecture.AlphaAvoidSeventhCore
open CollatzConjecture.AlphaAvoidEighthCore

/-- Required supply at more scales exact. -/
theorem required_more_scales_nine :
    417 * (2000 : ℝ) / 1000 = 834
      ∧ 417 * (250 : ℝ) / 1000 = 417 / 4
      ∧ 417 * (100000 : ℝ) / 1000 = 41700 := by
  norm_num

/-- Powers of three vanish mod 81 from exponent
four. -/
theorem pow_three_mod81 {t : ℕ} (ht : 4 ≤ t) :
    3 ^ t % 81 = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [pow_add]
  show (81 * 3 ^ s) % 81 = 0
  rw [Nat.mul_comm]
  exact Nat.mul_mod_left (3 ^ s) 81

/-- Deficit ratio floor at doubly shifted scale. -/
theorem deficit_ratio_shift2000 {a b : ℝ}
    (supply : ℕ → ℝ)
    (hs : ∀ k : ℕ, supply k ≤ a * k + b) (k : ℕ) :
    417 / 1000 - a - b / ((k + 2000 : ℕ) : ℝ)
      ≤ (417 * ((k + 2000 : ℕ) : ℝ) / 1000
          - supply (k + 2000))
        / ((k + 2000 : ℕ) : ℝ) :=
  deficit_ratio_ge supply hs (by omega)

/-- Slope gap scales linearly with horizon. -/
theorem slope_gap_scaled {a : ℝ}
    (ha : a < 417 / 1000) {k : ℕ} (hk : 0 < k) :
    (0 : ℝ) < k * (417 / 1000 - a) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  exact mul_pos hk' (slope_gap_pos ha)

/-- Required rate exceeds any sub-rate at unit
scale by the exact gap. -/
theorem required_subrate_gap {a : ℝ} :
    417 * (1 : ℝ) / 1000 - a * 1 = 417 / 1000 - a := by
  ring

end CollatzConjecture.AlphaAvoidNinthCore
