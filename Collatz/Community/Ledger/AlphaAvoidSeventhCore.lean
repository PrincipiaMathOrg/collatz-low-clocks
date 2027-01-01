import Mathlib
import Collatz.Community.Ledger.AlphaAvoidSixthCore

/- Alpha-avoidance, seventh staged slice
(part lean-38b23be1b413). Critic steer disclosed:
staged-remainder claiming under clean-pool exhaustion;
no buyer claim.

Deficit at doubled scale, exact-slope nonpositive
intercept ceiling, per-scale deficit ratio floor,
required values at thousand scales, and powers of
three vanish mod 9 from exponent two.

AlphaAvoid remains an explicit hypothesis predicate,
NOT a theorem about actual alpha', beta, or Q0.
NOT established: ALPHA-AVOID itself, identification,
row-314 transfer, discharge of either open step.
Collatz is not proved. -/

namespace CollatzConjecture.AlphaAvoidSeventhCore

open CollatzConjecture.AlphaAvoidCore
open CollatzConjecture.AlphaAvoidFifthCore
open CollatzConjecture.AlphaAvoidSixthCore

/-- Required supply at thousand scales is exact. -/
theorem required_thousand :
    417 * (1000 : ℝ) / 1000 = 417
      ∧ 417 * (2000 : ℝ) / 1000 = 834 := by
  norm_num

/-- Deficit of sub-rate affine supply at shifted
scale grows with the shifted linear term. -/
theorem affine_deficit_shift {a b : ℝ}
    (supply : ℕ → ℝ)
    (hs : ∀ k : ℕ, supply k ≤ a * k + b) (k : ℕ) :
    (417 / 1000 - a) * ((k + 1000 : ℕ) : ℝ) - b
      ≤ 417 * ((k + 1000 : ℕ) : ℝ) / 1000
        - supply (k + 1000) :=
  affine_deficit_ge supply hs (k + 1000)

/-- At exact required slope with nonpositive
intercept, supply never exceeds required. -/
theorem exact_slope_nonpos_intercept_le {b : ℝ}
    (hb : b ≤ 0) (supply : ℕ → ℝ)
    (hs : ∀ k : ℕ, supply k ≤ 417 * k / 1000 + b)
    (k : ℕ) :
    supply k ≤ 417 * k / 1000 := by
  have := hs k
  linarith

/-- Per-scale deficit ratio floor for sub-rate
affine supply at positive scale. -/
theorem deficit_ratio_ge {a b : ℝ} (supply : ℕ → ℝ)
    (hs : ∀ k : ℕ, supply k ≤ a * k + b)
    {k : ℕ} (hk : 0 < k) :
    417 / 1000 - a - b / k
      ≤ (417 * k / 1000 - supply k) / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := affine_deficit_ge supply hs k
  rw [le_div_iff₀ hk']
  have heq : (417 / 1000 - a - b / (k : ℝ)) * k
      = (417 / 1000 - a) * k - b := by
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hk')]
  rw [heq]
  exact h

/-- Powers of three vanish mod 9 from exponent two:
height-only data at level at least two is invisible
mod 9. -/
theorem pow_three_mod9 {t : ℕ} (ht : 2 ≤ t) :
    3 ^ t % 9 = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [pow_add]
  show (9 * 3 ^ s) % 9 = 0
  rw [Nat.mul_comm]
  exact Nat.mul_mod_left (3 ^ s) 9

end CollatzConjecture.AlphaAvoidSeventhCore
