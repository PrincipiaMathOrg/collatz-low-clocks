import Mathlib
import Collatz.Community.Ledger.AlphaAvoidNinthCore

/- Alpha-avoidance tenth staged slice
(part lean-38b23be1b413). Staged-remainder disclosed.
Required scales, pow three mod 243, deficit shift
4000, slope gap doubled horizon.
AlphaAvoid explicit hypothesis; not established.
Collatz is not proved. -/

namespace CollatzConjecture.AlphaAvoidTenthCore

open CollatzConjecture.AlphaAvoidCore
open CollatzConjecture.AlphaAvoidFifthCore
open CollatzConjecture.AlphaAvoidSixthCore
open CollatzConjecture.AlphaAvoidSeventhCore
open CollatzConjecture.AlphaAvoidEighthCore
open CollatzConjecture.AlphaAvoidNinthCore

theorem required_scales_ten :
    417 * (4000 : ℝ) / 1000 = 1668
      ∧ 417 * (125 : ℝ) / 1000 = 417 / 8 := by
  norm_num

theorem pow_three_mod243 {t : ℕ} (ht : 5 ≤ t) :
    3 ^ t % 243 = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [pow_add]
  show (243 * 3 ^ s) % 243 = 0
  rw [Nat.mul_comm]
  exact Nat.mul_mod_left (3 ^ s) 243

theorem deficit_ratio_shift4000 {a b : ℝ}
    (supply : ℕ → ℝ)
    (hs : ∀ k : ℕ, supply k ≤ a * k + b) (k : ℕ) :
    417 / 1000 - a - b / ((k + 4000 : ℕ) : ℝ)
      ≤ (417 * ((k + 4000 : ℕ) : ℝ) / 1000
          - supply (k + 4000))
        / ((k + 4000 : ℕ) : ℝ) :=
  deficit_ratio_ge supply hs (by omega)

theorem slope_gap_double {a : ℝ} (ha : a < 417 / 1000)
    {k : ℕ} (hk : 0 < k) :
    (0 : ℝ) < (2 * k) * (417 / 1000 - a) := by
  have hk' : (0 : ℝ) < 2 * k := by
    have : (0:ℝ) < k := by exact_mod_cast hk
    linarith
  exact mul_pos hk' (slope_gap_pos ha)

end CollatzConjecture.AlphaAvoidTenthCore
