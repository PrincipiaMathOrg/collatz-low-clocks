import Collatz.Ledger.OddMergerObstruction

namespace CollatzConjecture.FloorMergerClockBound

open Function

/-- A common clock on a full positive arithmetic ray has at least as many
steps as the exponent of the ternary multiplier. -/
theorem grade_le_clock (g t a c : ℕ) (ha : 0 < a) (hc : 0 < c)
    (merge : ∀ n : ℕ, shortcutStep^[t] (a + c * n) =
      shortcutStep^[t] (3 ^ g * (a + c * n) - 1)) :
    g ≤ t := by
  have base : shortcutStep^[t] a = shortcutStep^[t] (3 ^ g * a - 1) := by
    simpa using merge 0
  have pos : 0 < 3 ^ g * a := Nat.mul_pos (by positivity) ha
  have shifted : 3 ^ g * (a + c * 2 ^ t) - 1 =
      (3 ^ g * a - 1) + 2 ^ t * (3 ^ g * c) := by
    rw [show 3 ^ g * (a + c * 2 ^ t) = 3 ^ g * a + 2 ^ t * (3 ^ g * c) by ring]
    omega
  have next := merge (2 ^ t)
  rw [shifted, Nat.mul_comm c (2 ^ t), shortcutIterate_add_pow, shortcutIterate_add_pow,
    base] at next
  have slopes : shortcutSlope t a = shortcutSlope t (3 ^ g * a - 1) * 3 ^ g := by
    apply Nat.eq_of_mul_eq_mul_right hc
    rw [Nat.mul_assoc]
    exact Nat.add_left_cancel next
  have le : 3 ^ g ≤ shortcutSlope t a := by
    rw [slopes]
    exact Nat.le_mul_of_pos_left _ (shortcutSlope_pos _ _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (3 : ℕ))).mp
    (le.trans (shortcutSlope_le_three_pow _ _))

end CollatzConjecture.FloorMergerClockBound

#print axioms CollatzConjecture.FloorMergerClockBound.grade_le_clock
