import Mathlib
import Collatz.Community.Ledger.DyadicLiftTowerCore

/-! # The two arms of the k = 20 helper (n-4e4fd4a4f8)

For the helper `c = 2^F u - 1` (`u = s/9 ≥ 1`, `F = 3t + 1`, `t = m - 7` in the note):
* `T^F c = 3^F u - 1` (the run of odd steps, `DyadicLiftTowerCore.iterate_pow_two_sub_one`);
* `9c - 1 = 2^F (9u) - 10` halves once and then runs on the 2-adic cycle `-5 → -7 → -10`:
  `T^3 (8x - 5) = 9x - 5`, so `T^F (9c - 1) = 9^t (9u) - 5`.
With `s = 9u` these are the states `C = 3^F (s/9) - 1` and `Z = 3^(2m-14) s - 5` of the note. -/

namespace CollatzConjecture.AfterTowerHelperArms


open CollatzConjecture DyadicLiftTowerCore

/-- One lap of the cycle `-5 → -7 → -10`: `T^3 (8x - 5) = 9x - 5` for `x ≥ 1`. -/
theorem iterate_three_five (x : ℕ) (hx : 1 ≤ x) : shortcutStep^[3] (8 * x - 5) = 9 * x - 5 := by
  have a1 : shortcutStep (8 * x - 5) = 12 * x - 7 := by rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (12 * x - 7) = 18 * x - 10 := by rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (18 * x - 10) = 9 * x - 5 := by rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
  rw [a1, a2, a3]

/-- `T^(3t) (8^t y - 5) = 9^t y - 5` for `y ≥ 1`. -/
theorem iterate_cycle_five : ∀ (t y : ℕ), 1 ≤ y →
    shortcutStep^[3 * t] (8 ^ t * y - 5) = 9 ^ t * y - 5
  | 0, y, _ => by simp
  | t + 1, y, hy => by
    have h8 : 1 ≤ 8 ^ t := Nat.one_le_pow _ _ (by norm_num)
    rw [show 3 * (t + 1) = 3 * t + 3 by ring, Function.iterate_add_apply,
      show 8 ^ (t + 1) * y = 8 * (8 ^ t * y) by ring, iterate_three_five _ (by nlinarith),
      show 9 * (8 ^ t * y) = 8 ^ t * (9 * y) by ring, iterate_cycle_five t (9 * y) (by omega)]
    rw [pow_succ]; ring_nf

/-- **Helper arms.** For `c = 2^(3t+1) u - 1`, `u ≥ 1`:
`T^(3t+1) c = 3^(3t+1) u - 1` and `T^(3t+1) (9c - 1) = 9^t (9u) - 5`. -/
theorem helper_arms (t u : ℕ) (hu : 1 ≤ u) :
    shortcutStep^[3 * t + 1] (2 ^ (3 * t + 1) * u - 1) = 3 ^ (3 * t + 1) * u - 1 ∧
    shortcutStep^[3 * t + 1] (9 * (2 ^ (3 * t + 1) * u - 1) - 1) = 9 ^ t * (9 * u) - 5 := by
  refine ⟨iterate_pow_two_sub_one _ _ hu, ?_⟩
  have h8 : 1 ≤ 8 ^ t := Nat.one_le_pow _ _ (by norm_num)
  have e8 : (2 : ℕ) ^ (3 * t + 1) = 2 * 8 ^ t := by
    rw [pow_succ, pow_mul]; norm_num; ring
  have hN : 1 ≤ 8 ^ t * u := by nlinarith
  have e : 9 * (2 ^ (3 * t + 1) * u - 1) - 1 = 2 * (8 ^ t * (9 * u)) - 10 := by
    rw [e8, show 2 * 8 ^ t * u = 2 * (8 ^ t * u) by ring,
      show 8 ^ t * (9 * u) = 9 * (8 ^ t * u) by ring]
    generalize 8 ^ t * u = N at hN ⊢
    omega
  have h1 : shortcutStep (2 * (8 ^ t * (9 * u)) - 10) = 8 ^ t * (9 * u) - 5 := by
    have : 9 ≤ 8 ^ t * (9 * u) := by nlinarith
    rw [step_even (by omega)]; omega
  rw [e, Function.iterate_succ_apply, h1,
    iterate_cycle_five t (9 * u) (by omega)]

end CollatzConjecture.AfterTowerHelperArms
