import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-!
# The tower core of the dyadic lift (m-7b2ee6b43fc2, n-dbd6af5033 §3)

For `w = 2^(3m) s - 1`: `T^(3m) w = 3^(3m) s - 1` and `T^(3m)(9w+2) = 9·3^(2m) s - 7`
(`T = shortcutStep`). The second arm runs on the 2-adic cycle `-7 → -10 → -5`:
`T^3(8x - 7) = 9x - 7`.
-/

namespace CollatzConjecture.DyadicLiftTowerCore


open CollatzConjecture

theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

/-- `T^a (2^a s - 1) = 3^a s - 1` for `s ≥ 1`. -/
theorem iterate_pow_two_sub_one : ∀ (a s : ℕ), 1 ≤ s →
    shortcutStep^[a] (2 ^ a * s - 1) = 3 ^ a * s - 1
  | 0, s, _ => by simp
  | a + 1, s, hs => by
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have hpos : 2 ≤ 2 ^ (a + 1) * s := by rw [pow_succ]; nlinarith
    have hstep : shortcutStep (2 ^ (a + 1) * s - 1) = 2 ^ a * (3 * s) - 1 := by
      have e : 2 ^ (a + 1) * s = 2 * (2 ^ a * s) := by ring
      have hN : 1 ≤ 2 ^ a * s := by nlinarith
      rw [e, show 2 ^ a * (3 * s) = 3 * (2 ^ a * s) by ring]
      generalize 2 ^ a * s = N at hN ⊢
      rw [step_odd (by omega)]
      omega
    rw [Function.iterate_succ_apply, hstep, iterate_pow_two_sub_one a (3 * s) (by omega)]
    rw [pow_succ]; ring_nf

/-- One lap of the cycle `-7 → -10 → -5`: `T^3 (8x - 7) = 9x - 7` for `x ≥ 1`. -/
theorem iterate_three (x : ℕ) (hx : 1 ≤ x) : shortcutStep^[3] (8 * x - 7) = 9 * x - 7 := by
  have a1 : shortcutStep (8 * x - 7) = 12 * x - 10 := by rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (12 * x - 10) = 6 * x - 5 := by rw [step_even (by omega)]; omega
  have a3 : shortcutStep (6 * x - 5) = 9 * x - 7 := by rw [step_odd (by omega)]; omega
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
  rw [a1, a2, a3]

/-- `T^(3m) (8^m y - 7) = 9^m y - 7` for `y ≥ 1`. -/
theorem iterate_cycle : ∀ (m y : ℕ), 1 ≤ y →
    shortcutStep^[3 * m] (8 ^ m * y - 7) = 9 ^ m * y - 7
  | 0, y, _ => by simp
  | m + 1, y, hy => by
    have h8 : 1 ≤ 8 ^ m := Nat.one_le_pow _ _ (by norm_num)
    rw [show 3 * (m + 1) = 3 * m + 3 by ring, Function.iterate_add_apply,
      show 8 ^ (m + 1) * y = 8 * (8 ^ m * y) by ring, iterate_three _ (by nlinarith),
      show 9 * (8 ^ m * y) = 8 ^ m * (9 * y) by ring, iterate_cycle m (9 * y) (by omega)]
    rw [pow_succ]; ring_nf

/-- The two arms of the tower core: `w = 2^(3m) s - 1` and `9w + 2`. -/
theorem tower_core (m s : ℕ) (hs : 1 ≤ s) :
    shortcutStep^[3 * m] (2 ^ (3 * m) * s - 1) = 3 ^ (3 * m) * s - 1 ∧
    shortcutStep^[3 * m] (9 * (2 ^ (3 * m) * s - 1) + 2) = 9 * 3 ^ (2 * m) * s - 7 := by
  refine ⟨iterate_pow_two_sub_one _ _ hs, ?_⟩
  have h1 : 1 ≤ 2 ^ (3 * m) * s := Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : 9 * (2 ^ (3 * m) * s - 1) + 2 = 8 ^ m * (9 * s) - 7 := by
    rw [show (8 : ℕ) ^ m = 2 ^ (3 * m) by rw [pow_mul]; norm_num,
      show 2 ^ (3 * m) * (9 * s) = 9 * (2 ^ (3 * m) * s) by ring]
    generalize 2 ^ (3 * m) * s = N at h1 ⊢
    omega
  rw [e, iterate_cycle m (9 * s) (by omega),
    show (9 : ℕ) ^ m = 3 ^ (2 * m) by rw [pow_mul]; norm_num]
  ring_nf

end CollatzConjecture.DyadicLiftTowerCore
