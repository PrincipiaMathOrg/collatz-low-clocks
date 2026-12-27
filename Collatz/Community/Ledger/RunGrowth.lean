import Mathlib

/-!
# Growth over one run

With `y + 1 = 2^t b`, `b ≥ 1` and `2^D (y' + 1) = 3^t b + (2^D - 1)`
(`RunRecursion.run_recursion`): `y' + 1 ≤ 3^t b`, hence
`2^t (y' + 1) ≤ 3^t (y + 1)` (Rossi n-5f80078fa9 §4: `y_(j+1) + 1 ≤ (3/2)^(t_j) (y_j + 1)`),
and `2^D (y' + 1) < 3^t b + 2^D`.
-/

namespace CollatzConjecture.RunGrowth

theorem le_three_pow {y' t b D : ℕ} (hb : 1 ≤ b)
    (h : 2 ^ D * (y' + 1) = 3 ^ t * b + (2 ^ D - 1)) : y' + 1 ≤ 3 ^ t * b := by
  have h1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have h3 : 1 ≤ 3 ^ t * b := Nat.one_le_iff_ne_zero.2 (by positivity)
  by_contra hc
  push Not at hc
  have : 2 ^ D * (3 ^ t * b + 1) ≤ 2 ^ D * (y' + 1) := Nat.mul_le_mul_left _ hc
  have h4 : 2 ^ D * (3 ^ t * b) ≥ 3 ^ t * b := Nat.le_mul_of_pos_left _ (by positivity)
  rw [mul_add, mul_one] at this
  omega

theorem growth {y y' t b D : ℕ} (hb : 1 ≤ b) (hy : y + 1 = 2 ^ t * b)
    (h : 2 ^ D * (y' + 1) = 3 ^ t * b + (2 ^ D - 1)) : 2 ^ t * (y' + 1) ≤ 3 ^ t * (y + 1) := by
  have := le_three_pow hb h
  calc 2 ^ t * (y' + 1) ≤ 2 ^ t * (3 ^ t * b) := Nat.mul_le_mul_left _ this
    _ = 3 ^ t * (2 ^ t * b) := by ring
    _ = 3 ^ t * (y + 1) := by rw [hy]

theorem lt_add {y' t b D : ℕ} (h : 2 ^ D * (y' + 1) = 3 ^ t * b + (2 ^ D - 1)) :
    2 ^ D * (y' + 1) < 3 ^ t * b + 2 ^ D := by
  have h1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  omega

end CollatzConjecture.RunGrowth
