import Mathlib

/-!
# Cycles of length two

If `3 x + 1 = 2^a y` and `3 y + 1 = 2^b x` with `x, y ≥ 1`, then `x = y = 1`.
Proof: `(3x+1)(3y+1) = 2^(a+b) x y` and `9xy < (3x+1)(3y+1) ≤ 16xy` force `2^(a+b) = 16`,
then `7xy = 3x + 3y + 1` forces `x = y = 1`.
-/

namespace CollatzConjecture.CycleLengthTwo

theorem two_cycle {x y a b : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h1 : 3 * x + 1 = 2 ^ a * y)
    (h2 : 3 * y + 1 = 2 ^ b * x) : x = 1 ∧ y = 1 := by
  have hp : (3 * x + 1) * (3 * y + 1) = 2 ^ (a + b) * (x * y) := by
    rw [h1, h2, pow_add]; ring
  have hxy : 0 < x * y := by positivity
  have lo : 9 * (x * y) < 2 ^ (a + b) * (x * y) := by rw [← hp]; nlinarith
  have hi : 2 ^ (a + b) * (x * y) ≤ 16 * (x * y) := by rw [← hp]; nlinarith
  have l2 : 9 < 2 ^ (a + b) := lt_of_mul_lt_mul_right lo (Nat.zero_le _)
  have u2 : 2 ^ (a + b) ≤ 16 := le_of_mul_le_mul_right hi hxy
  have hK : 2 ^ (a + b) = 16 := by
    rcases Nat.lt_or_ge (a + b) 4 with h | h
    · have : 2 ^ (a + b) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this; omega
    · rcases Nat.lt_or_ge (a + b) 5 with h' | h'
      · have : a + b = 4 := by omega
        rw [this]; norm_num
      · have : 2 ^ 5 ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) h'
        norm_num at this; omega
  rw [hK] at hp
  have hx1 : x ≤ 1 := by
    by_contra c; push Not at c; nlinarith
  have hy1 : y ≤ 1 := by
    by_contra c; push Not at c; nlinarith
  omega

end CollatzConjecture.CycleLengthTwo
