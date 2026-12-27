import Mathlib

/-!
# Cycles of length three

If `3x+1 = 2^a y`, `3y+1 = 2^b z`, `3z+1 = 2^c x` with `x, y, z ≥ 1` and `a, b, c ≥ 1`
then `x = y = z = 1`.
Proof: the product bound `(3x+1)(3y+1)(3z+1) ≤ 64xyz` gives `a+b+c ≤ 6`; the cycle equation
`2^(a+b+c) x = 27x + 9 + 3·2^a + 2^(a+b)` is then checked case by case
(`5x ∈ {19,23,29,31,49}` impossible, `37x = 37` only for `a = b = c = 2`).
-/

namespace CollatzConjecture.CycleLengthThree

theorem three_cycle {x y z a b c : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h1 : 3 * x + 1 = 2 ^ a * y) (h2 : 3 * y + 1 = 2 ^ b * z) (h3 : 3 * z + 1 = 2 ^ c * x) :
    x = 1 ∧ y = 1 ∧ z = 1 := by
  have hp : (3 * x + 1) * (3 * y + 1) * (3 * z + 1) = 2 ^ (a + b + c) * (x * y * z) := by
    rw [h1, h2, h3, pow_add, pow_add]; ring
  have hle : (3 * x + 1) * (3 * y + 1) * (3 * z + 1) ≤ (4 * x) * (4 * y) * (4 * z) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hxyz : 0 < x * y * z := by positivity
  have hK : 2 ^ (a + b + c) ≤ 64 := by
    have : 2 ^ (a + b + c) * (x * y * z) ≤ 64 * (x * y * z) := by
      rw [← hp]
      calc _ ≤ (4 * x) * (4 * y) * (4 * z) := hle
        _ = 64 * (x * y * z) := by ring
    exact le_of_mul_le_mul_right this hxyz
  have hs : a + b + c ≤ 6 := by
    by_contra h
    push Not at h
    have : 2 ^ 7 ≤ 2 ^ (a + b + c) := Nat.pow_le_pow_right (by norm_num) h
    norm_num at this; omega
  have heq : 2 ^ (a + b + c) * x = 27 * x + 9 + 3 * 2 ^ a + 2 ^ (a + b) := by
    zify at h1 h2 h3 ⊢
    linear_combination (-9 : ℤ) * h1 + (-3 * (2 : ℤ) ^ a) * h2 + (-((2 : ℤ) ^ a * 2 ^ b)) * h3
  have ha4 : a ≤ 4 := by omega
  have hb4 : b ≤ 4 := by omega
  have hc4 : c ≤ 4 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

end CollatzConjecture.CycleLengthThree
