import Mathlib

/-!
# Cycles of length four

If `3x+1 = 2^a y`, `3y+1 = 2^b z`, `3z+1 = 2^c w`, `3w+1 = 2^d x` with all variables `≥ 1`
then `x = y = z = w = 1`.
Proof: the product bound gives `a+b+c+d ≤ 8`; the cycle equation
`2^(a+b+c+d) x = 81x + 27 + 9·2^a + 3·2^(a+b) + 2^(a+b+c)` is checked case by case.
-/

namespace CollatzConjecture.CycleLengthFour

set_option maxHeartbeats 8000000 in
theorem four_cycle {x y z w a b c d : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h1 : 3 * x + 1 = 2 ^ a * y) (h2 : 3 * y + 1 = 2 ^ b * z) (h3 : 3 * z + 1 = 2 ^ c * w)
    (h4 : 3 * w + 1 = 2 ^ d * x) :
    x = 1 ∧ y = 1 ∧ z = 1 ∧ w = 1 := by
  have hp : (3 * x + 1) * (3 * y + 1) * (3 * z + 1) * (3 * w + 1) =
      2 ^ (a + b + c + d) * (x * y * z * w) := by
    rw [h1, h2, h3, h4, pow_add, pow_add, pow_add]; ring
  have hle : (3 * x + 1) * (3 * y + 1) * (3 * z + 1) * (3 * w + 1) ≤
      (4 * x) * (4 * y) * (4 * z) * (4 * w) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
  have hxyz : 0 < x * y * z * w := by positivity
  have hK : 2 ^ (a + b + c + d) ≤ 256 := by
    have : 2 ^ (a + b + c + d) * (x * y * z * w) ≤ 256 * (x * y * z * w) := by
      rw [← hp]
      calc _ ≤ (4 * x) * (4 * y) * (4 * z) * (4 * w) := hle
        _ = 256 * (x * y * z * w) := by ring
    exact le_of_mul_le_mul_right this hxyz
  have hs : a + b + c + d ≤ 8 := by
    by_contra h
    push Not at h
    have : 2 ^ 9 ≤ 2 ^ (a + b + c + d) := Nat.pow_le_pow_right (by norm_num) h
    norm_num at this; omega
  have heq : 2 ^ (a + b + c + d) * x =
      81 * x + 27 + 9 * 2 ^ a + 3 * 2 ^ (a + b) + 2 ^ (a + b + c) := by
    zify at h1 h2 h3 h4 ⊢
    linear_combination (-27 : ℤ) * h1 + (-9 * (2 : ℤ) ^ a) * h2 +
      (-3 * ((2 : ℤ) ^ a * 2 ^ b)) * h3 + (-((2 : ℤ) ^ a * 2 ^ b * 2 ^ c)) * h4
  clear hp hle hK hxyz
  have ha5 : a ≤ 5 := by omega
  have hb5 : b ≤ 5 := by omega
  have hc5 : c ≤ 5 := by omega
  have hd5 : d ≤ 5 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

end CollatzConjecture.CycleLengthFour
