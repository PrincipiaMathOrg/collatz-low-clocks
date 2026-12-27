import Mathlib

/-!
# Cycles of length five

If `3x_i + 1 = 2^(a_i) x_(i+1)` (indices mod 5) with all `x_i ≥ 1`, `a_i ≥ 1`, then all
`x_i = 1`. Proof: product bound `∑ a_i ≤ 10`, then the cycle equation
`2^K x = 243x + 81 + 27·2^a + 9·2^(a+b) + 3·2^(a+b+c) + 2^(a+b+c+d)` case by case.
-/

namespace CollatzConjecture.CycleLengthFive

set_option maxHeartbeats 16000000 in
theorem five_cycle {x y z w v a b c d e : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hw : 1 ≤ w) (hv : 1 ≤ v) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (h1 : 3 * x + 1 = 2 ^ a * y) (h2 : 3 * y + 1 = 2 ^ b * z) (h3 : 3 * z + 1 = 2 ^ c * w)
    (h4 : 3 * w + 1 = 2 ^ d * v) (h5 : 3 * v + 1 = 2 ^ e * x) :
    x = 1 ∧ y = 1 ∧ z = 1 ∧ w = 1 ∧ v = 1 := by
  have hp : (3 * x + 1) * (3 * y + 1) * (3 * z + 1) * (3 * w + 1) * (3 * v + 1) =
      2 ^ (a + b + c + d + e) * (x * y * z * w * v) := by
    rw [h1, h2, h3, h4, h5, pow_add, pow_add, pow_add, pow_add]; ring
  have hle : (3 * x + 1) * (3 * y + 1) * (3 * z + 1) * (3 * w + 1) * (3 * v + 1) ≤
      (4 * x) * (4 * y) * (4 * z) * (4 * w) * (4 * v) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
      (by omega)) (by omega)) (by omega)
  have hxyz : 0 < x * y * z * w * v := by positivity
  have hK : 2 ^ (a + b + c + d + e) ≤ 1024 := by
    have : 2 ^ (a + b + c + d + e) * (x * y * z * w * v) ≤ 1024 * (x * y * z * w * v) := by
      rw [← hp]
      calc _ ≤ (4 * x) * (4 * y) * (4 * z) * (4 * w) * (4 * v) := hle
        _ = 1024 * (x * y * z * w * v) := by ring
    exact le_of_mul_le_mul_right this hxyz
  have hs : a + b + c + d + e ≤ 10 := by
    by_contra h
    push Not at h
    have : 2 ^ 11 ≤ 2 ^ (a + b + c + d + e) := Nat.pow_le_pow_right (by norm_num) h
    norm_num at this; omega
  have heq : 2 ^ (a + b + c + d + e) * x = 243 * x + 81 + 27 * 2 ^ a + 9 * 2 ^ (a + b) +
      3 * 2 ^ (a + b + c) + 2 ^ (a + b + c + d) := by
    zify at h1 h2 h3 h4 h5 ⊢
    linear_combination (-81 : ℤ) * h1 + (-27 * (2 : ℤ) ^ a) * h2 +
      (-9 * ((2 : ℤ) ^ a * 2 ^ b)) * h3 + (-3 * ((2 : ℤ) ^ a * 2 ^ b * 2 ^ c)) * h4 +
      (-((2 : ℤ) ^ a * 2 ^ b * 2 ^ c * 2 ^ d)) * h5
  clear hp hle hK hxyz
  have ha' : a ≤ 6 := by omega
  have hb' : b ≤ 7 - a := by omega
  have hc' : c ≤ 8 - a - b := by omega
  have hd' : d ≤ 9 - a - b - c := by omega
  have he' : e ≤ 10 - a - b - c - d := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    interval_cases e <;> omega

end CollatzConjecture.CycleLengthFive
