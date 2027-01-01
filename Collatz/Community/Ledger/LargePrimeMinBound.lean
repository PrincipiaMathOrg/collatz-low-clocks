import Mathlib

/-!
# Minimum lower bound for a large residual prime

Rossi n-5f80078fa9 §3 (larger primes): from `p^c < 2^D` (`ResidualPrimePowerBound`,
`d ≤ D`), `5 D < 3 t` (`RunExcessThreeFifths`) and `p 2^t ∣ m + 1` one gets
`m + 1 ≥ p 2^t > p^(1 + 5c/3)`, in integers: `p^(3 + 5c) < (m + 1)^3`.
-/

namespace CollatzConjecture.LargePrimeMinBound

theorem bound {p c D t m : ℕ} (hp : 1 ≤ p) (hpc : p ^ c < 2 ^ D) (h5 : 5 * D < 3 * t)
    (hm : p * 2 ^ t ≤ m + 1) : p ^ (3 + 5 * c) < (m + 1) ^ 3 := by
  have e1 : p ^ (5 * c) < 2 ^ (3 * t) := by
    calc p ^ (5 * c) = (p ^ c) ^ 5 := by rw [← pow_mul, mul_comm]
      _ < (2 ^ D) ^ 5 := Nat.pow_lt_pow_left hpc (by norm_num)
      _ = 2 ^ (5 * D) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (3 * t) := Nat.pow_le_pow_right (by norm_num) h5.le
  calc p ^ (3 + 5 * c) = p ^ 3 * p ^ (5 * c) := by rw [pow_add]
    _ < p ^ 3 * 2 ^ (3 * t) := Nat.mul_lt_mul_of_pos_left e1 (by positivity)
    _ = (p * 2 ^ t) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm t 3]
    _ ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left hm 3

end CollatzConjecture.LargePrimeMinBound
