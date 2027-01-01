import Mathlib

/-!
# Excess below three fifths of the run length for large minima

Rossi n-5f80078fa9 §3 (larger primes): if `2^(D+t) m < 3^t (m+1)` (the first-run inequality
from `y' ≥ m`, see `RunExcessLt`), `m ≥ 100` and `t ≥ 1`, then `5 D < 3 t`.
Key estimate: `243 (m+1)^5 ≤ 256 m^5` for `m ≥ 100` (`(1.01)^5 < 256/243`).
-/

namespace CollatzConjecture.RunExcessThreeFifths

theorem poly {m : ℕ} (hm : 100 ≤ m) : 243 * (m + 1) ^ 5 ≤ 256 * m ^ 5 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  ring_nf
  have h1 := Nat.zero_le k
  have h2 := Nat.zero_le (k ^ 2)
  have h3 := Nat.zero_le (k ^ 3)
  have h4 := Nat.zero_le (k ^ 4)
  have h5 := Nat.zero_le (k ^ 5)
  omega

theorem excess_lt {m t D : ℕ} (hm : 100 ≤ m) (ht : 1 ≤ t)
    (h : 2 ^ (D + t) * m < 3 ^ t * (m + 1)) : 5 * D < 3 * t := by
  by_contra hc
  push Not at hc
  have h5 : (2 ^ (D + t) * m) ^ 5 < (3 ^ t * (m + 1)) ^ 5 :=
    Nat.pow_lt_pow_left h (by norm_num)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at h5
  have hl : 2 ^ (8 * t) ≤ 2 ^ ((D + t) * 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h8 : (2 : ℕ) ^ (8 * t) = 256 ^ t := by rw [pow_mul]; norm_num
  have h3 : (3 : ℕ) ^ (t * 5) = 243 ^ t := by rw [mul_comm, pow_mul]; norm_num
  rw [h8] at hl
  rw [h3] at h5
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hp := poly hm
  have hs : 243 ^ s ≤ 256 ^ s := Nat.pow_le_pow_left (by norm_num) s
  have e1 : 256 ^ (1 + s) * m ^ 5 ≤ 2 ^ ((D + (1 + s)) * 5) * m ^ 5 :=
    Nat.mul_le_mul_right _ hl
  have e2 : 243 ^ (1 + s) * (m + 1) ^ 5 ≤ 256 ^ (1 + s) * m ^ 5 := by
    rw [pow_add, pow_add, pow_one, pow_one]
    calc 243 * 243 ^ s * (m + 1) ^ 5 = 243 ^ s * (243 * (m + 1) ^ 5) := by ring
      _ ≤ 256 ^ s * (256 * m ^ 5) := Nat.mul_le_mul hs hp
      _ = 256 * 256 ^ s * m ^ 5 := by ring
  omega

end CollatzConjecture.RunExcessThreeFifths
