import Mathlib

/-!
# Early halving counts from the minimum are below `2 + 0.6 j`

Rossi n-5f80078fa9 §3: starting at the minimum `m ≥ 100`, `PathAboveMinBound.from_min`
gives `2^(A_(j+1)) m^(j+1) ≤ (3m+1)^(j+1)`, and `A_(j+1) ≥ j + e_j` (all counts `≥ 1`).
From `2^(j + e) m^(j+1) ≤ (3m+1)^(j+1)` we get `5 e < 10 + 3 j`.
Key: `(3m+1)^5 ≤ 256 m^5` for `m ≥ 100`.
-/

namespace CollatzConjecture.EarlyCountBound

theorem poly {m : ℕ} (hm : 100 ≤ m) : (3 * m + 1) ^ 5 ≤ 256 * m ^ 5 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  ring_nf
  have h1 := Nat.zero_le k
  have h2 := Nat.zero_le (k ^ 2)
  have h3 := Nat.zero_le (k ^ 3)
  have h4 := Nat.zero_le (k ^ 4)
  have h5 := Nat.zero_le (k ^ 5)
  omega

theorem count_lt {m j e : ℕ} (hm : 100 ≤ m)
    (h : 2 ^ (j + e) * m ^ (j + 1) ≤ (3 * m + 1) ^ (j + 1)) : 5 * e < 10 + 3 * j := by
  by_contra hc
  push Not at hc
  have h5 : (2 ^ (j + e) * m ^ (j + 1)) ^ 5 ≤ ((3 * m + 1) ^ (j + 1)) ^ 5 :=
    Nat.pow_le_pow_left h 5
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h5
  have hl : 2 ^ (8 * (j + 1) + 2) ≤ 2 ^ ((j + e) * 5) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hr : (3 * m + 1) ^ ((j + 1) * 5) ≤ (256 * m ^ 5) ^ (j + 1) := by
    rw [show (j + 1) * 5 = 5 * (j + 1) by ring, pow_mul]
    exact Nat.pow_le_pow_left (poly hm) _
  have hm5 : 0 < m ^ ((j + 1) * 5) := by positivity
  have e1 : 2 ^ (8 * (j + 1) + 2) * m ^ ((j + 1) * 5) ≤
      2 ^ ((j + e) * 5) * m ^ ((j + 1) * 5) := Nat.mul_le_mul_right _ hl
  have e2 : 2 ^ (8 * (j + 1) + 2) * m ^ ((j + 1) * 5) = 4 * (256 * m ^ 5) ^ (j + 1) := by
    rw [mul_pow, pow_add, pow_mul, ← pow_mul m 5, mul_comm 5 (j + 1)]
    norm_num; ring
  have e3 : 0 < (256 * m ^ 5) ^ (j + 1) := by positivity
  omega

end CollatzConjecture.EarlyCountBound
