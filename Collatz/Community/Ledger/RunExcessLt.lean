import Mathlib

/-!
# The excess at the end of the first run is smaller than the run length

Rossi n-5f80078fa9 §3: start at the minimum `m ≥ 3`, `m + 1 = 2^t b`, `t ≥ 1`, and let the
first run end at `y' ≥ m` with `2^D (y' + 1) = 3^t b + (2^D - 1)`
(`RunRecursion.run_recursion`). Then `D < t`.
Proof: otherwise `4^t m ≤ 2^(t+D) m < 3^t (m + 1)`, but `4^t ≥ 3^t + 3^(t-1)` gives
`4^t m ≥ 3^t (m + 1)` for `m ≥ 3`.
-/

namespace CollatzConjecture.RunExcessLt

theorem four_pow_ge (s : ℕ) : 3 ^ (s + 1) + 3 ^ s ≤ 4 ^ (s + 1) := by
  have h : 3 ^ s ≤ 4 ^ s := Nat.pow_le_pow_left (by norm_num) s
  rw [pow_succ, pow_succ]
  omega

theorem excess_lt {m y' t b D : ℕ} (hm : 3 ≤ m) (ht : 1 ≤ t) (hmb : m + 1 = 2 ^ t * b)
    (hy : m ≤ y') (h : 2 ^ D * (y' + 1) = 3 ^ t * b + (2 ^ D - 1)) : D < t := by
  by_contra hc
  push Not at hc
  have h1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0] at hmb; omega
    · exact h0
  -- 2^D m ≤ 3^t b - 1
  have e1 : 2 ^ D * (m + 1) ≤ 3 ^ t * b + (2 ^ D - 1) := by
    rw [← h]; exact Nat.mul_le_mul_left _ (by omega)
  have e2 : 2 ^ D * m + 1 ≤ 3 ^ t * b := by
    rw [mul_add, mul_one] at e1; omega
  -- multiply by 2^t
  have e3 : 2 ^ t * (2 ^ D * m + 1) ≤ 3 ^ t * (m + 1) := by
    calc 2 ^ t * (2 ^ D * m + 1) ≤ 2 ^ t * (3 ^ t * b) := Nat.mul_le_mul_left _ e2
      _ = 3 ^ t * (2 ^ t * b) := by ring
      _ = 3 ^ t * (m + 1) := by rw [hmb]
  have hD : 2 ^ t ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hc
  have e4 : 4 ^ t * m ≤ 2 ^ t * (2 ^ D * m) := by
    have : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by
      rw [← mul_pow]; norm_num
    rw [this, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [add_comm 1 s] at e3 e4
  have e5 := four_pow_ge s
  have e6 : (3 ^ (s + 1) + 3 ^ s) * m ≤ 4 ^ (s + 1) * m := Nat.mul_le_mul_right _ e5
  have e7 : 3 ^ (s + 1) ≤ 3 ^ s * m := by
    rw [pow_succ]; exact Nat.mul_le_mul_left _ hm
  have e8 : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
  nlinarith

end CollatzConjecture.RunExcessLt
