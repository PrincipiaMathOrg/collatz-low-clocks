import Mathlib

/-!
# The gap `2^K - 3^k = 1` only at `k ≤ 1`

`3^k mod 8 ∈ {1, 3}`, so `2^K = 3^k + 1` forces `2^K mod 8 ∈ {2, 4}`, hence `K ≤ 2` and `k ≤ 1`.
With `OrbitElementUpper` a cycle with gap `2^K - 3^k = 1` has `k ≤ 1`.
-/

namespace CollatzConjecture.GapOneCycle

theorem three_pow_mod_eight (k : ℕ) : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
  induction k with
  | zero => left; norm_num
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

theorem gap_one {K k : ℕ} (h : 2 ^ K = 3 ^ k + 1) : K ≤ 2 ∧ k ≤ 1 := by
  have hK : K ≤ 2 := by
    by_contra hc
    push Not at hc
    have h8 : 8 ∣ 2 ^ K := by
      have : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [this]; exact Nat.pow_dvd_pow 2 hc
    have := three_pow_mod_eight k
    omega
  refine ⟨hK, ?_⟩
  by_contra hc
  push Not at hc
  have h9 : 9 ≤ 3 ^ k := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hc
  have h4 : 2 ^ K ≤ 4 := by
    calc 2 ^ K ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hK
      _ = 4 := by norm_num
  omega

end CollatzConjecture.GapOneCycle
