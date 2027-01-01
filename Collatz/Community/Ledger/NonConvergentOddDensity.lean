import Collatz.Community.Ledger.NonConvergentWindowRatio

/-!
Odd-step density 5/8 in the windows of `window_ratio`.
`2^k·10000001^e ≤ 30000004^e` forces `5k ≤ 8e`, since `30000004^5 ≤ 2^8·10000001^5`.
-/

namespace CollatzConjecture.NonConvergentOddDensity


open CollatzConjecture Finset

theorem five_le_eight {k e : ℕ} (h : 2 ^ k * 10000001 ^ e ≤ 30000004 ^ e) : 5 * k ≤ 8 * e := by
  by_contra hlt
  have hm : 0 < (10000001 ^ e) ^ 5 := by positivity
  have := calc (30000004 ^ e) ^ 5 = (30000004 ^ 5) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm e 5]
    _ ≤ (2 ^ 8 * 10000001 ^ 5) ^ e := Nat.pow_le_pow_left (by norm_num) e
    _ = 2 ^ (8 * e) * (10000001 ^ e) ^ 5 := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
          mul_comm 5 e]
    _ < 2 ^ (8 * e + 1) * (10000001 ^ e) ^ 5 :=
          Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by norm_num) (by omega)) hm
    _ ≤ 2 ^ (5 * k) * (10000001 ^ e) ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = (2 ^ k * 10000001 ^ e) ^ 5 := by rw [mul_pow, ← pow_mul 2 k 5, mul_comm k 5]
    _ ≤ (30000004 ^ e) ^ 5 := Nat.pow_le_pow_left h 5
  exact lt_irrefl _ this

/-- Past any time, a non-convergent orbit has a point from which every window of `k`
shortcut steps contains at least `5k/8` odd steps. -/
theorem odd_density {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (N : ℕ) :
    ∃ i, N ≤ i ∧ ∀ k, 5 * k ≤ 8 * ∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2 := by
  obtain ⟨i, hi, h⟩ := NonConvergentWindowRatio.window_ratio hn hbad N
  exact ⟨i, hi, fun k => five_le_eight (h k)⟩

end CollatzConjecture.NonConvergentOddDensity
