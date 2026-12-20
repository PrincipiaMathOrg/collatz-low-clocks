import Collatz.Community.Ledger.NonConvergentWindowRatio

/-!
Sharper odd-step density for the windows of `window_ratio`: any rational `a/b` with
`30000004^a ≤ 2^b·10000001^a` is a lower bound for `e/k`; with `a/b = 94/149` this gives
density `≥ 0.6308`, against `log 2 / log 3 ≈ 0.63093`.
-/

namespace CollatzConjecture.NonConvergentOddDensitySharp


open CollatzConjecture Finset

theorem mul_le_of_numeric {a b k e : ℕ} (hab : 30000004 ^ a ≤ 2 ^ b * 10000001 ^ a)
    (h : 2 ^ k * 10000001 ^ e ≤ 30000004 ^ e) : a * k ≤ b * e := by
  have h1 : 2 ^ (a * k) * 10000001 ^ (a * e) ≤ 2 ^ (b * e) * 10000001 ^ (a * e) := calc
    2 ^ (a * k) * 10000001 ^ (a * e) = (2 ^ k * 10000001 ^ e) ^ a := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k a, mul_comm e a]
    _ ≤ (30000004 ^ e) ^ a := Nat.pow_le_pow_left h a
    _ = (30000004 ^ a) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm e a]
    _ ≤ (2 ^ b * 10000001 ^ a) ^ e := Nat.pow_le_pow_left hab e
    _ = 2 ^ (b * e) * 10000001 ^ (a * e) := by rw [mul_pow, ← pow_mul, ← pow_mul]
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (Nat.le_of_mul_le_mul_right h1 (by positivity))

theorem numeric : 30000004 ^ 94 ≤ 2 ^ 149 * 10000001 ^ 94 := by norm_num

/-- Past any time, a non-convergent orbit has a point from which every window of `k`
shortcut steps contains at least `94k/149` odd steps. -/
theorem odd_density {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (N : ℕ) :
    ∃ i, N ≤ i ∧ ∀ k, 94 * k ≤ 149 * ∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2 := by
  obtain ⟨i, hi, h⟩ := NonConvergentWindowRatio.window_ratio hn hbad N
  exact ⟨i, hi, fun k => mul_le_of_numeric numeric (h k)⟩

end CollatzConjecture.NonConvergentOddDensitySharp
