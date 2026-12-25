import Mathlib.Tactic

namespace CollatzConjecture.CycleDenominatorNeOne

private theorem three_pow_mod_eight : ∀ k : ℕ, 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
  intro k
  induction k with
  | zero => left; norm_num
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

/-- A cycle word with `k ≥ 2` odd steps and total halvings `s > k`
never has denominator `2^s - 3^k = 1`.  Hence an integral cycle root
in the classical range `k ≥ 5`, `k < s < 2k` cannot arise from a
unit denominator. -/
theorem cycleDenominator_ne_one {s k : ℕ} (hk : 2 ≤ k) (hks : k < s) :
    (2 : ℤ) ^ s - 3 ^ k ≠ 1 := by
  intro h
  have hs : 3 ≤ s := by omega
  have hnat : 2 ^ s = 3 ^ k + 1 := by
    have h2 : (2 : ℤ) ^ s = 3 ^ k + 1 := by linarith
    exact_mod_cast h2
  have h8 : 2 ^ s % 8 = 0 := by
    obtain ⟨t, ht⟩ : ∃ t : ℕ, s = t + 3 := ⟨s - 3, by omega⟩
    rw [ht, pow_add]
    norm_num [Nat.mul_mod_right]
  have hmod : (3 ^ k + 1) % 8 = 0 := by
    rw [← hnat]; exact h8
  rcases three_pow_mod_eight k with h3 | h3 <;> omega

/-- Corollary in the classical long-word range. -/
theorem cycleDenominator_ne_one_long {s k : ℕ}
    (hk : 5 ≤ k) (h1 : k < s) (_h2 : s < 2 * k) :
    (2 : ℤ) ^ s - 3 ^ k ≠ 1 :=
  cycleDenominator_ne_one (by omega) h1

end CollatzConjecture.CycleDenominatorNeOne
