import Mathlib.Tactic

namespace CollatzConjecture.CycleDenominatorCongruence

private theorem three_pow_mod_eight : ∀ k : ℕ, 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
  intro k
  induction k with
  | zero => left; norm_num
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

/-- Denominator shape exclusion for cycle words: for `s ≥ 3`, `k ≥ 1`,
`D = 2^s - 3^k` is odd, congruent to `5` or `7` mod `8`, hence
`D ≠ 1`, `D ≠ 2`, and a positive denominator is at least `3`. -/
theorem cycleDenominator_shape {s k : ℕ} (hs : 3 ≤ s) (hk : 1 ≤ k) :
    Odd ((2 : ℤ) ^ s - 3 ^ k)
      ∧ (((2 : ℤ) ^ s - 3 ^ k) % 8 = 5 ∨ ((2 : ℤ) ^ s - 3 ^ k) % 8 = 7) := by
  constructor
  · have heven : Even ((2 : ℤ) ^ s) := by
      apply Even.pow_of_ne_zero
      · exact even_two
      · omega
    have hodd : Odd ((3 : ℤ) ^ k) := Odd.pow (by norm_num)
    exact heven.sub_odd hodd
  · have h8 : ((2 : ℤ) ^ s) % 8 = 0 := by
      obtain ⟨t, ht⟩ : ∃ t : ℕ, s = t + 3 := ⟨s - 3, by omega⟩
      rw [ht, pow_add]
      norm_num [Int.mul_emod]
    have h3 : ((3 : ℤ) ^ k) % 8 = 1 ∨ ((3 : ℤ) ^ k) % 8 = 3 := by
      rcases three_pow_mod_eight k with h | h
      · left
        have h' : ((3 ^ k : ℕ) : ℤ) % 8 = 1 := by exact_mod_cast h
        push_cast at h'
        exact h'
      · right
        have h' : ((3 ^ k : ℕ) : ℤ) % 8 = 3 := by exact_mod_cast h
        push_cast at h'
        exact h'
    rcases h3 with h3 | h3 <;> omega

theorem cycleDenominator_ne_two {s k : ℕ} (hs : 3 ≤ s) (hk : 1 ≤ k) :
    (2 : ℤ) ^ s - 3 ^ k ≠ 2 := by
  rcases (cycleDenominator_shape hs hk).2 with h | h <;> omega

theorem cycleDenominator_pos_ge_three {s k : ℕ} (hs : 3 ≤ s) (hk : 1 ≤ k)
    (hpos : 0 < (2 : ℤ) ^ s - 3 ^ k) :
    3 ≤ (2 : ℤ) ^ s - 3 ^ k := by
  obtain ⟨m, hm⟩ := (cycleDenominator_shape hs hk).1
  rcases (cycleDenominator_shape hs hk).2 with h | h <;> omega

end CollatzConjecture.CycleDenominatorCongruence
