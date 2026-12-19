import Collatz.Community.Ledger.TriplingLowerFirstDepthZeroFrontier

namespace CollatzConjecture.CentreZeroDropUnique

/-- The second centre input `c_1 = 3785` is odd, so the odd count reaches
one already at depth two: `c_0 = 7570` is even, `c_1 = 3785` is odd. -/
theorem oddCount_two : shortcutOddCount 2 7570 = 1 := by decide

/-- The odd count along the centre orbit is positive at every depth at
least two, by additivity (`shortcutOddCount_add`) over the depth-two prefix. -/
theorem oddCount_pos_of_ge_two {k : ℕ} (hk : 2 ≤ k) :
    0 < shortcutOddCount k 7570 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = 2 + d := ⟨k - 2, by omega⟩
  rw [shortcutOddCount_add, oddCount_two]
  omega

/-- The zero odd count occurs only at depths zero and one: the `k = 1`
drop of `MovedCentrePerturbation.perturb_one` is the unique positive-depth
zero-slope prefix of the centre `7570`. -/
theorem oddCount_eq_zero_iff {k : ℕ} :
    shortcutOddCount k 7570 = 0 ↔ k ≤ 1 := by
  constructor
  · intro h
    by_contra hgt
    push_neg at hgt
    have hpos := oddCount_pos_of_ge_two hgt
    omega
  · intro hk
    interval_cases k <;> decide

/-- Uniqueness form: for `k ≥ 1`, a zero odd count forces `k = 1`. -/
theorem unique_zero {k : ℕ} (hk : 1 ≤ k)
    (h : shortcutOddCount k 7570 = 0) : k = 1 := by
  have hle := oddCount_eq_zero_iff.mp h
  omega

/-- Every moved centre at depth `k ≥ 2` carries a genuine ternary slope
factor at least three in `MovedCentrePerturbation.perturb`. -/
theorem slope_ge_three_of_ge_two {k : ℕ} (hk : 2 ≤ k) :
    3 ≤ 3 ^ shortcutOddCount k 7570 := by
  have hpos := oddCount_pos_of_ge_two hk
  calc (3 : ℕ) = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ shortcutOddCount k 7570 :=
        Nat.pow_le_pow_right (by norm_num) hpos

#print axioms oddCount_two
#print axioms oddCount_pos_of_ge_two
#print axioms oddCount_eq_zero_iff
#print axioms unique_zero
#print axioms slope_ge_three_of_ge_two

end CollatzConjecture.CentreZeroDropUnique
