import Collatz.Community.Ledger.TwoBlockWords

namespace CollatzConjecture.TwoBlockWords

/-- The denominator times the carry of a repeated block followed by one closing word. -/
theorem repeat_suffix_cross_identity (u v : List ℕ) (m : ℕ) :
    cycleDenominator u * (wordNumerator (blockPow u m ++ v) : ℤ) -
        (wordNumerator u : ℤ) * cycleDenominator (blockPow u m ++ v) =
      -(((2 : ℤ) ^ u.sum) ^ m * crossTerm u v) := by
  have one : blockPow v 1 = v := by simp [blockPow]
  have hn := wordNumerator_two_blocks u v m 1
  have hd := cycleDenominator_two_blocks u v m 1
  simp only [one, pow_one] at hn hd
  rw [hn, hd]
  have h := geom u m
  simp only [crossTerm, cycleDenominator] at h ⊢
  linear_combination (3 ^ v.length : ℤ) * h

/-- An integral root forces divisibility by the single boundary determinant. -/
theorem dvd_crossTerm_of_integral_repeat_suffix (u v : List ℕ) (m : ℕ)
    (hd : 0 < cycleDenominator (blockPow u m ++ v))
    (hden : (cycleRoot (blockPow u m ++ v)).den = 1) :
    cycleDenominator (blockPow u m ++ v) ∣ crossTerm u v := by
  have hn := dvd_of_den_eq_one _ hd hden
  have hs : cycleDenominator (blockPow u m ++ v) ∣
      (wordNumerator u : ℤ) * cycleDenominator (blockPow u m ++ v) := dvd_mul_left _ _
  have h := dvd_sub (Dvd.dvd.mul_left hn (cycleDenominator u)) hs
  rw [repeat_suffix_cross_identity] at h
  have hc : IsCoprime (cycleDenominator (blockPow u m ++ v)) (((2 : ℤ) ^ u.sum) ^ m) :=
    ((isCoprime_two _ hd).pow_right).pow_right
  exact hc.dvd_of_dvd_mul_left (dvd_neg.mp h)

/-- The boundary determinant under concatenation of the closing word. -/
theorem crossTerm_append_right (u v w : List ℕ) :
    crossTerm u (v ++ w) =
      (3 : ℤ) ^ w.length * crossTerm u v + (2 : ℤ) ^ v.sum * crossTerm u w := by
  simp only [crossTerm, cycleDenominator, wordNumerator_append, List.sum_append,
    List.length_append, pow_add]
  push_cast
  ring

end CollatzConjecture.TwoBlockWords

#print axioms CollatzConjecture.TwoBlockWords.repeat_suffix_cross_identity
#print axioms CollatzConjecture.TwoBlockWords.dvd_crossTerm_of_integral_repeat_suffix
#print axioms CollatzConjecture.TwoBlockWords.crossTerm_append_right
