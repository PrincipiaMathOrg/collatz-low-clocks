import Mathlib.Tactic

namespace CollatzConjecture.MarginalsSignCountermodel

/-- Signed resonant sum against the fixed sign pattern
`(+1, +1, -1, -1)`. -/
def signedSum (c : Fin 4 → ℚ) : ℚ :=
  c 0 + c 1 - c 2 - c 3

/-- Countermodel: three coefficient assignments with identical
multiset of values (hence identical unsigned marginals), identical
mean `0`, and identical Parseval sum, whose signed sums are
`2`, `0`, and `-2` respectively.  Therefore no functional of the
unsigned marginal / mean / Parseval data alone determines the
sign of the signed sum: signed cancellation is genuinely extra
information. -/
theorem marginals_cannot_determine_sign :
    ∃ c d e : Fin 4 → ℚ,
      (∀ i, ∃ j, c i = d j) ∧ (∀ i, ∃ j, c i = e j) ∧
      ∑ i, c i = 0 ∧ ∑ i, d i = 0 ∧ ∑ i, e i = 0 ∧
      ∑ i, (c i) ^ 2 = ∑ i, (d i) ^ 2 ∧
      ∑ i, (c i) ^ 2 = ∑ i, (e i) ^ 2 ∧
      signedSum c = 2 ∧ signedSum e = 0 ∧ signedSum d = -2 := by
  refine ⟨![1/2, 1/2, -1/2, -1/2], ![-1/2, -1/2, 1/2, 1/2],
    ![1/2, -1/2, 1/2, -1/2], ?_, ?_,
    by norm_num [Fin.sum_univ_four], by norm_num [Fin.sum_univ_four],
    by norm_num [Fin.sum_univ_four], by norm_num [Fin.sum_univ_four],
    by norm_num [Fin.sum_univ_four], by norm_num [signedSum],
    by norm_num [signedSum], by norm_num [signedSum]⟩
  · intro i
    fin_cases i
    · exact ⟨2, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  · intro i
    fin_cases i
    · exact ⟨0, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨3, by norm_num⟩

end CollatzConjecture.MarginalsSignCountermodel
