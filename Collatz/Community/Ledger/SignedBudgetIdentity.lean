import Mathlib.Tactic

namespace CollatzConjecture
namespace SignedBudgetIdentity

/-- Normalised budget identity: (diag + off)/diag = 1 + off/diag
for diag != 0.  Here diag is the diagonal contribution and off
the signed off-diagonal contribution. -/
theorem budget_eq_one_add {diag off : ℚ} (h : diag ≠ 0) :
    (diag + off) / diag = 1 + off / diag := by
  field_simp

/-- If off/diag <= K then normalised budget <= 1 + K. -/
theorem budget_le_of_off_div_le {diag off K : ℚ} (h : diag ≠ 0)
    (hK : off / diag ≤ K) :
    (diag + off) / diag ≤ 1 + K := by
  rw [budget_eq_one_add h]; linarith

/-- Averaged form over a finset with constant diagonal. -/
theorem averaged_budget_le {ι : Type} {s : Finset ι}
    {off : ι → ℚ} {diag K : ℚ} (h : diag ≠ 0)
    (hK : (∑ i ∈ s, off i) / (s.card * diag) ≤ K)
    (hcard : (s.card : ℚ) ≠ 0) :
    ((s.card * diag) + ∑ i ∈ s, off i) / (s.card * diag) ≤ 1 + K :=
  budget_le_of_off_div_le (mul_ne_zero hcard h) hK

end SignedBudgetIdentity
end CollatzConjecture
