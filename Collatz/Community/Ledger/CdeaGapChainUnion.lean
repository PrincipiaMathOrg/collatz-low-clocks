import Mathlib
import Collatz.Community.Ledger.CdeaGapFamilyWindow

/-! [lean-c] Stage11 for lean-febf58d527c2: chain-window overlap
assembly. Overlapping open windows union into one open interval;
used to assemble run57 chain components and family overlap.
Full delta=4..9 components NOT established. -/
namespace CollatzConjecture.CdeaGap

theorem window_union {lo1 hi1 lo2 hi2 c : ℝ}
    (hlo : lo1 ≤ lo2) (hhi : hi1 ≤ hi2) (hover : lo2 < hi1)
    (hc : (lo1 < c ∧ c < hi1) ∨ (lo2 < c ∧ c < hi2)) :
    lo1 < c ∧ c < hi2 := by
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

theorem chain3_union {lo1 hi1 lo2 hi2 lo3 hi3 c : ℝ}
    (hlo12 : lo1 ≤ lo2) (hhi12 : hi1 ≤ hi2) (hover12 : lo2 < hi1)
    (hlo23 : lo2 ≤ lo3) (hhi23 : hi2 ≤ hi3) (hover23 : lo3 < hi2)
    (hc : (lo1 < c ∧ c < hi1) ∨ (lo2 < c ∧ c < hi2)
      ∨ (lo3 < c ∧ c < hi3)) :
    lo1 < c ∧ c < hi3 := by
  rcases hc with h | h | h
  · exact window_union hlo12 (le_trans hhi12 hhi23) hover12 (Or.inl h)
  · exact window_union hlo12 (le_trans hhi12 hhi23) hover12 (Or.inr
      ⟨h.1, lt_of_lt_of_le h.2 hhi23⟩)
  · constructor <;> linarith [h.1, h.2]

end CollatzConjecture.CdeaGap
