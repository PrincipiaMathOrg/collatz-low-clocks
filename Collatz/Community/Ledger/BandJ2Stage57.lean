import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage7
import Collatz.Community.Ledger.BandJ2Stage54

/-! Stage57 lean-282e40ac071f DO NOT SUBMIT until stage56 verdict:
concrete alpha four-regime classification: alpha never equals
32/27, 16/9 or 8/3 (stage54), so exactly the four open regimes
remain. This eliminates the three equality regimes of the
seven-regime abstract classification at concrete alpha.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage57

open BandJ2Stage1 BandJ2Stage7 BandJ2Stage54

theorem alpha_four_regimes {m a : ℕ} :
    ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) < (32/27 : ℝ) ∨
      ((32/27 : ℝ) < ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ∧ ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) < (16/9 : ℝ)) ∨
      ((16/9 : ℝ) < ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ∧ ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) < (8/3 : ℝ)) ∨
      (8/3 : ℝ) < ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) := by
  rcases lt_or_gt_of_ne alpha_ne_thirtytwo_twentysevenths with h1 | h1
  · exact Or.inl h1
  · rcases lt_or_gt_of_ne alpha_ne_sixteen_ninths with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · rcases lt_or_gt_of_ne alpha_ne_eight_thirds with h3 | h3
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
      · exact Or.inr (Or.inr (Or.inr h3))

end BandJ2Stage57
