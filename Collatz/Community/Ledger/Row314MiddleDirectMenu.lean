import Collatz.Community.Ledger.Row314MiddleRaise
import Collatz.Community.Ledger.Row314RaisedFiveLower

namespace CollatzConjecture.Row314MiddleDirectMenu
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314TwoFamilyIndependentFootprints (Donors)

/-- Preserving only the four physical middle-priced helper progressions
retains the direct comparisons when arbitrary other middle callers are raised. -/
theorem menu {E : ℕ → Prop} {L : ℕ}
    (keep : ∀ b, Row314RaisedFiveLower.MiddleImages b → ¬ Row314MiddleRaise.Promoted E b) :
    Row314RaisedFiveLower.Menu LowDonors Donors grade L
      (Row314TwoFamilyIndependentFootprints.weight L) (Row314MiddleRaise.weight E L) := by
  constructor
  · exact Row314TwoFamilyLower.menu (fun _ h => Row314CarrySixShield.direct h)
      (fun _ h => Or.inr (Or.inr h))
  · intro b _ off
    exact (Row314MiddleRaise.weight_eq (fun h => off h.1) L).le
  · intro b _ _ covered
    apply (Row314MiddleRaise.weight_eq ?_ L).le
    rcases covered with a|m
    · exact fun h => h.2.2.2.1 (Or.inl a)
    · exact keep _ m
  · intro b _ _
    exact Row314MiddleRaise.weight_le E L b

#print axioms menu
end CollatzConjecture.Row314MiddleDirectMenu
