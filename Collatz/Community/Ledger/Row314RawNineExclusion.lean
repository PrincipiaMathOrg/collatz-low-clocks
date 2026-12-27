import Collatz.Community.Ledger.Row314BuyerCrossedExclusion
import Collatz.Community.Ledger.Row314BuyerCrossedBase

namespace CollatzConjecture.Row314RawNineExclusion
open Row314BuyerFootprints (weight)
open Row314TariffBottom (parent)
open Row314BuyerCrossedBase (rowNineIndex row_nine_parent row_nine_donor_phase row_nine_contacts)
open Row314BuyerCrossedExclusion (not_representative not_outstanding)
open TwoHelperBook (B E)

/-- All raw row-nine parameters, conditional only on the actual Buyer comparison.
The two crossed contacts have separate clocks. Eligibility comes from the
donor phase, not from the existential Swapped witness. -/
theorem all_raw {L t : ℕ} (cheap : weight L (E 9 t) < weight L (B 9 t)) :
    ¬Row314TransferComponents.Representative L (parent (rowNineIndex t)) ∧
    ¬Row314CircuitFrontier.Outstanding L (rowNineIndex t) := by
  have link : Row314H2PortBank.Link (parent (rowNineIndex t)) (E 9 t) := by
    rw [row_nine_parent]
    exact Or.inr (row_nine_contacts t)
  have phase := row_nine_donor_phase t
  have e : Row314OrientedBook.Eligible (E 9 t) := Or.inl phase
  rw [←row_nine_parent] at cheap
  exact ⟨not_representative e link cheap, not_outstanding (by omega) (by omega) link cheap⟩

#print axioms all_raw
end CollatzConjecture.Row314RawNineExclusion
