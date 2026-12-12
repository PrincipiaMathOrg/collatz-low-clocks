import Collatz.Community.Ledger.Row314CircuitFrontier
import Collatz.Community.Ledger.Row314BuyerCrossedBase
import Collatz.Community.Ledger.Row314RowNineWideBuyerTier
namespace CollatzConjecture.Row314CircuitTicketNine
open Row314BuyerFootprints (weight)
open Row314TariffBottom (parent)
open Row314BuyerCrossedBase (rowNineIndex row_nine_parent row_nine_donor_phase row_nine_contacts)
open TwoHelperBook (B E)
theorem excluded (L v : ℕ) :
    let t := Row314RowNineWideBuyerTier.parameter v
    ¬Row314TransferComponents.Representative L (parent (rowNineIndex t)) ∧
    ¬Row314CircuitFrontier.Outstanding L (rowNineIndex t) := by
  let t := Row314RowNineWideBuyerTier.parameter v
  change ¬Row314TransferComponents.Representative L (parent (rowNineIndex t)) ∧
    ¬Row314CircuitFrontier.Outstanding L (rowNineIndex t)
  have link : Row314H2PortBank.Link (parent (rowNineIndex t)) (E 9 t) := by
    rw [row_nine_parent]
    exact Or.inr (row_nine_contacts t)
  have phase := row_nine_donor_phase t
  have eligible : Row314OrientedBook.Eligible (E 9 t) := Or.inl phase
  have price : weight L (E 9 t) < weight L (parent (rowNineIndex t)) := by
    rw [row_nine_parent]
    exact Row314RowNineWideBuyerTier.cheaper (Row314BuyerFootprints.Allowed L) L v
  constructor
  · intro rep
    exact (Nat.not_le_of_lt price) (rep.2 _ eligible link)
  · intro outstanding
    apply outstanding.1
    apply Row314CircuitPayments.previously_closed
    exact Row314OrientedTransfers.Available.link link
      (Row314OrientedTransfers.Available.smaller (by omega) (by omega) price)
end CollatzConjecture.Row314CircuitTicketNine
#print axioms CollatzConjecture.Row314CircuitTicketNine.excluded
