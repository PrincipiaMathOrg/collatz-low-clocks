import Collatz.Community.Ledger.Row314CircuitFrontier

namespace CollatzConjecture.Row314BuyerCrossedExclusion

open Row314TariffBottom (parent)
open Row314BuyerFootprints (weight)

theorem not_representative {L h d : ℕ} (e : Row314OrientedBook.Eligible d)
    (link : Row314H2PortBank.Link (parent h) d)
    (cheap : weight L d < weight L (parent h)) :
    ¬ Row314TransferComponents.Representative L (parent h) :=
  fun rep => (Nat.not_le_of_lt cheap) (rep.2 d e link)

theorem not_outstanding {L h d : ℕ} (pos : 0 < d) (res : d % 9 = 1)
    (link : Row314H2PortBank.Link (parent h) d)
    (cheap : weight L d < weight L (parent h)) :
    ¬ Row314CircuitFrontier.Outstanding L h :=
  fun ho => ho.1 (Row314CircuitPayments.previously_closed
    (Row314OrientedTransfers.Available.link link
      (Row314OrientedTransfers.Available.smaller pos res cheap)))

end CollatzConjecture.Row314BuyerCrossedExclusion
#print axioms CollatzConjecture.Row314BuyerCrossedExclusion.not_representative
#print axioms CollatzConjecture.Row314BuyerCrossedExclusion.not_outstanding
