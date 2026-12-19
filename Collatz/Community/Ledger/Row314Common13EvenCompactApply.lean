import Collatz.Community.Ledger.Row314Common13TicketData

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13TicketData (Entry)
open Row314Common13PricedTable (Wallet Contacts)
open Row314RunOneSourceOriginalClient (Witness)
open Row314Common13Original (issuer)

/-- Use the same selected record for its price and both ordinary meetings. -/
theorem apply_selected (t : ℕ) (read : ℕ → Option Entry) (which : ℕ → ℕ)
    (price : ∀ i e, read i = some e → Wallet 39920627478251314 129850124217090048 e.toTicket)
    (physical : ∀ i e k, read i = some e → e.signs.testBit (which (e.first+e.stride*k))=true →
        Contacts e.crossed (39920627478251314+129850124217090048*(e.first+e.stride*k))
          (e.donorBase+e.donorStep*k))
    (picked : ∃ i e k, read i = some e ∧ t=e.first+e.stride*k ∧ e.signs.testBit (which t)=true) :
    Witness (issuer (2*t)) := by
  obtain ⟨i,e,k,found,lift,sign⟩ := picked
  subst t
  have address : issuer (2*(e.first+e.stride*k)) =
      39920627478251314+129850124217090048*(e.first+e.stride*k) := by
    unfold issuer
    ring
  rw [address]
  exact Row314Common13PricedTable.funded (price i e found) k (physical i e k found sign)

#print axioms apply_selected
end CollatzConjecture.Row314Common13EvenCompactPrices
