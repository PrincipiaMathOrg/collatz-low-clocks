import Collatz.Community.Ledger.Row314Common13TicketKey
import Collatz.Community.Ledger.Row314Common13PricedTable

namespace CollatzConjecture.Row314Common13TicketData
def Entry.toTicket (e : Entry) : Row314Common13PricedTable.Ticket :=
  ⟨(e.toKey 0).grant,e.first,e.stride,e.donorBase,e.donorStep,e.fee,e.crossed⟩

theorem grant_toKey (e : Entry) (id : Nat) :
    (e.toKey id).grant = e.toTicket.grant := rfl

/-- A genuine stock registration is the remaining wallet premise after a page check. -/
theorem Entry.wallet_of_registered {a b : Nat} (e : Entry) (v : Entry.valid a b e = true)
    (registered : ∀ k, Row314RunOneSourceOriginal.stock (e.toTicket.donor k) ≤
      e.fee * e.toTicket.donor k) : Row314Common13PricedTable.Wallet a b e.toTicket := by
  obtain ⟨_, _, positive, unitBase, unitStep, start, step⟩ := Entry.facts v
  exact ⟨positive, unitBase, unitStep, registered, start, step⟩
end CollatzConjecture.Row314Common13TicketData
