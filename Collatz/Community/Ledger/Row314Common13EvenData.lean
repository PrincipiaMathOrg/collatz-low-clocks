import Collatz.Community.Ledger.Row314Common13EvenDataEntries
import Collatz.Community.Ledger.Row314Common13TicketData

namespace CollatzConjecture.Row314Common13EvenData
open Row314Common13TicketData (Entry)
def ticket (i : Nat) : Option Row314Common13PricedTable.Ticket :=
  (entry i).map Entry.toTicket
theorem bind {i : Nat} {g : Row314CommonSignTrie.Ticket} (found : key i = some g) :
    ∃ q, ticket i = some q ∧ g.grant = q.grant := by
  unfold key at found
  cases h : entry i with
  | none => simp [h] at found
  | some e =>
    have eqn : e.toKey i = g := by simpa [h] using found
    exact ⟨e.toTicket,by simp [ticket,h],by rw [←eqn];rfl⟩
end CollatzConjecture.Row314Common13EvenData
