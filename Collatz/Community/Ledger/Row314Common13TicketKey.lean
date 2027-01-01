import Collatz.Community.Ledger.Row314Common13TicketDatum
import Collatz.Community.Ledger.Row314CommonSignTrie

namespace CollatzConjecture.Row314Common13TicketData
def Entry.toKey (e : Entry) (id : Nat) : Row314CommonSignTrie.Ticket :=
  ⟨id,e.residue,e.modulus,e.signs⟩
@[simp] theorem Entry.key_index (e : Entry) (id : Nat) : (e.toKey id).id = id := rfl
end CollatzConjecture.Row314Common13TicketData
