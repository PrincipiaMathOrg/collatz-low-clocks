import Collatz.Community.Ledger.Row314Common13EvenCompactPrice058
import Collatz.Community.Ledger.Row314Common13StoreEvery

namespace CollatzConjecture.Row314Common13EvenCompactPrices

open Row314Common13TicketData (Entry Store)
open Row314Common13EvenCompactWallet (routed)
open Row314Common13EvenData (page058 facts058)
open Row314Common13PricedTable (Wallet)

/-- Every successful original lookup gets the registration of its own entry. -/
theorem wallet_at_read {a b n i : ℕ} {e : Entry} (s : Store a b n)
    (routes : s.Every routed) (found : s.read i = some e) : Wallet a b e.toTicket :=
  Row314Common13EvenCompactWallet.wallet e (s.valid_read found) (s.every_read routes found)

theorem page058_at_read {i : ℕ} {e : Entry}
    (found : (Store.leaf page058 256 facts058).read i = some e) :
    Wallet 39920627478251314 129850124217090048 e.toTicket :=
  wallet_at_read _ (Store.every_leaf page058 facts058 routed Row314Common13EvenCompactPrice058.all_prices) found

#print axioms wallet_at_read
#print axioms page058_at_read
end CollatzConjecture.Row314Common13EvenCompactPrices
