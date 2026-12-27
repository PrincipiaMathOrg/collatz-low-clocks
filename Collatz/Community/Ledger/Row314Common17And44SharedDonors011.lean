import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared54Floor000

namespace CollatzConjecture.Row314Common17And44SharedDonors011
open Row314Shared32DirectBook (Price Entry Span)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def price0 : Price := ⟨(1460530, 603979776), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def ticket0 : Entry := ⟨135245,177147,0,967804486187232377746449219920,1267650600228229401496703205376,false,126⟩
theorem paid0 : Span 135245 177147 := Row314Shared32DirectBook.span (prices := #[price0]) (c := ticket0) (by decide +kernel)

end CollatzConjecture.Row314Common17And44SharedDonors011
#print axioms CollatzConjecture.Row314Common17And44SharedDonors011.paid0
