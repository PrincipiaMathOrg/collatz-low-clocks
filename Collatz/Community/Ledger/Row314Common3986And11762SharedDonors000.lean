import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry008

namespace CollatzConjecture.Row314Common3986And11762SharedDonors000
open Row314Shared32DirectBook (Price Entry Span)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def price0 : Price := ⟨(17409682, 21233664), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry6 k⟩
private def ticket0 : Entry := ⟨13772,19683,0,826060362425457181636,1180591620717411303424,false,88⟩
theorem paid0 : Span 13772 19683 := Row314Shared32DirectBook.span (prices := #[price0]) (c := ticket0) (by decide +kernel)

private def price1 : Price := ⟨(95773158802, 57982058496), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry173 k⟩
private def ticket1 : Entry := ⟨327728,1594323,0,1941454367716332797726,9444732965739290427392,false,104⟩
theorem paid1 : Span 327728 1594323 := Row314Shared32DirectBook.span (prices := #[price1]) (c := ticket1) (by decide +kernel)

end CollatzConjecture.Row314Common3986And11762SharedDonors000
#print axioms CollatzConjecture.Row314Common3986And11762SharedDonors000.paid0
