import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Floor009

namespace CollatzConjecture.Row314Common17And44SharedDonors004
open Row314Shared32DirectBook (Price Entry Span)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def price0 : Price := ⟨(290319321394, 309237645312), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def ticket0 : Entry := ⟨2918,6561,0,4200828730197825232499,9444732965739290427392,true,108⟩
theorem paid0 : Span 2918 6561 := Row314Shared32DirectBook.span (prices := #[price0]) (c := ticket0) (by decide +kernel)

private def price1 : Price := ⟨(3999368242, 4831838208), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def ticket1 : Entry := ⟨14960,19683,0,229713131814882636471389,302231454903657293676544,false,107⟩
theorem paid1 : Span 14960 19683 := Row314Shared32DirectBook.span (prices := #[price1]) (c := ticket1) (by decide +kernel)

private def price2 : Price := ⟨(5042746162, 19327352832), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 k⟩
private def ticket2 : Entry := ⟨27353,59049,0,17920299128673983489941396,38685626227668133590597632,false,116⟩
theorem paid2 : Span 27353 59049 := Row314Shared32DirectBook.span (prices := #[price2]) (c := ticket2) (by decide +kernel)

private def price3 : Price := ⟨(372019762, 1207959552), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def ticket3 : Entry := ⟨29297,59049,0,299904687377129826181876,604462909807314587353088,false,106⟩
theorem paid3 : Span 29297 59049 := Row314Shared32DirectBook.span (prices := #[price3]) (c := ticket3) (by decide +kernel)

private def price4 : Price := ⟨(149603986, 2717908992), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry281 k⟩
private def ticket4 : Entry := ⟨6077,6561,0,68346037115148164593,73786976294838206464,false,91⟩
theorem paid4 : Span 6077 6561 := Row314Shared32DirectBook.span (prices := #[price4]) (c := ticket4) (by decide +kernel)

private def price5 : Price := ⟨(2666778418, 4831838208), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet225 k⟩
private def ticket5 : Entry := ⟨21521,177147,0,36717438901789081595948,302231454903657293676544,true,107⟩
theorem paid5 : Span 21521 177147 := Row314Shared32DirectBook.span (prices := #[price5]) (c := ticket5) (by decide +kernel)

private def price6 : Price := ⟨(161613874, 301989888), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def ticket6 : Entry := ⟨31970,177147,0,109089068642692741046755,604462909807314587353088,true,104⟩
theorem paid6 : Span 31970 177147 := Row314Shared32DirectBook.span (prices := #[price6]) (c := ticket6) (by decide +kernel)

private def price7 : Price := ⟨(16391605042, 38654705664), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def ticket7 : Entry := ⟨393311,531441,0,1832360260803247910028235530,2475880078570760549798248448,false,123⟩
theorem paid7 : Span 393311 531441 := Row314Shared32DirectBook.span (prices := #[price7]) (c := ticket7) (by decide +kernel)

end CollatzConjecture.Row314Common17And44SharedDonors004
#print axioms CollatzConjecture.Row314Common17And44SharedDonors004.paid0
