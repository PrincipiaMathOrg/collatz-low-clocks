import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Exact62Wallet04
import Collatz.Community.Ledger.Row314Shared54Floor001

namespace CollatzConjecture.Row314Common17And44SharedDonors008
open Row314Shared32DirectBook (Price Entry Span)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def price0 : Price := ⟨(498520882, 38654705664), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet8 k⟩
private def ticket0 : Entry := ⟨3204659,4782969,0,103679742076669446878961602,154742504910672534362390528,false,119⟩
theorem paid0 : Span 3204659 4782969 := Row314Shared32DirectBook.span (prices := #[price0]) (c := ticket0) (by decide +kernel)

private def price1 : Price := ⟨(55751129468722, 89060441849856), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet106 k⟩
private def ticket1 : Entry := ⟨79598,177147,0,8487682671585933956802,18889465931478580854784,false,114⟩
theorem paid1 : Span 79598 177147 := Row314Shared32DirectBook.span (prices := #[price1]) (c := ticket1) (by decide +kernel)

private def price2 : Price := ⟨(372019762, 1207959552), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def ticket2 : Entry := ⟨940385,4782969,0,973571431245136286508920852,4951760157141521099596496896,false,119⟩
theorem paid2 : Span 940385 4782969 := Row314Shared32DirectBook.span (prices := #[price2]) (c := ticket2) (by decide +kernel)

private def price3 : Price := ⟨(372019762, 1207959552), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def ticket3 : Entry := ⟨2534708,4782969,0,2624158150292309986374419466,4951760157141521099596496896,false,119⟩
theorem paid3 : Span 2534708 4782969 := Row314Shared32DirectBook.span (prices := #[price3]) (c := ticket3) (by decide +kernel)

private def price4 : Price := ⟨(372019762, 1207959552), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def ticket4 : Entry := ⟨4170260,4782969,0,4317428842310830097520287183,4951760157141521099596496896,false,119⟩
theorem paid4 : Span 4170260 4782969 := Row314Shared32DirectBook.span (prices := #[price4]) (c := ticket4) (by decide +kernel)

private def price5 : Price := ⟨(37674436402, 38654705664), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def ticket5 : Entry := ⟨2575937,4782969,0,2666842123263656397654788217,4951760157141521099596496896,false,124⟩
theorem paid5 : Span 2575937 4782969 := Row314Shared32DirectBook.span (prices := #[price5]) (c := ticket5) (by decide +kernel)

private def price6 : Price := ⟨(290319321394, 309237645312), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def ticket6 : Entry := ⟨804467,1594323,0,1249285319816861763373013907,2475880078570760549798248448,true,126⟩
theorem paid6 : Span 804467 1594323 := Row314Shared32DirectBook.span (prices := #[price6]) (c := ticket6) (by decide +kernel)

private def price7 : Price := ⟨(37674436402, 38654705664), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def ticket7 : Entry := ⟨238034,531441,0,135370479779864146844650,302231454903657293676544,false,110⟩
theorem paid7 : Span 238034 531441 := Row314Shared32DirectBook.span (prices := #[price7]) (c := ticket7) (by decide +kernel)

end CollatzConjecture.Row314Common17And44SharedDonors008
#print axioms CollatzConjecture.Row314Common17And44SharedDonors008.paid0
