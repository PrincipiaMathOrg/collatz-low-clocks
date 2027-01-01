import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002

namespace CollatzConjecture.Row314Common17And44SharedDonors000
open Row314Shared32DirectBook (Price Entry Span)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def price0 : Price := ⟨(43282019890, 77309411328), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def ticket0 : Entry := ⟨6887,19683,0,6454628363452040531,18446744073709551616,true,97⟩
theorem paid0 : Span 6887 19683 := Row314Shared32DirectBook.span (prices := #[price0]) (c := ticket0) (by decide +kernel)

private def price1 : Price := ⟨(372019762, 1207959552), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def ticket1 : Entry := ⟨14420,19683,0,55355364881679113893726,75557863725914323419136,false,103⟩
theorem paid1 : Span 14420 19683 := Row314Shared32DirectBook.span (prices := #[price1]) (c := ticket1) (by decide +kernel)

private def price2 : Price := ⟨(161613874, 301989888), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def ticket2 : Entry := ⟨36425,59049,0,1491485614051968872283535,2417851639229258349412352,true,106⟩
theorem paid2 : Span 36425 59049 := Row314Shared32DirectBook.span (prices := #[price2]) (c := ticket2) (by decide +kernel)

private def price3 : Price := ⟨(37674436402, 38654705664), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 k⟩
private def ticket3 : Entry := ⟨218,6561,0,2453963633749437009,73786976294838206464,false,98⟩
theorem paid3 : Span 218 6561 := Row314Shared32DirectBook.span (prices := #[price3]) (c := ticket3) (by decide +kernel)

private def price4 : Price := ⟨(372019762, 1207959552), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def ticket4 : Entry := ⟨3782,6561,0,5575249483184898423776628,9671406556917033397649408,false,110⟩
theorem paid4 : Span 3782 6561 := Row314Shared32DirectBook.span (prices := #[price4]) (c := ticket4) (by decide +kernel)

private def price5 : Price := ⟨(3999368242, 4831838208), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def ticket5 : Entry := ⟨4268,6561,0,24576757690947095520445,37778931862957161709568,false,104⟩
theorem paid5 : Span 4268 6561 := Row314Shared32DirectBook.span (prices := #[price5]) (c := ticket5) (by decide +kernel)

private def price6 : Price := ⟨(198693347122, 309237645312), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def ticket6 : Entry := ⟨4997,19683,0,76731778098216598931431,302231454903657293676544,false,113⟩
theorem paid6 : Span 4997 19683 := Row314Shared32DirectBook.span (prices := #[price6]) (c := ticket6) (by decide +kernel)

private def price7 : Price := ⟨(372019762, 1207959552), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def ticket7 : Entry := ⟨9857,19683,0,9459801793232014187482,18889465931478580854784,false,101⟩
theorem paid7 : Span 9857 19683 := Row314Shared32DirectBook.span (prices := #[price7]) (c := ticket7) (by decide +kernel)

end CollatzConjecture.Row314Common17And44SharedDonors000
#print axioms CollatzConjecture.Row314Common17And44SharedDonors000.paid0
