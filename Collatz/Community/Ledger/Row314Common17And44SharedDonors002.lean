import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Carry008

namespace CollatzConjecture.Row314Common17And44SharedDonors002
open Row314Shared32DirectBook (Price Entry Span)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def price0 : Price := ⟨(290319321394, 309237645312), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 k⟩
private def ticket0 : Entry := ⟨1190,19683,0,142777253645664246962,2361183241434822606848,true,106⟩
theorem paid0 : Span 1190 19683 := Row314Shared32DirectBook.span (prices := #[price0]) (c := ticket0) (by decide +kernel)

private def price1 : Price := ⟨(28965468466, 77309411328), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def ticket1 : Entry := ⟨4511,19683,0,4329329564929189757788,18889465931478580854784,true,107⟩
theorem paid1 : Span 4511 19683 := Row314Shared32DirectBook.span (prices := #[price1]) (c := ticket1) (by decide +kernel)

private def price2 : Price := ⟨(28965468466, 77309411328), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 k⟩
private def ticket2 : Entry := ⟨12287,59049,0,61415805334785169607,295147905179352825856,true,101⟩
theorem paid2 : Span 12287 59049 := Row314Shared32DirectBook.span (prices := #[price2]) (c := ticket2) (by decide +kernel)

private def price3 : Price := ⟨(76687321906, 77309411328), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k⟩
private def ticket3 : Entry := ⟨37154,59049,0,95083477143085445219421,151115727451828646838272,false,110⟩
theorem paid3 : Span 37154 59049 := Row314Shared32DirectBook.span (prices := #[price3]) (c := ticket3) (by decide +kernel)

private def price4 : Price := ⟨(16391605042, 38654705664), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def ticket4 : Entry := ⟨47522,59049,0,243233656930434448176301,302231454903657293676544,false,110⟩
theorem paid4 : Span 47522 59049 := Row314Shared32DirectBook.span (prices := #[price4]) (c := ticket4) (by decide +kernel)

private def price5 : Price := ⟨(3959426962, 38654705664), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry170 k⟩
private def ticket5 : Entry := ⟨17633,19683,0,264411044571587140536,295147905179352825856,true,100⟩
theorem paid5 : Span 17633 19683 := Row314Shared32DirectBook.span (prices := #[price5]) (c := ticket5) (by decide +kernel)

private def price6 : Price := ⟨(16391605042, 38654705664), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def ticket6 : Entry := ⟨1352,19683,0,2595373769136859735027,37778931862957161709568,false,107⟩
theorem paid6 : Span 1352 19683 := Row314Shared32DirectBook.span (prices := #[price6]) (c := ticket6) (by decide +kernel)

private def price7 : Price := ⟨(372019762, 1207959552), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def ticket7 : Entry := ⟨7427,19683,0,912354427159715303724420,2417851639229258349412352,false,108⟩
theorem paid7 : Span 7427 19683 := Row314Shared32DirectBook.span (prices := #[price7]) (c := ticket7) (by decide +kernel)

end CollatzConjecture.Row314Common17And44SharedDonors002
#print axioms CollatzConjecture.Row314Common17And44SharedDonors002.paid0
