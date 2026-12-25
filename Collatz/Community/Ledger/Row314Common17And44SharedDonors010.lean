import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor015
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor001

namespace CollatzConjecture.Row314Common17And44SharedDonors010
open Row314Shared32DirectBook (Price Entry Span)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def price0 : Price := ⟨(1627863346, 2415919104), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 k⟩
private def ticket0 : Entry := ⟨981614,4782969,0,1984873836360317769119706,9671406556917033397649408,false,111⟩
theorem paid0 : Span 981614 4782969 := Row314Shared32DirectBook.span (prices := #[price0]) (c := ticket0) (by decide +kernel)

private def price1 : Price := ⟨(1840362476338, 2473901162496), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet382 k⟩
private def ticket1 : Entry := ⟨2985149,4782969,0,6036123496563586598242267,9671406556917033397649408,false,121⟩
theorem paid1 : Span 2985149 4782969 := Row314Shared32DirectBook.span (prices := #[price1]) (c := ticket1) (by decide +kernel)

private def price2 : Price := ⟨(412706098, 603979776), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 k⟩
private def ticket2 : Entry := ⟨55379,531441,0,2015632124643843025949945,19342813113834066795298816,false,110⟩
theorem paid2 : Span 55379 531441 := Row314Shared32DirectBook.span (prices := #[price2]) (c := ticket2) (by decide +kernel)

private def price3 : Price := ⟨(372019762, 1207959552), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def ticket3 : Entry := ⟨110702,531441,0,4029218674978954688987463,19342813113834066795298816,false,111⟩
theorem paid3 : Span 110702 531441 := Row314Shared32DirectBook.span (prices := #[price3]) (c := ticket3) (by decide +kernel)

private def price4 : Price := ⟨(16391605042, 38654705664), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 k⟩
private def ticket4 : Entry := ⟨114671,1594323,0,2782452021451485138181770,38685626227668133590597632,false,117⟩
theorem paid4 : Span 114671 1594323 := Row314Shared32DirectBook.span (prices := #[price4]) (c := ticket4) (by decide +kernel)

private def price5 : Price := ⟨(363824434, 603979776), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k⟩
private def ticket5 : Entry := ⟨4267541,4782969,0,69033482695076116146413094,77371252455336267181195264,false,112⟩
theorem paid5 : Span 4267541 4782969 := Row314Shared32DirectBook.span (prices := #[price5]) (c := ticket5) (by decide +kernel)

private def price6 : Price := ⟨(372019762, 1207959552), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def ticket6 : Entry := ⟨14015,19683,0,55091892559511505895060818,77371252455336267181195264,false,113⟩
theorem paid6 : Span 14015 19683 := Row314Shared32DirectBook.span (prices := #[price6]) (c := ticket6) (by decide +kernel)

private def price7 : Price := ⟨(6246272818, 14495514624), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def ticket7 : Entry := ⟨2473472,4782969,0,5121522259066592912128150842,9903520314283042199192993792,false,122⟩
theorem paid7 : Span 2473472 4782969 := Row314Shared32DirectBook.span (prices := #[price7]) (c := ticket7) (by decide +kernel)

end CollatzConjecture.Row314Common17And44SharedDonors010
#print axioms CollatzConjecture.Row314Common17And44SharedDonors010.paid0
