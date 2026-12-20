import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001

namespace CollatzConjecture.Row314Common17And44SharedDonors009
open Row314Shared32DirectBook (Price Entry Span)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def price0 : Price := ⟨(1414434610, 14495514624), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k⟩
private def ticket0 : Entry := ⟨250670,1594323,0,190075461017255338162122,1208925819614629174706176,false,109⟩
theorem paid0 : Span 250670 1594323 := Row314Shared32DirectBook.span (prices := #[price0]) (c := ticket0) (by decide +kernel)

private def price1 : Price := ⟨(6246272818, 14495514624), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k⟩
private def ticket1 : Entry := ⟨782111,1594323,0,593050734222131729730847,1208925819614629174706176,false,109⟩
theorem paid1 : Span 782111 1594323 := Row314Shared32DirectBook.span (prices := #[price1]) (c := ticket1) (by decide +kernel)

private def price2 : Price := ⟨(3999368242, 4831838208), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def ticket2 : Entry := ⟨547454,1594323,0,415117588897558203382034,1208925819614629174706176,false,109⟩
theorem paid2 : Span 547454 1594323 := Row314Shared32DirectBook.span (prices := #[price2]) (c := ticket2) (by decide +kernel)

private def price3 : Price := ⟨(372019762, 1207959552), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def ticket3 : Entry := ⟨52382,59049,0,1072434695179731963462914,1208925819614629174706176,false,107⟩
theorem paid3 : Span 52382 59049 := Row314Shared32DirectBook.span (prices := #[price3]) (c := ticket3) (by decide +kernel)

private def price4 : Price := ⟨(1460530, 603979776), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def ticket4 : Entry := ⟨347708,1594323,0,527312750200778598012816,2417851639229258349412352,false,107⟩
theorem paid4 : Span 347708 1594323 := Row314Shared32DirectBook.span (prices := #[price4]) (c := ticket4) (by decide +kernel)

private def price5 : Price := ⟨(372019762, 1207959552), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def ticket5 : Entry := ⟨1136,6561,0,418711709707881732518258,2417851639229258349412352,false,108⟩
theorem paid5 : Span 1136 6561 := Row314Shared32DirectBook.span (prices := #[price5]) (c := ticket5) (by decide +kernel)

private def price6 : Price := ⟨(3999368242, 4831838208), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 k⟩
private def ticket6 : Entry := ⟨537356,1594323,0,1629842351286290574957458,4835703278458516698824704,false,111⟩
theorem paid6 : Span 537356 1594323 := Row314Shared32DirectBook.span (prices := #[price6]) (c := ticket6) (by decide +kernel)

private def price7 : Price := ⟨(13894730290, 38654705664), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 k⟩
private def ticket7 : Entry := ⟨20549,531441,0,186981890368831175555517,4835703278458516698824704,true,114⟩
theorem paid7 : Span 20549 531441 := Row314Shared32DirectBook.span (prices := #[price7]) (c := ticket7) (by decide +kernel)

end CollatzConjecture.Row314Common17And44SharedDonors009
#print axioms CollatzConjecture.Row314Common17And44SharedDonors009.paid0
