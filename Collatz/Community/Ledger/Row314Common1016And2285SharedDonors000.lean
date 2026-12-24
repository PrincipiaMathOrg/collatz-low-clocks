import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor001

namespace CollatzConjecture.Row314Common1016And2285SharedDonors000
open Row314Shared32DirectBook (Price Entry Span)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def price0 : Price := ⟨(1460530, 603979776), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def ticket0 : Entry := ⟨27191,1594323,0,82472989460117853585488,4835703278458516698824704,false,108⟩
theorem paid0 : Span 27191 1594323 := Row314Shared32DirectBook.span (prices := #[price0]) (c := ticket0) (by decide +kernel)

private def price1 : Price := ⟨(198693347122, 309237645312), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k⟩
private def ticket1 : Entry := ⟨75737,531441,0,689150132058065953404223,4835703278458516698824704,false,117⟩
theorem paid1 : Span 75737 531441 := Row314Shared32DirectBook.span (prices := #[price1]) (c := ticket1) (by decide +kernel)

private def price2 : Price := ⟨(63657547570, 154618822656), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k⟩
private def ticket2 : Entry := ⟨344738,531441,0,100379257328791121729404437,154742504910672534362390528,false,121⟩
theorem paid2 : Span 344738 531441 := Row314Shared32DirectBook.span (prices := #[price2]) (c := ticket2) (by decide +kernel)

end CollatzConjecture.Row314Common1016And2285SharedDonors000
#print axioms CollatzConjecture.Row314Common1016And2285SharedDonors000.paid0
