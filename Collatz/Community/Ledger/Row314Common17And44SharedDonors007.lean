import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Common34C31
import Collatz.Community.Ledger.Row314Common34C2
import Collatz.Community.Ledger.Row314Shared54Carry001

namespace CollatzConjecture.Row314Common17And44SharedDonors007
open Row314Shared32DirectBook (Price Entry Span)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def price0 : Price := ⟨(1055573650, 2717908992), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry222 k⟩
private def ticket0 : Entry := ⟨1703,6561,0,19154719585256026950,73786976294838206464,false,91⟩
theorem paid0 : Span 1703 6561 := Row314Shared32DirectBook.span (prices := #[price0]) (c := ticket0) (by decide +kernel)

private def price1 : Price := ⟨(3240576658, 4076863488), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry280 k⟩
private def ticket1 : Entry := ⟨80327,177147,0,133834642176367060979,295147905179352825856,false,92⟩
theorem paid1 : Span 80327 177147 := Row314Shared32DirectBook.span (prices := #[price1]) (c := ticket1) (by decide +kernel)

private def price2 : Price := ⟨(5695480018, 38654705664), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry153 k⟩
private def ticket2 : Entry := ⟨12125,19683,0,45454553784670455753,73786976294838206464,false,98⟩
theorem paid2 : Span 12125 19683 := Row314Shared32DirectBook.span (prices := #[price2]) (c := ticket2) (by decide +kernel)

private def price3 : Price := ⟨(1843185970, 9663676416), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k⟩
private def ticket3 : Entry := ⟨759026,1594323,0,9208737483598272232079264,19342813113834066795298816,true,114⟩
theorem paid3 : Span 759026 1594323 := Row314Shared32DirectBook.span (prices := #[price3]) (c := ticket3) (by decide +kernel)

private def price4 : Price := ⟨(494380306, 603979776), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry84 k⟩
private def ticket4 : Entry := ⟨313931,531441,0,2789581883193338362155,4722366482869645213696,false,98⟩
theorem paid4 : Span 313931 531441 := Row314Shared32DirectBook.span (prices := #[price4]) (c := ticket4) (by decide +kernel)

private def price5 : Price := ⟨(3652126354, 10871635968), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry993 k⟩
private def ticket5 : Entry := ⟨112403,531441,0,127847807126997776240035,604462909807314587353088,false,106⟩
theorem paid5 : Span 112403 531441 := Row314Shared32DirectBook.span (prices := #[price5]) (c := ticket5) (by decide +kernel)

private def price6 : Price := ⟨(2201822866, 10871635968), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry69 k⟩
private def ticket6 : Entry := ⟨35885,531441,0,159437335932095528417,2361183241434822606848,false,98⟩
theorem paid6 : Span 35885 531441 := Row314Shared32DirectBook.span (prices := #[price6]) (c := ticket6) (by decide +kernel)

private def price7 : Price := ⟨(104015127250, 154618822656), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry31 k⟩
private def ticket7 : Entry := ⟨548588,1594323,0,812455988327614062342,2361183241434822606848,false,105⟩
theorem paid7 : Span 548588 1594323 := Row314Shared32DirectBook.span (prices := #[price7]) (c := ticket7) (by decide +kernel)

end CollatzConjecture.Row314Common17And44SharedDonors007
#print axioms CollatzConjecture.Row314Common17And44SharedDonors007.paid0
