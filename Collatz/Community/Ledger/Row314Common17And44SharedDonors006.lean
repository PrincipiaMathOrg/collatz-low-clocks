import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Common34F29
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry2
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Exact30ComplementWallet080

namespace CollatzConjecture.Row314Common17And44SharedDonors006
open Row314Shared32DirectBook (Price Entry Span)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def price0 : Price := ⟨(11433045394, 19327352832), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry96 k⟩
private def ticket0 : Entry := ⟨37397,59049,0,23926338141174477196663,37778931862957161709568,false,106⟩
theorem paid0 : Span 37397 59049 := Row314Shared32DirectBook.span (prices := #[price0]) (c := ticket0) (by decide +kernel)

private def price1 : Price := ⟨(1460530, 603979776), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 k⟩
private def ticket1 : Entry := ⟨345197,531441,0,6282056675132338445879950,9671406556917033397649408,false,109⟩
theorem paid1 : Span 345197 531441 := Row314Shared32DirectBook.span (prices := #[price1]) (c := ticket1) (by decide +kernel)

private def price2 : Price := ⟨(269733682, 301989888), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def ticket2 : Entry := ⟨86645,177147,0,1182606780505727244869814,2417851639229258349412352,true,106⟩
theorem paid2 : Span 86645 177147 := Row314Shared32DirectBook.span (prices := #[price2]) (c := ticket2) (by decide +kernel)

private def price3 : Price := ⟨(24487570, 21233664), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry3 k⟩
private def ticket3 : Entry := ⟨116372,177147,0,794172972236662848368697,1208925819614629174706176,false,98⟩
theorem paid3 : Span 116372 177147 := Row314Shared32DirectBook.span (prices := #[price3]) (c := ticket3) (by decide +kernel)

private def price4 : Price := ⟨(181352532971314, 237494511599616), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet950 k⟩
private def ticket4 : Entry := ⟨268895,531441,0,18667136977923489958,36893488147419103232,false,108⟩
theorem paid4 : Span 268895 531441 := Row314Shared32DirectBook.span (prices := #[price4]) (c := ticket4) (by decide +kernel)

private def price5 : Price := ⟨(45361014418, 86973087744), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common13OriginalPriceCarry2.carry332 k⟩
private def ticket5 : Entry := ⟨53192,59049,0,33234193107790048988,36893488147419103232,false,95⟩
theorem paid5 : Span 53192 59049 := Row314Shared32DirectBook.span (prices := #[price5]) (c := ticket5) (by decide +kernel)

private def price6 : Price := ⟨(3952834642, 5435817984), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry423 k⟩
private def ticket6 : Entry := ⟨40961,177147,0,17061554700794386030,73786976294838206464,false,92⟩
theorem paid6 : Span 40961 177147 := Row314Shared32DirectBook.span (prices := #[price6]) (c := ticket6) (by decide +kernel)

private def price7 : Price := ⟨(100574447122, 260919263232), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Exact30ComplementWallets.ray1942 k⟩
private def ticket7 : Entry := ⟨92720,177147,0,2413794523978021724,4611686018427387904,false,92⟩
theorem paid7 : Span 92720 177147 := Row314Shared32DirectBook.span (prices := #[price7]) (c := ticket7) (by decide +kernel)

end CollatzConjecture.Row314Common17And44SharedDonors006
#print axioms CollatzConjecture.Row314Common17And44SharedDonors006.paid0
