import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Common34C71
import Collatz.Community.Ledger.Row314Common34C17
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Common34C33

namespace CollatzConjecture.Row314Common17And44SharedDonors005
open Row314Shared32DirectBook (Price Entry Span)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def price0 : Price := ⟨(3583085266, 3623878656), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry5 k⟩
private def ticket0 : Entry := ⟨2270,19683,0,2178677065186086587762,18889465931478580854784,false,101⟩
theorem paid0 : Span 2270 19683 := Row314Shared32DirectBook.span (prices := #[price0]) (c := ticket0) (by decide +kernel)

private def price1 : Price := ⟨(1949383378, 5435817984), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry2275 k⟩
private def ticket1 : Entry := ⟨231797,1594323,0,2746322638216059085996,18889465931478580854784,false,100⟩
theorem paid1 : Span 231797 1594323 := Row314Shared32DirectBook.span (prices := #[price1]) (c := ticket1) (by decide +kernel)

private def price2 : Price := ⟨(9449580178, 10871635968), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry551 k⟩
private def ticket2 : Entry := ⟨213032,531441,0,946498416410369730699,2361183241434822606848,false,98⟩
theorem paid2 : Span 213032 531441 := Row314Shared32DirectBook.span (prices := #[price2]) (c := ticket2) (by decide +kernel)

private def price3 : Price := ⟨(226698193810, 231928233984), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry78 k⟩
private def ticket3 : Entry := ⟨471314,1594323,0,11168218182938460049510,37778931862957161709568,false,108⟩
theorem paid3 : Span 471314 1594323 := Row314Shared32DirectBook.span (prices := #[price3]) (c := ticket3) (by decide +kernel)

private def price4 : Price := ⟨(420628114, 254803968), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry57 k⟩
private def ticket4 : Entry := ⟨174935,177147,0,37307236766446023986836,37778931862957161709568,true,95⟩
theorem paid4 : Span 174935 177147 := Row314Shared32DirectBook.span (prices := #[price4]) (c := ticket4) (by decide +kernel)

private def price5 : Price := ⟨(148074032530, 86973087744), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry294 k⟩
private def ticket5 : Entry := ⟨297083,531441,0,2639871133545893429301,4722366482869645213696,false,102⟩
theorem paid5 : Span 297083 531441 := Row314Shared32DirectBook.span (prices := #[price5]) (c := ticket5) (by decide +kernel)

private def price6 : Price := ⟨(103556773522, 154618822656), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry286 k⟩
private def ticket6 : Entry := ⟨18848,19683,0,1104023636969296031,1152921504606846976,false,94⟩
theorem paid6 : Span 18848 19683 := Row314Shared32DirectBook.span (prices := #[price6]) (c := ticket6) (by decide +kernel)

private def price7 : Price := ⟨(10365650578, 5435817984), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry1067 k⟩
private def ticket7 : Entry := ⟨8399,19683,0,4030291047301985580599,9444732965739290427392,false,99⟩
theorem paid7 : Span 8399 19683 := Row314Shared32DirectBook.span (prices := #[price7]) (c := ticket7) (by decide +kernel)

end CollatzConjecture.Row314Common17And44SharedDonors005
#print axioms CollatzConjecture.Row314Common17And44SharedDonors005.paid0
