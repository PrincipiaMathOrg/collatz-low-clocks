import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Common34F27
import Collatz.Community.Ledger.Row314Common34F2
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003

namespace CollatzConjecture.Row314Common17And44SharedDonors001
open Row314Shared32DirectBook (Price Entry Span)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def price0 : Price := ⟨(1069363924786, 14843406974976), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet872 k⟩
private def ticket0 : Entry := ⟨1028,2187,0,264666752930277,562949953421312,false,88⟩
theorem paid0 : Span 1028 2187 := Row314Shared32DirectBook.span (prices := #[price0]) (c := ticket0) (by decide +kernel)

private def price1 : Price := ⟨(10964968574770, 14843406974976), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet80 k⟩
private def ticket1 : Entry := ⟨1757,2187,0,452316737404047,562949953421312,false,88⟩
theorem paid1 : Span 1757 2187 := Row314Shared32DirectBook.span (prices := #[price1]) (c := ticket1) (by decide +kernel)

private def price2 : Price := ⟨(4989020050, 4831838208), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry316 k⟩
private def ticket2 : Entry := ⟨812,2187,0,1753779074755598013335,4722366482869645213696,false,101⟩
theorem paid2 : Span 812 2187 := Row314Shared32DirectBook.span (prices := #[price2]) (c := ticket2) (by decide +kernel)

private def price3 : Price := ⟨(5762536210, 77309411328), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry34 k⟩
private def ticket3 : Entry := ⟨1676,2187,0,7069151053892556084,9223372036854775808,false,96⟩
theorem paid3 : Span 1676 2187 := Row314Shared32DirectBook.span (prices := #[price3]) (c := ticket3) (by decide +kernel)

private def price4 : Price := ⟨(269733682, 301989888), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def ticket4 : Entry := ⟨7265,19683,0,111556801708514558696630,302231454903657293676544,true,103⟩
theorem paid4 : Span 7265 19683 := Row314Shared32DirectBook.span (prices := #[price4]) (c := ticket4) (by decide +kernel)

private def price5 : Price := ⟨(1204239250, 1207959552), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry50 k⟩
private def ticket5 : Entry := ⟨1433,6561,0,32236437006327839376,147573952589676412928,false,94⟩
theorem paid5 : Span 1433 6561 := Row314Shared32DirectBook.span (prices := #[price5]) (c := ticket5) (by decide +kernel)

private def price6 : Price := ⟨(9375378130, 9663676416), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry311 k⟩
private def ticket6 : Entry := ⟨542,729,0,857498193599057679,1152921504606846976,false,90⟩
theorem paid6 : Span 542 729 := Row314Shared32DirectBook.span (prices := #[price6]) (c := ticket6) (by decide +kernel)

private def price7 : Price := ⟨(184553362, 603979776), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry64 k⟩
private def ticket7 : Entry := ⟨2810,6561,0,63208748043667333448,147573952589676412928,false,93⟩
theorem paid7 : Span 2810 6561 := Row314Shared32DirectBook.span (prices := #[price7]) (c := ticket7) (by decide +kernel)

end CollatzConjecture.Row314Common17And44SharedDonors001
#print axioms CollatzConjecture.Row314Common17And44SharedDonors001.paid0
