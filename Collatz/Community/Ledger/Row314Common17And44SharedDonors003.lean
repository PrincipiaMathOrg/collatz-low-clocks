import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Common34C58
import Collatz.Community.Ledger.Row314Common34F15
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor004

namespace CollatzConjecture.Row314Common17And44SharedDonors003
open Row314Shared32DirectBook (Price Entry Span)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def price0 : Price := ⟨(71135587090, 86973087744), 1073741824, by
  intro k
  simpa only [val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry1873 k⟩
private def ticket0 : Entry := ⟨15203,19683,0,890519654634694739,1152921504606846976,true,90⟩
theorem paid0 : Span 15203 19683 := Row314Shared32DirectBook.span (prices := #[price0]) (c := ticket0) (by decide +kernel)

private def price1 : Price := ⟨(3451707279064882, 7599824371187712), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet485 k⟩
private def ticket1 : Entry := ⟨275213,531441,0,9782140257167994258166,18889465931478580854784,false,122⟩
theorem paid1 : Span 275213 531441 := Row314Shared32DirectBook.span (prices := #[price1]) (c := ticket1) (by decide +kernel)

private def price2 : Price := ⟨(21647757106, 28991029248), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet167 k⟩
private def ticket2 : Entry := ⟨225398,531441,0,62590021385149799837,147573952589676412928,true,97⟩
theorem paid2 : Span 225398 531441 := Row314Shared32DirectBook.span (prices := #[price2]) (c := ticket2) (by decide +kernel)

private def price3 : Price := ⟨(372019762, 1207959552), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def ticket3 : Entry := ⟨40232,59049,0,1686905910343160906892602782,2475880078570760549798248448,false,118⟩
theorem paid3 : Span 40232 59049 := Row314Shared32DirectBook.span (prices := #[price3]) (c := ticket3) (by decide +kernel)

private def price4 : Price := ⟨(18347083570, 38654705664), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 k⟩
private def ticket4 : Entry := ⟨8750,19683,0,8598969632062179594364287,19342813113834066795298816,false,116⟩
theorem paid4 : Span 8750 19683 := Row314Shared32DirectBook.span (prices := #[price4]) (c := ticket4) (by decide +kernel)

private def price5 : Price := ⟨(372019762, 1207959552), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def ticket5 : Entry := ⟨51896,59049,0,1087984320956346927500439279,1237940039285380274899124224,false,117⟩
theorem paid5 : Span 51896 59049 := Row314Shared32DirectBook.span (prices := #[price5]) (c := ticket5) (by decide +kernel)

private def price6 : Price := ⟨(43282019890, 77309411328), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 k⟩
private def ticket6 : Entry := ⟨42419,59049,0,217114889222710978352402,302231454903657293676544,true,111⟩
theorem paid6 : Span 42419 59049 := Row314Shared32DirectBook.span (prices := #[price6]) (c := ticket6) (by decide +kernel)

private def price7 : Price := ⟨(578518066, 1207959552), 1, by
  intro k
  simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 k⟩
private def ticket7 : Entry := ⟨57080,59049,0,292154523430614915465508,302231454903657293676544,false,105⟩
theorem paid7 : Span 57080 59049 := Row314Shared32DirectBook.span (prices := #[price7]) (c := ticket7) (by decide +kernel)

end CollatzConjecture.Row314Common17And44SharedDonors003
#print axioms CollatzConjecture.Row314Common17And44SharedDonors003.paid0
