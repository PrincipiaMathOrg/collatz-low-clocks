import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Common34F29
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Common34C2
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Floor003

namespace CollatzConjecture.Row314Common17And44Signed30Donors024
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨272069, 531441, 0, 1, 2, 2242842342340690643538241286737714, 4381000474388760811572606277779456, 1, false, 42, 107, 2, 0⟩
private def fee0 : Ray := ⟨181352532971314, 237494511599616, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet950 j
  · decide +kernel

def entry1 : Entry := ⟨277550, 1594323, 0, 1, 2, 2033800580109975664572929167950898, 11682667931703362164193616740745216, 1, false, 42, 110, 2, 0⟩
private def fee1 : Ray := ⟨3999368242, 4831838208, 1⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 j
  · decide +kernel

def entry2 : Entry := ⟨297746, 1594323, 0, 1, 2, 545447535385138054480948608730162, 2920666982925840541048404185186304, 1, false, 42, 108, 2, 0⟩
private def fee2 : Ray := ⟨3999368242, 4831838208, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 j
  · decide +kernel

def entry3 : Entry := ⟨300014, 1594323, 0, 1, 2, 34350145158600047825210810360530, 182541686432865033815525261574144, 1073741824, false, 42, 104, 2, 0⟩
private def fee3 : Ray := ⟨104015127250, 154618822656, 1073741824⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry31 j
  · decide +kernel

def entry4 : Entry := ⟨306818, 531441, 0, 1, 2, 53958401663518934147580102184059442, 93461343453626897313548933925961728, 1, true, 42, 113, 2, 0⟩
private def fee4 : Ray := ⟨13894730290, 38654705664, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 j
  · decide +kernel

def entry5 : Entry := ⟨337490, 531441, 0, 1, 2, 8150825839616879897429485102738, 12834962327310822690154119954432, 1073741824, false, 42, 97, 2, 0⟩
private def fee5 : Ray := ⟨2201822866, 10871635968, 1073741824⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry69 j
  · decide +kernel

def entry6 : Entry := ⟨362141, 531441, 0, 1, 2, 971797578316391630325182604562, 1426106925256758076683791106048, 1073741824, false, 42, 97, 2, 0⟩
private def fee6 : Ray := ⟨494380306, 603979776, 1073741824⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry84 j
  · decide +kernel

def entry7 : Entry := ⟨376478, 531441, 0, 1, 2, 4138068022066632931640814566204722, 5841333965851681082096808370372608, 1, false, 42, 109, 2, 0⟩
private def fee7 : Ray := ⟨412706098, 603979776, 1⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors024

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors024.verified0
