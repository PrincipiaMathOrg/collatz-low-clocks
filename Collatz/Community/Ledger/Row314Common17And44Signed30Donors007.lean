import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor005

namespace CollatzConjecture.Row314Common17And44Signed30Donors007
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨36576431, 43046721, 0, 1, 1, 81319226233484111695836935425459033906, 95704415696513942849074108340184809472, 1, false, 42, 123, 0, 0⟩
private def fee0 : Ray := ⟨63657547570, 154618822656, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 j
  · decide +kernel

def entry1 : Entry := ⟨12302, 59049, 0, 1, 3, 608523170308656048962799970062898, 2920666982925840541048404185186304, 1, false, 42, 108, 1, 0⟩
private def fee1 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry2 : Entry := ⟨24938, 177147, 0, 1, 1, 210521065172207585119725699773581618, 1495381495258030357016782942815387648, 1, true, 42, 117, 0, 0⟩
private def fee2 : Ray := ⟨290319321394, 309237645312, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 j
  · decide +kernel

def entry3 : Entry := ⟨514070, 531441, 0, 1, 1, 5924884888224330819410670710485940308018, 6125082604576892342340742933771827806208, 1, true, 42, 129, 0, 0⟩
private def fee3 : Ray := ⟨161613874, 301989888, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 j
  · decide +kernel

def entry4 : Entry := ⟨491255, 4782969, 0, 1, 3, 307179489499639240427560577067160114, 2990762990516060714033565885630775296, 1, false, 42, 118, 1, 0⟩
private def fee4 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry5 : Entry := ⟨1259, 2187, 0, 1, 1, 26920963446590024254174960312994098, 46730671726813448656774466962980864, 1, true, 42, 112, 0, 0⟩
private def fee5 : Ray := ⟨290319321394, 309237645312, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 j
  · decide +kernel

def entry6 : Entry := ⟨800, 2187, 0, 1, 1, 130564053365256541443684533554, 356526731314189519170947776512, 1, false, 42, 95, 0, 0⟩
private def fee6 : Ray := ⟨363824434, 603979776, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 j
  · decide +kernel

def entry7 : Entry := ⟨4688, 6561, 0, 1, 1, 2038371609278323312515753396274, 2852213850513516153367582212096, 1, false, 42, 98, 0, 0⟩
private def fee7 : Ray := ⟨80683943986, 309237645312, 1⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet134 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors007

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors007.verified0
