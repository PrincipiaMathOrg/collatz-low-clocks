import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor003

namespace CollatzConjecture.Row314Common17And44Signed30Donors000
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨395, 6561, 0, 1, 1, 184799800090795690180295732607320148274, 3062541302288446171170371466885913903104, 1, true, 42, 128, 0, 0⟩
private def fee0 : Ray := ⟨290319321394, 309237645312, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 j
  · decide +kernel

def entry1 : Entry := ⟨8981, 19683, 0, 1, 3, 666391038796400817923685939824434, 1460333491462920270524202092593152, 1, false, 42, 107, 1, 0⟩
private def fee1 : Ray := ⟨37674436402, 38654705664, 1⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 j
  · decide +kernel

def entry2 : Entry := ⟨844091, 1594323, 0, 1, 3, 1510064534533511765770664806450, 2852213850513516153367582212096, 1, false, 42, 98, 1, 0⟩
private def fee2 : Ray := ⟨161613874, 301989888, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 j
  · decide +kernel

def entry3 : Entry := ⟨1692053, 4782969, 0, 1, 1, 33063486515895675046702658526733618, 93461343453626897313548933925961728, 1, false, 42, 113, 0, 0⟩
private def fee3 : Ray := ⟨412706098, 603979776, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 j
  · decide +kernel

def entry4 : Entry := ⟨2091896, 4782969, 0, 1, 3, 20438298365301506290862196876153394, 46730671726813448656774466962980864, 1, false, 42, 112, 1, 0⟩
private def fee4 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry5 : Entry := ⟨4436603, 4782969, 0, 1, 1, 22193463112671914209168905238263447346, 23926103924128485712268527085046202368, 1, false, 42, 121, 0, 0⟩
private def fee5 : Ray := ⟨129222917938, 154618822656, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet81 j
  · decide +kernel

def entry6 : Entry := ⟨21052295, 43046721, 0, 1, 3, 2856744677987173997936318650502962, 5841333965851681082096808370372608, 1, false, 42, 109, 1, 0⟩
private def fee6 : Ray := ⟨269733682, 301989888, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 j
  · decide +kernel

def entry7 : Entry := ⟨35401202, 129140163, 0, 1, 1, 409929045328019998603541870987917618, 1495381495258030357016782942815387648, 1, false, 42, 117, 0, 0⟩
private def fee7 : Ray := ⟨1627863346, 2415919104, 1⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors000

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors000.verified0
