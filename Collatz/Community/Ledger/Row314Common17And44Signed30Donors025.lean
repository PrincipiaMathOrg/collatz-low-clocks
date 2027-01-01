import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Common34C31
import Collatz.Community.Ledger.Row314Shared54Floor001

namespace CollatzConjecture.Row314Common17And44Signed30Donors025
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨424673, 531441, 0, 1, 2, 2333901692002814274374558232758578, 2920666982925840541048404185186304, 1, false, 42, 108, 2, 0⟩
private def fee0 : Ray := ⟨1460530, 603979776, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 j
  · decide +kernel

def entry1 : Entry := ⟨487124, 531441, 0, 1, 2, 10708467151389292797634403881488946, 11682667931703362164193616740745216, 1, false, 42, 110, 2, 0⟩
private def fee1 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry2 : Entry := ⟨490526, 531441, 0, 1, 2, 3032789996287581072366911313872530, 3285750355791570608679454708334592, 1073741824, false, 42, 105, 2, 0⟩
private def fee2 : Ray := ⟨3652126354, 10871635968, 1073741824⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry993 j
  · decide +kernel

def entry3 : Entry := ⟨520901, 531441, 0, 1, 2, 46903242627631338465096071272762444594, 47852207848256971424537054170092404736, 1, false, 42, 122, 2, 0⟩
private def fee3 : Ray := ⟨16391605042, 38654705664, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 j
  · decide +kernel

def entry4 : Entry := ⟨767060, 1594323, 0, 1, 3, 4215575116302086941195308240899890, 8762000948777521623145212555558912, 1, false, 42, 108, 1, 0⟩
private def fee4 : Ray := ⟨6246272818, 14495514624, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 j
  · decide +kernel

def entry5 : Entry := ⟨811772, 1594323, 0, 1, 2, 194917219229987297080730730935259056434, 382817662786055771396296433360739237888, 1, true, 42, 125, 2, 0⟩
private def fee5 : Ray := ⟨290319321394, 309237645312, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 j
  · decide +kernel

def entry6 : Entry := ⟨1026503, 1594323, 0, 1, 2, 481400237727916561326282439575997234, 747690747629015178508391471407693824, 1, false, 42, 116, 2, 0⟩
private def fee6 : Ray := ⟨16391605042, 38654705664, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 j
  · decide +kernel

def entry7 : Entry := ⟨1166066, 4782969, 0, 1, 2, 729134924375577898298373588413878834, 2990762990516060714033565885630775296, 1, false, 42, 118, 2, 0⟩
private def fee7 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors025

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors025.verified0
