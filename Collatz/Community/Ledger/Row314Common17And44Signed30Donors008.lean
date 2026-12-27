import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Exact62Wallet12
import Collatz.Community.Ledger.Row314Shared54Floor012

namespace CollatzConjecture.Row314Common17And44Signed30Donors008
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨7847, 19683, 0, 1, 1, 18195518717469716430952207911826, 45635421608216258453881315393536, 1073741824, false, 42, 102, 0, 0⟩
private def fee0 : Ray := ⟨72658357138, 77309411328, 1073741824⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry381 j
  · decide +kernel

def entry1 : Entry := ⟨1610, 6561, 0, 1, 1, 358551539560489557243466755426610, 1460333491462920270524202092593152, 1, true, 42, 107, 0, 0⟩
private def fee1 : Ray := ⟨290319321394, 309237645312, 1⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 j
  · decide +kernel

def entry2 : Entry := ⟨19106, 19683, 0, 1, 1, 1384366596178909595911894206514, 1426106925256758076683791106048, 1, true, 42, 97, 0, 0⟩
private def fee2 : Ray := ⟨161613874, 301989888, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 j
  · decide +kernel

def entry3 : Entry := ⟨1124, 6561, 0, 1, 1, 7824334010656686926537889190450, 45635421608216258453881315393536, 1, false, 42, 102, 0, 0⟩
private def fee3 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry4 : Entry := ⟨16271, 19683, 0, 1, 3, 9658042359150229567164901503355186, 11682667931703362164193616740745216, 1, true, 42, 110, 1, 0⟩
private def fee4 : Ray := ⟨290319321394, 309237645312, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 j
  · decide +kernel

def entry5 : Entry := ⟨18134, 59049, 0, 1, 1, 11825474065496071662458696255794, 38504886981932468070462359863296, 1, false, 42, 97, 0, 0⟩
private def fee5 : Ray := ⟨414337330, 8153726976, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet71 j
  · decide +kernel

def entry6 : Entry := ⟨29150, 59049, 0, 1, 1, 11264490350689997987714570356018, 22817710804108129226940657696768, 1, false, 42, 101, 0, 0⟩
private def fee6 : Ray := ⟨4174675674418, 4947802324992, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet303 j
  · decide +kernel

def entry7 : Entry := ⟨32930, 59049, 0, 1, 1, 397661178405552178939613563186, 713053462628379038341895553024, 1, false, 42, 96, 0, 0⟩
private def fee7 : Ray := ⟨93473074, 38654705664, 1⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet293 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors008

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors008.verified0
