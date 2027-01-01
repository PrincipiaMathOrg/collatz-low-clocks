import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Carry022
import Collatz.Community.Ledger.Row314Shared54Carry005

namespace CollatzConjecture.Row314Common17And44Signed30Donors011
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨969722, 1594323, 0, 1, 1, 113692903331690316979757880892117810, 186922686907253794627097867851923456, 1, false, 42, 114, 0, 0⟩
private def fee0 : Ray := ⟨22383350578, 38654705664, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 j
  · decide +kernel

def entry1 : Entry := ⟨1052342, 1594323, 0, 1, 1, 1927804575111659950553931388301362, 2920666982925840541048404185186304, 1, false, 42, 108, 0, 0⟩
private def fee1 : Ray := ⟨1493970994, 4831838208, 1⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 j
  · decide +kernel

def entry2 : Entry := ⟨1166066, 1594323, 0, 1, 1, 18774645765438655141883012294290, 25669924654621645380308239908864, 1073741824, false, 42, 98, 0, 0⟩
private def fee2 : Ray := ⟨17409682, 21233664, 1073741824⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry6 j
  · decide +kernel

def entry3 : Entry := ⟨1286918, 1594323, 0, 1, 1, 4715056549761320633402382260933170, 5841333965851681082096808370372608, 1, false, 42, 109, 0, 0⟩
private def fee3 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry4 : Entry := ⟨1363868, 1594323, 0, 1, 3, 4996988535107004575280957307696690, 5841333965851681082096808370372608, 1, true, 42, 109, 1, 0⟩
private def fee4 : Ray := ⟨43282019890, 77309411328, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 j
  · decide +kernel

def entry5 : Entry := ⟨857537, 4782969, 0, 1, 1, 1047292023844134745907014497673522, 5841333965851681082096808370372608, 1, false, 42, 109, 0, 0⟩
private def fee5 : Ray := ⟨33142546738, 38654705664, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 j
  · decide +kernel

def entry6 : Entry := ⟨960002, 4782969, 0, 1, 1, 329746009482046797267548475277714, 1642875177895785304339727354167296, 1073741824, false, 42, 104, 0, 0⟩
private def fee6 : Ray := ⟨64156647826, 86973087744, 1073741824⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry445 j
  · decide +kernel

def entry7 : Entry := ⟨1020671, 4782969, 0, 1, 1, 4986095840620338926004292932384466, 23365335863406724328387233481490432, 1073741824, false, 42, 111, 0, 0⟩
private def fee7 : Ray := ⟨172013266, 301989888, 1073741824⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry119 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors011

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors011.verified0
