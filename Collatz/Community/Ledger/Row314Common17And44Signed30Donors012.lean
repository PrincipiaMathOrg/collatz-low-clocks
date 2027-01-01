import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry010

namespace CollatzConjecture.Row314Common17And44Signed30Donors012
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨1258892, 4782969, 0, 1, 1, 192182248041388068326418658086706, 730166745731460135262101046296576, 1, false, 42, 106, 0, 0⟩
private def fee0 : Ray := ⟨269733682, 301989888, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 j
  · decide +kernel

def entry1 : Entry := ⟨1747781, 4782969, 0, 1, 3, 1067263638870482047316917383169042, 2920666982925840541048404185186304, 1073741824, false, 42, 108, 1, 0⟩
private def fee1 : Ray := ⟨25375900690, 19327352832, 1073741824⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry102 j
  · decide +kernel

def entry2 : Entry := ⟨2307680, 4782969, 0, 1, 3, 445866953624975777563033425036946, 924117287566379233691096636719104, 1073741824, false, 42, 100, 1, 0⟩
private def fee2 : Ray := ⟨1100105362, 764411904, 1073741824⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry9 j
  · decide +kernel

def entry3 : Entry := ⟨2508641, 4782969, 0, 1, 1, 6127497443678740699707878226488722, 11682667931703362164193616740745216, 1073741824, true, 42, 110, 0, 0⟩
private def fee3 : Ray := ⟨4362825106, 4831838208, 1073741824⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry76 j
  · decide +kernel

def entry4 : Entry := ⟨2564288, 4782969, 0, 1, 1, 200429386805326380129777725214902578, 373845373814507589254195735703846912, 1, true, 42, 115, 0, 0⟩
private def fee4 : Ray := ⟨290319321394, 309237645312, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 j
  · decide +kernel

def entry5 : Entry := ⟨3077180, 4782969, 0, 1, 1, 3758092793818793363202809687492914, 5841333965851681082096808370372608, 1, true, 42, 109, 0, 0⟩
private def fee5 : Ray := ⟨1843185970, 9663676416, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 j
  · decide +kernel

def entry6 : Entry := ⟨3563585, 4782969, 0, 1, 1, 17408513732469323727870348260436370, 23365335863406724328387233481490432, 1073741824, false, 42, 111, 0, 0⟩
private def fee6 : Ray := ⟨51554707858, 77309411328, 1073741824⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry136 j
  · decide +kernel

def entry7 : Entry := ⟨3578813, 4782969, 0, 1, 3, 2458533404137377974443609273869970, 3285750355791570608679454708334592, 1073741824, false, 42, 105, 1, 0⟩
private def fee7 : Ray := ⟨6883845778, 10871635968, 1073741824⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry217 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors012

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors012.verified0
