import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Carry004

namespace CollatzConjecture.Row314Common17And44Signed30Donors021
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨18188, 19683, 0, 1, 2, 43183441991612927671455791614562866, 46730671726813448656774466962980864, 1, false, 42, 112, 2, 0⟩
private def fee0 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry1 : Entry := ⟨18863, 19683, 0, 1, 2, 699781292975312081809676672039218, 730166745731460135262101046296576, 1, true, 42, 106, 2, 0⟩
private def fee1 : Ray := ⟨28965468466, 77309411328, 1⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 j
  · decide +kernel

def entry2 : Entry := ⟨18998, 19683, 0, 1, 2, 44049330959161506199881948893746, 45635421608216258453881315393536, 1, false, 42, 102, 2, 0⟩
private def fee2 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry3 : Entry := ⟨25181, 59049, 0, 1, 2, 159429257207610452581942220685456178, 373845373814507589254195735703846912, 1, false, 42, 115, 2, 0⟩
private def fee3 : Ray := ⟨5042746162, 19327352832, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 j
  · decide +kernel

def entry4 : Entry := ⟨25586, 59049, 0, 1, 2, 79098317588721545646945601289266, 182541686432865033815525261574144, 1, false, 42, 104, 2, 0⟩
private def fee4 : Ray := ⟨578518066, 1207959552, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 j
  · decide +kernel

def entry5 : Entry := ⟨29069, 59049, 0, 1, 2, 179731045373912766064971913925170, 365083372865730067631050523148288, 1, false, 42, 105, 2, 0⟩
private def fee5 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry6 : Entry := ⟨43325, 59049, 0, 1, 2, 267871887108300272104865938933810, 365083372865730067631050523148288, 1, true, 42, 105, 2, 0⟩
private def fee6 : Ray := ⟨161613874, 301989888, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 j
  · decide +kernel

def entry7 : Entry := ⟨45269, 59049, 0, 1, 2, 279891092799353113837530225470866, 365083372865730067631050523148288, 1073741824, false, 42, 105, 2, 0⟩
private def fee7 : Ray := ⟨11433045394, 19327352832, 1073741824⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry96 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors021

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors021.verified0
