import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry2

namespace CollatzConjecture.Row314Common17And44Signed30Donors020
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨9872, 19683, 0, 1, 2, 5722630235134308183233608323634, 11408855402054064613470328848384, 1, false, 42, 100, 2, 0⟩
private def fee0 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry1 : Entry := ⟨12221, 19683, 0, 1, 2, 226693788154364413144490110437682, 365083372865730067631050523148288, 1, true, 42, 105, 2, 0⟩
private def fee1 : Ray := ⟨290319321394, 309237645312, 1⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 j
  · decide +kernel

def entry2 : Entry := ⟨12545, 19683, 0, 1, 2, 465406781999781668021788630846258, 730166745731460135262101046296576, 1, false, 42, 106, 2, 0⟩
private def fee2 : Ray := ⟨16391605042, 38654705664, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 j
  · decide +kernel

def entry3 : Entry := ⟨14381, 19683, 0, 1, 2, 25008544417925676773767658965714, 34226566206162193840410986545152, 1073741824, false, 42, 100, 2, 0⟩
private def fee3 : Ray := ⟨3583085266, 3623878656, 1073741824⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry5 j
  · decide +kernel

def entry4 : Entry := ⟨14408, 19683, 0, 1, 2, 1043978935006514664032750411986, 1426106925256758076683791106048, 1073741824, false, 42, 97, 2, 0⟩
private def fee4 : Ray := ⟨5695480018, 38654705664, 1073741824⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry153 j
  · decide +kernel

def entry5 : Entry := ⟨15218, 59049, 0, 1, 2, 192704931481930278337419904524522034, 747690747629015178508391471407693824, 1, false, 42, 116, 2, 0⟩
private def fee5 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry6 : Entry := ⟨16190, 59049, 0, 1, 2, 200207615341375379171590766629426, 730166745731460135262101046296576, 1, false, 42, 106, 2, 0⟩
private def fee6 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry7 : Entry := ⟨17810, 59049, 0, 1, 2, 483924956894084726204845926034, 1604370290913852836269264994304, 1073741824, false, 42, 94, 2, 0⟩
private def fee7 : Ray := ⟨45361014418, 86973087744, 1073741824⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common13OriginalPriceCarry2.carry332 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors020

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors020.verified0
