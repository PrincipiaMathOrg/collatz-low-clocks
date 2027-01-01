import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Common34C39
import Collatz.Community.Ledger.Row314Common34C67
import Collatz.Community.Ledger.Row314Shared54Floor000

namespace CollatzConjecture.Row314Common17And44Signed30Donors002
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨71, 19683, 0, 1, 1, 5209693152826682245942087570, 1426106925256758076683791106048, 1073741824, false, 42, 97, 0, 0⟩
private def fee0 : Ray := ⟨184553362, 603979776, 1073741824⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry64 j
  · decide +kernel

def entry1 : Entry := ⟨7658, 19683, 0, 1, 1, 19976983323731341773129637734034, 51339849309243290760616479817728, 1073741824, false, 42, 99, 0, 0⟩
private def fee1 : Ray := ⟨152861451922, 173946175488, 1073741824⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry47 j
  · decide +kernel

def entry2 : Entry := ⟨13031, 19683, 0, 1, 1, 944210137766329942614427815730, 1426106925256758076683791106048, 1, true, 42, 97, 0, 0⟩
private def fee2 : Ray := ⟨269733682, 301989888, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 j
  · decide +kernel

def entry3 : Entry := ⟨25667, 59049, 0, 1, 1, 317394870829140586064752283051314, 730166745731460135262101046296576, 1, false, 42, 106, 0, 0⟩
private def fee3 : Ray := ⟨96301573426, 154618822656, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet43 j
  · decide +kernel

def entry4 : Entry := ⟨39518, 59049, 0, 1, 1, 30541784495415223797241400314162, 45635421608216258453881315393536, 1, true, 42, 102, 0, 0⟩
private def fee4 : Ray := ⟨1843185970, 9663676416, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 j
  · decide +kernel

def entry5 : Entry := ⟨51587, 59049, 0, 1, 1, 358822700207184205652066022786706, 410718794473946326084931838541824, 1073741824, false, 42, 102, 0, 0⟩
private def fee5 : Ray := ⟨51101107858, 173946175488, 1073741824⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry1271 j
  · decide +kernel

def entry6 : Entry := ⟨56933, 59049, 0, 1, 1, 198003558906939467381319733626514, 205359397236973163042465919270912, 1073741824, false, 42, 101, 0, 0⟩
private def fee6 : Ray := ⟨137529935506, 173946175488, 1073741824⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry2162 j
  · decide +kernel

def entry7 : Entry := ⟨57581, 59049, 0, 1, 1, 178006364421343889072179253121586, 182541686432865033815525261574144, 1, false, 42, 104, 0, 0⟩
private def fee7 : Ray := ⟨674009650, 1207959552, 1⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors002

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors002.verified0
