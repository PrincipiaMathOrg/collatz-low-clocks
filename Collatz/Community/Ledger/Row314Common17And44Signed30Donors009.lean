import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Carry014

namespace CollatzConjecture.Row314Common17And44Signed30Donors009
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨44783, 59049, 0, 1, 3, 2433570920302059697889990182546, 3208740581827705672538529988608, 1073741824, false, 42, 95, 1, 0⟩
private def fee0 : Ray := ⟨4021061266, 21743271936, 1073741824⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry1030 j
  · decide +kernel

def entry1 : Entry := ⟨64790, 177147, 0, 1, 3, 521593684826834287634771715346, 1426106925256758076683791106048, 1073741824, false, 42, 97, 1, 0⟩
private def fee1 : Ray := ⟨77380298002, 77309411328, 1073741824⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry417 j
  · decide +kernel

def entry2 : Entry := ⟨129671, 177147, 0, 1, 1, 66810411657158110477694428614418, 91270843216432516907762630787072, 1073741824, false, 42, 103, 0, 0⟩
private def fee2 : Ray := ⟨18914053906, 38654705664, 1073741824⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry185 j
  · decide +kernel

def entry3 : Entry := ⟨160343, 531441, 0, 1, 1, 10326680170257615113003840999218, 34226566206162193840410986545152, 1, false, 42, 100, 0, 0⟩
private def fee3 : Ray := ⟨6246272818, 14495514624, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 j
  · decide +kernel

def entry4 : Entry := ⟨255059, 531441, 0, 1, 1, 1401745517296716104437419656496946, 2920666982925840541048404185186304, 1, false, 42, 108, 0, 0⟩
private def fee4 : Ray := ⟨37674436402, 38654705664, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 j
  · decide +kernel

def entry5 : Entry := ⟨272069, 531441, 0, 1, 1, 747614114113563547845891290449714, 1460333491462920270524202092593152, 1, false, 42, 107, 0, 0⟩
private def fee5 : Ray := ⟨37674436402, 38654705664, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 j
  · decide +kernel

def entry6 : Entry := ⟨328445, 531441, 0, 1, 3, 126918045112253149556384047984018, 205359397236973163042465919270912, 1073741824, false, 42, 101, 1, 0⟩
private def fee6 : Ray := ⟨148074032530, 86973087744, 1073741824⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry294 j
  · decide +kernel

def entry7 : Entry := ⟨337490, 531441, 0, 1, 1, 21735535572311679726474169847602, 34226566206162193840410986545152, 1, false, 42, 100, 0, 0⟩
private def fee7 : Ray := ⟨1414434610, 14495514624, 1⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors009

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors009.verified0
