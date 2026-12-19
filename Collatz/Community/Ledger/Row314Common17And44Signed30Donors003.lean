import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Common34C39
import Collatz.Community.Ledger.Row314Common34C28
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Common34C52

namespace CollatzConjecture.Row314Common17And44Signed30Donors003
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨20726, 177147, 0, 1, 1, 5339525872908791123403605242642, 45635421608216258453881315393536, 1073741824, false, 42, 102, 0, 0⟩
private def fee0 : Ray := ⟨16946262802, 38654705664, 1073741824⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry1256 j
  · decide +kernel

def entry1 : Entry := ⟨22184, 177147, 0, 1, 1, 6429516807098466480994623633106, 51339849309243290760616479817728, 1073741824, true, 42, 99, 0, 0⟩
private def fee1 : Ray := ⟨21569943250, 43486543872, 1073741824⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry896 j
  · decide +kernel

def entry2 : Entry := ⟨22589, 177147, 0, 1, 1, 818361482834394298567609132690, 6417481163655411345077059977216, 1073741824, false, 42, 96, 0, 0⟩
private def fee2 : Ray := ⟨17409682, 21233664, 1073741824⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry6 j
  · decide +kernel

def entry3 : Entry := ⟨23615, 177147, 0, 1, 1, 389361322864038708394275084472882, 2920666982925840541048404185186304, 1, false, 42, 108, 0, 0⟩
private def fee3 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry4 : Entry := ⟨53450, 177147, 0, 1, 1, 484089721800586654485864564370, 1604370290913852836269264994304, 1073741824, false, 42, 94, 0, 0⟩
private def fee4 : Ray := ⟨922273426, 1358954496, 1073741824⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry265 j
  · decide +kernel

def entry5 : Entry := ⟨75239, 177147, 0, 1, 1, 58148397567052219652058660114226, 136906264824648775361643946180608, 1, false, 42, 102, 0, 0⟩
private def fee5 : Ray := ⟨6246272818, 14495514624, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 j
  · decide +kernel

def entry6 : Entry := ⟨84635, 177147, 0, 1, 1, 43606667336931096577047345795634, 91270843216432516907762630787072, 1, false, 42, 103, 0, 0⟩
private def fee6 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry7 : Entry := ⟨163367, 177147, 0, 1, 1, 986384607940247313573486555922, 1069580193942568557512843329536, 1073741824, false, 42, 95, 0, 0⟩
private def fee7 : Ray := ⟨224162578, 452984832, 1073741824⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry1685 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors003

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors003.verified0
