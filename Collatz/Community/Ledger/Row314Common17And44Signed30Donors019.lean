import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Carry014

namespace CollatzConjecture.Row314Common17And44Signed30Donors019
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨5255, 6561, 0, 1, 2, 73115495231659773388434480137266, 91270843216432516907762630787072, 1, false, 42, 103, 2, 0⟩
private def fee0 : Ray := ⟨3999368242, 4831838208, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 j
  · decide +kernel

def entry1 : Entry := ⟨5552, 6561, 0, 1, 2, 1235953555007347003743840183816754, 1460333491462920270524202092593152, 1, false, 42, 107, 2, 0⟩
private def fee1 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry2 : Entry := ⟨5741, 19683, 0, 1, 2, 1664089550684937434647695986578, 5704427701027032306735164424192, 1073741824, true, 42, 99, 2, 0⟩
private def fee2 : Ray := ⟨3959426962, 38654705664, 1073741824⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry170 j
  · decide +kernel

def entry3 : Entry := ⟨6146, 6561, 0, 1, 2, 83506153418513687915333630866, 89131682828547379792736944128, 1073741824, false, 42, 93, 2, 0⟩
private def fee3 : Ray := ⟨1204239250, 1207959552, 1073741824⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry50 j
  · decide +kernel

def entry4 : Entry := ⟨6470, 59049, 0, 1, 2, 640124467446775694755980571314994, 5841333965851681082096808370372608, 1, false, 42, 109, 2, 0⟩
private def fee4 : Ray := ⟨16391605042, 38654705664, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 j
  · decide +kernel

def entry5 : Entry := ⟨6956, 19683, 0, 1, 2, 9072966228367505207784971388562, 25669924654621645380308239908864, 1073741824, false, 42, 98, 2, 0⟩
private def fee5 : Ray := ⟨10365650578, 5435817984, 1073741824⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry1067 j
  · decide +kernel

def entry6 : Entry := ⟨7658, 19683, 0, 1, 2, 145467953233784134939360577673381682, 373845373814507589254195735703846912, 1, false, 42, 115, 2, 0⟩
private def fee6 : Ray := ⟨18347083570, 38654705664, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 j
  · decide +kernel

def entry7 : Entry := ⟨8171, 19683, 0, 1, 2, 37005310689766638748805035666, 89131682828547379792736944128, 1073741824, false, 42, 93, 2, 0⟩
private def fee7 : Ray := ⟨103556773522, 154618822656, 1073741824⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry286 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors019

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors019.verified0
