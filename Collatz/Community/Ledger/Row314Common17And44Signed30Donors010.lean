import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry013

namespace CollatzConjecture.Row314Common17And44Signed30Donors010
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨429695, 531441, 0, 1, 1, 590375337378900570329000125236274, 730166745731460135262101046296576, 1, false, 42, 106, 0, 0⟩
private def fee0 : Ray := ⟨3999368242, 4831838208, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 j
  · decide +kernel

def entry1 : Entry := ⟨70622, 1594323, 0, 1, 1, 8085954944817912187060864648498, 182541686432865033815525261574144, 1, false, 42, 104, 0, 0⟩
private def fee1 : Ray := ⟨363824434, 603979776, 1⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 j
  · decide +kernel

def entry2 : Entry := ⟨81152, 1594323, 0, 1, 1, 36295254473864546018045348146, 713053462628379038341895553024, 1, false, 42, 96, 0, 0⟩
private def fee2 : Ray := ⟨454445362, 603979776, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 j
  · decide +kernel

def entry3 : Entry := ⟨277550, 1594323, 0, 1, 1, 65081618563519221266319360155338546, 373845373814507589254195735703846912, 1, false, 42, 115, 0, 0⟩
private def fee3 : Ray := ⟨18347083570, 38654705664, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 j
  · decide +kernel

def entry4 : Entry := ⟨419975, 1594323, 0, 1, 3, 1502657980179275670033160249138, 5704427701027032306735164424192, 1, false, 42, 99, 1, 0⟩
private def fee4 : Ray := ⟨21108399922, 77309411328, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 j
  · decide +kernel

def entry5 : Entry := ⟨457964, 1594323, 0, 1, 3, 13108649541492805432148148454450, 45635421608216258453881315393536, 1, false, 42, 102, 1, 0⟩
private def fee5 : Ray := ⟨3999368242, 4831838208, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 j
  · decide +kernel

def entry6 : Entry := ⟨579707, 1594323, 0, 1, 1, 597361842894105031142421825169042, 1642875177895785304339727354167296, 1073741824, false, 42, 104, 0, 0⟩
private def fee6 : Ray := ⟨17409682, 21233664, 1073741824⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry6 j
  · decide +kernel

def entry7 : Entry := ⟨833156, 1594323, 0, 1, 1, 419203694607392938456752814162, 802185145456926418134632497152, 1073741824, false, 42, 93, 0, 0⟩
private def fee7 : Ray := ⟨41121874, 339738624, 1073741824⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry270 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors010

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors010.verified0
