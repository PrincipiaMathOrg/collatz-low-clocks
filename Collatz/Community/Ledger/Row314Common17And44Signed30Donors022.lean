import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Exact62Wallet04
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Exact30ComplementWallet080

namespace CollatzConjecture.Row314Common17And44Signed30Donors022
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨50939, 59049, 0, 1, 2, 1290023360095261636845510697622999602, 1495381495258030357016782942815387648, 1, false, 42, 117, 2, 0⟩
private def fee0 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry1 : Entry := ⟨54098, 59049, 0, 1, 2, 10452447457694315730425937000754, 11408855402054064613470328848384, 1, true, 42, 100, 2, 0⟩
private def fee1 : Ray := ⟨28965468466, 77309411328, 1⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 j
  · decide +kernel

def entry2 : Entry := ⟨55313, 59049, 0, 1, 2, 10943690310500036142610384866457138, 11682667931703362164193616740745216, 1, true, 42, 110, 2, 0⟩
private def fee2 : Ray := ⟨43282019890, 77309411328, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 j
  · decide +kernel

def entry3 : Entry := ⟨70622, 177147, 0, 1, 2, 335340723471488454222082106936561458, 841152091082642075821940405333655552, 1, false, 42, 113, 2, 0⟩
private def fee3 : Ray := ⟨55751129468722, 89060441849856, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet106 j
  · decide +kernel

def entry4 : Entry := ⟨72080, 177147, 0, 1, 2, 244806136572028320593908024978, 601638859092694813600974372864, 1073741824, false, 42, 91, 2, 0⟩
private def fee4 : Ray := ⟨3240576658, 4076863488, 1073741824⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry280 j
  · decide +kernel

def entry5 : Entry := ⟨84149, 177147, 0, 1, 2, 2286365654093598406457720718994, 4813110872741558508807794982912, 1073741824, true, 42, 94, 2, 0⟩
private def fee5 : Ray := ⟨420628114, 254803968, 1073741824⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry57 j
  · decide +kernel

def entry6 : Entry := ⟨84716, 177147, 0, 1, 2, 174593602760100120221258712600370, 365083372865730067631050523148288, 1, true, 42, 105, 2, 0⟩
private def fee6 : Ray := ⟨269733682, 301989888, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 j
  · decide +kernel

def entry7 : Entry := ⟨96866, 177147, 0, 1, 2, 328986059243434179287057712658, 601638859092694813600974372864, 1073741824, false, 42, 91, 2, 0⟩
private def fee7 : Ray := ⟨100574447122, 260919263232, 1073741824⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Exact30ComplementWallets.ray1942 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors022

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors022.verified0
