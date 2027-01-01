import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor004

namespace CollatzConjecture.Row314Common17And44Signed30Donors018
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨2339, 6561, 0, 1, 2, 15893884777517789326440664978, 44565841414273689896368472064, 1073741824, false, 42, 92, 2, 0⟩
private def fee0 : Ray := ⟨184553362, 603979776, 1073741824⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry64 j
  · decide +kernel

def entry1 : Entry := ⟨2555, 6561, 0, 1, 2, 568887639153914287579478970419506, 1460333491462920270524202092593152, 1, true, 42, 107, 2, 0⟩
private def fee1 : Ray := ⟨290319321394, 309237645312, 1⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 j
  · decide +kernel

def entry2 : Entry := ⟨3716, 6561, 0, 1, 2, 807910704601123422688173508402, 1426106925256758076683791106048, 1, false, 42, 97, 2, 0⟩
private def fee2 : Ray := ⟨37674436402, 38654705664, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 j
  · decide +kernel

def entry3 : Entry := ⟨3932, 19683, 0, 1, 2, 142476787805299764284340778546, 713053462628379038341895553024, 1, true, 42, 96, 2, 0⟩
private def fee3 : Ray := ⟨43282019890, 77309411328, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet96 j
  · decide +kernel

def entry4 : Entry := ⟨4283, 6561, 0, 1, 2, 3814008885070420892102317893784114, 5841333965851681082096808370372608, 1, false, 42, 109, 2, 0⟩
private def fee4 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry5 : Entry := ⟨4688, 19683, 0, 1, 2, 10871315249484391000224331714354, 45635421608216258453881315393536, 1, true, 42, 102, 2, 0⟩
private def fee5 : Ray := ⟨269733682, 301989888, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 j
  · decide +kernel

def entry6 : Entry := ⟨4769, 177147, 0, 1, 2, 10307842600076048476803134601548941618, 382817662786055771396296433360739237888, 1, false, 42, 125, 2, 0⟩
private def fee6 : Ray := ⟨1460530, 603979776, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 j
  · decide +kernel

def entry7 : Entry := ⟨5012, 19683, 0, 1, 2, 371920499365606195472393640383026, 1460333491462920270524202092593152, 1, false, 42, 107, 2, 0⟩
private def fee7 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors018

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors018.verified0
