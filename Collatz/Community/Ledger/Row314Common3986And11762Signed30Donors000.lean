import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry008

namespace CollatzConjecture.Row314Common3986And11762Signed30Donors000
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨17702, 19683, 0, 1, 3, 11273216730578145199586387602, 12534142897764475283353632768, 1073741824, false, 42, 87, 1, 0⟩
private def fee0 : Ray := ⟨17409682, 21233664, 1073741824⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry6 j
  · decide +kernel

def entry1 : Entry := ⟨1452617, 1594323, 0, 1, 3, 249475785540891877574091987119506, 273812529649297550723287892361216, 1073741824, false, 42, 103, 1, 0⟩
private def fee1 : Ray := ⟨95773158802, 57982058496, 1073741824⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry173 j
  · decide +kernel


end CollatzConjecture.Row314Common3986And11762Signed30Donors000

#print axioms CollatzConjecture.Row314Common3986And11762Signed30Donors000.verified0
