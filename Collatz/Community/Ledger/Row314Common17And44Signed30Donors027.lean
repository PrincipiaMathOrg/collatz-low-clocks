import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor000

namespace CollatzConjecture.Row314Common17And44Signed30Donors027
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨4354712, 4782969, 0, 1, 2, 10636628586144342608023768986499378, 11682667931703362164193616740745216, 1, false, 42, 110, 2, 0⟩
private def fee0 : Ray := ⟨1627863346, 2415919104, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors027

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors027.verified0
