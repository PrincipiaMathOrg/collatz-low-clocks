import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor000

namespace CollatzConjecture.Row314Common1016And2285Signed30Donors000
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨800, 2187, 0, 1, 1, 130564053365256541443684533554, 356526731314189519170947776512, 1, false, 42, 95, 0, 0⟩
private def fee0 : Ray := ⟨363824434, 603979776, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 j
  · decide +kernel

def entry1 : Entry := ⟨417194, 531441, 0, 1, 3, 586956537918597749141714165434146610, 747690747629015178508391471407693824, 1, false, 42, 116, 1, 0⟩
private def fee1 : Ray := ⟨198693347122, 309237645312, 1⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 j
  · decide +kernel

def entry2 : Entry := ⟨423755, 531441, 0, 1, 3, 9538996606229221305478960957398521650, 11963051962064242856134263542523101184, 1, false, 42, 120, 1, 0⟩
private def fee2 : Ray := ⟨63657547570, 154618822656, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 j
  · decide +kernel

def entry3 : Entry := ⟨851543, 1594323, 0, 1, 2, 779978763431632477404264886847794, 1460333491462920270524202092593152, 1, false, 42, 107, 2, 0⟩
private def fee3 : Ray := ⟨1460530, 603979776, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 j
  · decide +kernel


end CollatzConjecture.Row314Common1016And2285Signed30Donors000

#print axioms CollatzConjecture.Row314Common1016And2285Signed30Donors000.verified0
