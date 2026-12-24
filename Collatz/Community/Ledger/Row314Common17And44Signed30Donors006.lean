import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Exact30ComplementWallet053
import Collatz.Community.Ledger.Row314Exact30ComplementWallet120
import Collatz.Community.Ledger.Row314Exact30ComplementWallet029
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor012
import Collatz.Community.Ledger.Row314Shared54Floor000

namespace CollatzConjecture.Row314Common17And44Signed30Donors006
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨16269326, 43046721, 0, 1, 1, 13246245424021923266220048881341234, 35048003795110086492580850222235648, 1, false, 42, 110, 0, 0⟩
private def fee0 : Ray := ⟨211767579442, 927712935936, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray1283 j
  · decide +kernel

def entry1 : Entry := ⟨24858134, 43046721, 0, 1, 1, 3201892966646602926026513041767826, 5544703725398275402146579820314624, 1073741824, true, 42, 101, 0, 0⟩
private def fee1 : Ray := ⟨28074229138, 146767085568, 1073741824⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Exact30ComplementWallets.ray2901 j
  · decide +kernel

def entry2 : Entry := ⟨30618233, 43046721, 0, 1, 1, 24928913355725285430413665622086450, 35048003795110086492580850222235648, 1, false, 42, 110, 0, 0⟩
private def fee2 : Ray := ⟨830242870066, 927712935936, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Exact30ComplementWallets.ray699 j
  · decide +kernel

def entry3 : Entry := ⟨39207041, 43046721, 0, 1, 3, 170249567169779952818124151123478578, 186922686907253794627097867851923456, 1, true, 42, 114, 1, 0⟩
private def fee3 : Ray := ⟨161613874, 301989888, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 j
  · decide +kernel

def entry4 : Entry := ⟨78447923, 129140163, 0, 1, 1, 3633558174989453803769878071175432498, 5981525981032121428067131771261550592, 1, false, 42, 119, 0, 0⟩
private def fee4 : Ray := ⟨93473074, 38654705664, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet293 j
  · decide +kernel

def entry5 : Entry := ⟨553544, 1594323, 0, 1, 1, 2076770656421383752181755261840298546, 5981525981032121428067131771261550592, 1, false, 42, 119, 0, 0⟩
private def fee5 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry6 : Entry := ⟨6703388, 43046721, 0, 1, 1, 931464556581492364531081345157433394, 5981525981032121428067131771261550592, 1, true, 42, 119, 0, 0⟩
private def fee6 : Ray := ⟨161613874, 301989888, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 j
  · decide +kernel

def entry7 : Entry := ⟨7878617, 43046721, 0, 1, 1, 34211489132437792571199602579360050, 186922686907253794627097867851923456, 1, false, 42, 114, 0, 0⟩
private def fee7 : Ray := ⟨1460530, 603979776, 1⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors006

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors006.verified0
