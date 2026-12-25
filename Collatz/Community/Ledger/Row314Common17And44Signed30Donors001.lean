import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor003

namespace CollatzConjecture.Row314Common17And44Signed30Donors001
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨121494644, 129140163, 0, 1, 3, 175856255270838362910174637478512690, 186922686907253794627097867851923456, 1, false, 42, 114, 1, 0⟩
private def fee0 : Ray := ⟨161613874, 301989888, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 j
  · decide +kernel

def entry1 : Entry := ⟨9116, 59049, 0, 1, 1, 112734507256490808782687267135794, 730166745731460135262101046296576, 1, false, 42, 106, 0, 0⟩
private def fee1 : Ray := ⟨33142546738, 38654705664, 1⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 j
  · decide +kernel

def entry2 : Entry := ⟨117683, 177147, 0, 1, 1, 7947403316331276625298821883946435634, 11963051962064242856134263542523101184, 1, false, 42, 120, 0, 0⟩
private def fee2 : Ray := ⟨3999368242, 4831838208, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 j
  · decide +kernel

def entry3 : Entry := ⟨274013, 531441, 0, 1, 1, 3011823933238348132241715544378162, 5841333965851681082096808370372608, 1, false, 42, 109, 0, 0⟩
private def fee3 : Ray := ⟨825412402, 1207959552, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 j
  · decide +kernel

def entry4 : Entry := ⟨519281, 531441, 0, 1, 1, 91322996066637872061521444413524274, 93461343453626897313548933925961728, 1, false, 42, 113, 0, 0⟩
private def fee4 : Ray := ⟨454445362, 603979776, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 j
  · decide +kernel

def entry5 : Entry := ⟨83987, 1594323, 0, 1, 1, 2461741540248441102287004718204978, 46730671726813448656774466962980864, 1, true, 42, 112, 0, 0⟩
private def fee5 : Ray := ⟨161613874, 301989888, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 j
  · decide +kernel

def entry6 : Entry := ⟨1428344, 1594323, 0, 1, 1, 85741041447331409087897999658625091890, 95704415696513942849074108340184809472, 1, true, 42, 123, 0, 0⟩
private def fee6 : Ray := ⟨290319321394, 309237645312, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 j
  · decide +kernel

def entry7 : Entry := ⟨22227524, 43046721, 0, 1, 1, 49417754334646130746145545442617336114, 95704415696513942849074108340184809472, 1, false, 42, 123, 0, 0⟩
private def fee7 : Ray := ⟨143387140402, 154618822656, 1⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet75 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors001

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors001.verified0
