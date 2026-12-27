import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Common34C24
import Collatz.Community.Ledger.Row314Shared54Carry021
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Carry000

namespace CollatzConjecture.Row314Common17And44Signed30Donors015
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨9124883, 14348907, 0, 1, 1, 16716027518025453282943573758232210, 26286002846332564869435637666676736, 1073741824, false, 42, 108, 0, 0⟩
private def fee0 : Ray := ⟨1357563538, 2717908992, 1073741824⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry56 j
  · decide +kernel

def entry1 : Entry := ⟨9230507, 14348907, 0, 1, 1, 6341070709172197321934641581672082, 9857251067374711826038364125003776, 1073741824, false, 42, 105, 0, 0⟩
private def fee1 : Ray := ⟨420628114, 254803968, 1073741824⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry57 j
  · decide +kernel

def entry2 : Entry := ⟨9710108, 14348907, 0, 1, 1, 494114194128229937392748384532178, 730166745731460135262101046296576, 1073741824, false, 42, 106, 0, 0⟩
private def fee2 : Ray := ⟨29342349010, 38654705664, 1073741824⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry789 j
  · decide +kernel

def entry3 : Entry := ⟨11519567, 14348907, 0, 1, 1, 6677086039102921597282232047455634, 8317055588097413103219869730471936, 1073741824, false, 42, 100, 0, 0⟩
private def fee3 : Ray := ⟨19845041554, 27518828544, 1073741824⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry439 j
  · decide +kernel

def entry4 : Entry := ⟨13789754, 14348907, 0, 1, 1, 56838786219819053448525034755531058, 59143506404248270956230184750022656, 1, true, 42, 106, 0, 0⟩
private def fee4 : Ray := ⟨797778226, 3057647616, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 j
  · decide +kernel

def entry5 : Entry := ⟨13907852, 14348907, 0, 1, 1, 2830892051866997211787641086005042, 2920666982925840541048404185186304, 1, false, 42, 108, 0, 0⟩
private def fee5 : Ray := ⟨31129325362, 19327352832, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet176 j
  · decide +kernel

def entry6 : Entry := ⟨13483736, 14348907, 0, 1, 1, 3087635408661556000124573535544978, 3285750355791570608679454708334592, 1073741824, false, 42, 105, 0, 0⟩
private def fee6 : Ray := ⟨24487570, 21233664, 1073741824⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry3 j
  · decide +kernel

def entry7 : Entry := ⟨1894337, 4782969, 0, 1, 1, 2369037179196375931734470177977667890, 5981525981032121428067131771261550592, 1, false, 42, 119, 0, 0⟩
private def fee7 : Ray := ⟨214237057330, 309237645312, 1⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet190 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors015

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors015.verified0
