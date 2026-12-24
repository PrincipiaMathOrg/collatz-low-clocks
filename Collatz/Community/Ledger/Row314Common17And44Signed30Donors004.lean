import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Common34C28
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry3

namespace CollatzConjecture.Row314Common17And44Signed30Donors004
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨167336, 177147, 0, 1, 1, 2694263151432411808082248372786, 2852213850513516153367582212096, 1, false, 42, 98, 0, 0⟩
private def fee0 : Ray := ⟨975999538, 1207959552, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 j
  · decide +kernel

def entry1 : Entry := ⟨174302, 177147, 0, 1, 1, 179610978423830913974290178480914, 182541686432865033815525261574144, 1073741824, false, 42, 104, 0, 0⟩
private def fee1 : Ray := ⟨27758271250, 77309411328, 1073741824⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry338 j
  · decide +kernel

def entry2 : Entry := ⟨37898, 531441, 0, 1, 1, 52070726937950612355705010900786, 730166745731460135262101046296576, 1, true, 42, 106, 0, 0⟩
private def fee2 : Ray := ⟨269733682, 301989888, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 j
  · decide +kernel

def entry3 : Entry := ⟨58040, 531441, 0, 1, 1, 119616865617691751554861201624978, 1095250118597190202893151569444864, 1073741824, false, 42, 105, 0, 0⟩
private def fee3 : Ray := ⟨2930773906, 1811939328, 1073741824⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry325 j
  · decide +kernel

def entry4 : Entry := ⟨297746, 531441, 0, 1, 1, 86291504621476918775286925571794, 154019547927729872281849439453184, 1073741824, true, 42, 99, 0, 0⟩
private def fee4 : Ray := ⟨60224648914, 130459631616, 1073741824⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry897 j
  · decide +kernel

def entry5 : Entry := ⟨298961, 531441, 0, 1, 1, 3286039885300887039921400696742194, 5841333965851681082096808370372608, 1, false, 42, 109, 0, 0⟩
private def fee5 : Ray := ⟨33142546738, 38654705664, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 j
  · decide +kernel

def entry6 : Entry := ⟨444032, 531441, 0, 1, 1, 117134108167533537035060489552301874, 140192015180440345970323400888942592, 1, false, 42, 112, 0, 0⟩
private def fee6 : Ray := ⟨912215936818, 927712935936, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet125 j
  · decide +kernel

def entry7 : Entry := ⟨456668, 531441, 0, 1, 1, 88232984286512835797555872466962, 102679698618486581521232959635456, 1073741824, false, 42, 100, 0, 0⟩
private def fee7 : Ray := ⟨8399816722, 10871635968, 1073741824⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common13OriginalPriceCarry3.carry427 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors004

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors004.verified0
