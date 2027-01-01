import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Common34C17
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor000

namespace CollatzConjecture.Row314Common17And44Signed30Donors023
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨131615, 177147, 0, 1, 2, 542496097051300111643584354307890, 730166745731460135262101046296576, 1, true, 42, 106, 2, 0⟩
private def fee0 : Ray := ⟨2666778418, 4831838208, 1⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet225 j
  · decide +kernel

def entry1 : Entry := ⟨144170, 177147, 0, 1, 2, 10445720886699216058466824726162, 12834962327310822690154119954432, 1073741824, false, 42, 97, 2, 0⟩
private def fee1 : Ray := ⟨24487570, 21233664, 1073741824⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry3 j
  · decide +kernel

def entry2 : Entry := ⟨145466, 1594323, 0, 1, 2, 399724882722534073249315063851922, 4381000474388760811572606277779456, 1073741824, false, 42, 107, 2, 0⟩
private def fee2 : Ray := ⟨226698193810, 231928233984, 1073741824⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry78 j
  · decide +kernel

def entry3 : Entry := ⟨152513, 177147, 0, 1, 2, 78579217229647351341004022220850, 91270843216432516907762630787072, 1, true, 42, 103, 2, 0⟩
private def fee3 : Ray := ⟨161613874, 301989888, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 j
  · decide +kernel

def entry4 : Entry := ⟨160343, 531441, 0, 1, 2, 3872505063846605667378111784594, 12834962327310822690154119954432, 1073741824, false, 42, 97, 2, 0⟩
private def fee4 : Ray := ⟨9449580178, 10871635968, 1073741824⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry551 j
  · decide +kernel

def entry5 : Entry := ⟨170495, 177147, 0, 1, 2, 193016649059693664938894260306, 200546286364231604533658124288, 1073741824, false, 42, 91, 2, 0⟩
private def fee5 : Ray := ⟨3952834642, 5435817984, 1073741824⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry423 j
  · decide +kernel

def entry6 : Entry := ⟨185075, 531441, 0, 1, 2, 744968946667254762444617060146, 2139160387885137115025686659072, 1, true, 42, 96, 2, 0⟩
private def fee6 : Ray := ⟨21647757106, 28991029248, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet167 j
  · decide +kernel

def entry7 : Entry := ⟨210347, 531441, 0, 1, 2, 2312039068559271569138053572347698, 5841333965851681082096808370372608, 1, false, 42, 109, 2, 0⟩
private def fee7 : Ray := ⟨37674436402, 38654705664, 1⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors023

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors023.verified0
