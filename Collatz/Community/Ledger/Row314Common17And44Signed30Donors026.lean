import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Common34C71
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001

namespace CollatzConjecture.Row314Common17And44Signed30Donors026
open Row314Common13WalletAffine (Ray val)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30RegisteredPages (verified)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entry0 : Entry := ⟨1260755, 1594323, 0, 1, 2, 40598434641302825037573848644306, 51339849309243290760616479817728, 1073741824, false, 42, 99, 2, 0⟩
private def fee0 : Ray := ⟨1949383378, 5435817984, 1073741824⟩
theorem verified0 : Verified entry0 := by
  apply verified (r := fee0)
  · intro j
    simpa only [fee0, val, Nat.one_mul, show (2 : Nat)^30 = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry2275 j
  · decide +kernel

def entry1 : Entry := ⟨1298501, 1594323, 0, 1, 3, 7136242099227927482243712426086194, 8762000948777521623145212555558912, 1, false, 42, 108, 1, 0⟩
private def fee1 : Ray := ⟨1414434610, 14495514624, 1⟩
theorem verified1 : Verified entry1 := by
  apply verified (r := fee1)
  · intro j
    simpa only [fee1, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 j
  · decide +kernel

def entry2 : Entry := ⟨1360628, 4782969, 0, 1, 2, 6646823619561862440479713859175730, 23365335863406724328387233481490432, 1, false, 42, 111, 2, 0⟩
private def fee2 : Ray := ⟨363824434, 603979776, 1⟩
theorem verified2 : Verified entry2 := by
  apply verified (r := fee2)
  · intro j
    simpa only [fee2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 j
  · decide +kernel

def entry3 : Entry := ⟨1492577, 1594323, 0, 1, 2, 683569609613940280284425177418034, 730166745731460135262101046296576, 1, false, 42, 106, 2, 0⟩
private def fee3 : Ray := ⟨1460530, 603979776, 1⟩
theorem verified3 : Verified entry3 := by
  apply verified (r := fee3)
  · intro j
    simpa only [fee3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 j
  · decide +kernel

def entry4 : Entry := ⟨2555459, 4782969, 0, 1, 3, 38349944917248585579205566870965882674, 71778311772385457136805581255138607104, 1, false, 42, 121, 1, 0⟩
private def fee4 : Ray := ⟨6246272818, 14495514624, 1⟩
theorem verified4 : Verified entry4 := by
  apply verified (r := fee4)
  · intro j
    simpa only [fee4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 j
  · decide +kernel

def entry5 : Entry := ⟨2677931, 4782969, 0, 1, 2, 1674495408346217083169186899966071346, 2990762990516060714033565885630775296, 1, false, 42, 118, 2, 0⟩
private def fee5 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified5 : Verified entry5 := by
  apply verified (r := fee5)
  · intro j
    simpa only [fee5, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel

def entry6 : Entry := ⟨2760389, 4782969, 0, 1, 2, 55233789478856473695239324275972392754, 95704415696513942849074108340184809472, 1, false, 42, 123, 2, 0⟩
private def fee6 : Ray := ⟨37674436402, 38654705664, 1⟩
theorem verified6 : Verified entry6 := by
  apply verified (r := fee6)
  · intro j
    simpa only [fee6, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 j
  · decide +kernel

def entry7 : Entry := ⟨4272254, 4782969, 0, 1, 2, 2671416405184903987847042619572785714, 2990762990516060714033565885630775296, 1, false, 42, 118, 2, 0⟩
private def fee7 : Ray := ⟨372019762, 1207959552, 1⟩
theorem verified7 : Verified entry7 := by
  apply verified (r := fee7)
  · intro j
    simpa only [fee7, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j
  · decide +kernel


end CollatzConjecture.Row314Common17And44Signed30Donors026

#print axioms CollatzConjecture.Row314Common17And44Signed30Donors026.verified0
