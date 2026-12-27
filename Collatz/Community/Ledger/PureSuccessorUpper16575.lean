import Collatz.Community.Ledger.PureSuccessorExactClock

namespace CollatzConjecture.PureSuccessorUpper16575
open MixedLateSquare
open PureSuccessorUpper4096 (Paid)

set_option exponentiation.threshold 1100000
set_option maxRecDepth 250000
set_option maxHeartbeats 45000000

/-- The exact first-hit certificate pays the pure upper exit within
one twenty-second of the preparation length. -/
theorem receipt : PureSuccessorExactClock.Receipt 16575 (exponent 16575/22) :=
  PureSuccessorExactClock.certifyWithin 16575 (exponent 16575/22) 47435 (by decide +kernel)

theorem bothRanks : Paid 16575 ∧ PureConsecutiveUpper.Certified 16575 := by
  obtain ⟨i,onTime,fee⟩ := receipt
  have bound : exponent 16575/22 ≤ exponent 16575/18 := by omega
  have later : Paid 16575 := ⟨i,onTime.trans bound,fee⟩
  exact ⟨later,PureUpperRankTransfer.original later⟩

#print axioms receipt
#print axioms bothRanks
end CollatzConjecture.PureSuccessorUpper16575
