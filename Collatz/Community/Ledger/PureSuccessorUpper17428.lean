import Collatz.Community.Ledger.PureSuccessorExactClock

namespace CollatzConjecture.PureSuccessorUpper17428
open MixedLateSquare
open PureSuccessorUpper4096 (Paid)

set_option exponentiation.threshold 1200000
set_option maxRecDepth 250000
set_option maxHeartbeats 50000000

/-- An exact late pure upper receipt within one twenty-fourth of the
preparation length. -/
theorem receipt : PureSuccessorExactClock.Receipt 17428 (exponent 17428/24) :=
  PureSuccessorExactClock.certifyWithin 17428 (exponent 17428/24) 47633 (by decide +kernel)

theorem bothRanks : Paid 17428 ∧ PureConsecutiveUpper.Certified 17428 := by
  obtain ⟨i,onTime,fee⟩ := receipt
  have bound : exponent 17428/24 ≤ exponent 17428/18 := by omega
  have later : Paid 17428 := ⟨i,onTime.trans bound,fee⟩
  exact ⟨later,PureUpperRankTransfer.original later⟩

#print axioms receipt
#print axioms bothRanks
end CollatzConjecture.PureSuccessorUpper17428
