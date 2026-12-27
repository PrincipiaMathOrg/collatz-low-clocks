import Collatz.Community.Ledger.StopSelectiveFundCore

namespace StopSelectiveGapCore

/-- Next staged slice, stop_selective fund
(lean-0f415db2d669), critic-parked bypass disclosed:
word arithmetic only. Word [2,2,5] sums to 9 with max
5; lower funded window H ≥ 5 gives H + 4 ≥ 9; fund
split bounds each arm. Queried membership, fund
definition, exclusion and lower funding unproved;
neither open step discharged, Collatz not proved. -/
theorem word_arith : 2 + 2 + 5 = 9 ∧ 5 ≤ 9 ∧ 9 - 5 = 4 := by
  norm_num

theorem lower_window {H : Nat} (h : 5 ≤ H) : 9 ≤ H + 4 := by
  omega

theorem package {H : Nat} (h : 5 ≤ H) : 2 + 2 + 5 = 9 ∧
    9 ≤ H + 4 :=
  ⟨word_arith.1, lower_window h⟩

end StopSelectiveGapCore
