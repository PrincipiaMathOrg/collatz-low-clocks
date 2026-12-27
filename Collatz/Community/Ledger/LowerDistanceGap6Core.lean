import Collatz.Community.Ledger.LowerDistanceSummit5Core

namespace LowerDistanceGap6Core

/-- Next staged slice, 31-step lower distance
(lean-dc3552f33c67): gap arithmetic. Upper template
84 steps exceeds lower distance 31 by 53; twice the
lower distance is 62 below 84; any receipt length
below 31 is at most 30 and incompatible with necessity
at least 31. Certificate, enumeration, incidence and
identification unproved; neither open step discharged,
Collatz not proved. -/
theorem gaps : 84 - 31 = 53 ∧ 2 * 31 = 62 ∧ 62 < 84 := by
  norm_num

theorem receipt_below {n : Nat} (h : n < 31) :
    n ≤ 30 ∧ ¬ 31 ≤ n := by omega

theorem package {n : Nat} (h : n < 31) :
    84 - 31 = 53 ∧ n ≤ 30 :=
  ⟨gaps.1, (receipt_below h).1⟩

end LowerDistanceGap6Core
