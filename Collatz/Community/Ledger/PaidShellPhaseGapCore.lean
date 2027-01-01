import Collatz.Community.Ledger.PaidShellTileCore

namespace PaidShellPhaseGapCore

/-- Next staged slice, Paid shell (lean-3a8195bd4e34):
phase-gap arithmetic. 5450 native tiles exceed 462 stock
phases by 4988; J ≥ 198 gives J - 198 slack and
2 * J ≥ 396; 19-bit certificates have 2^19 = 524288
values. Phase/tile identification, uniform tails,
four-clause exclusion and density theorem unproved;
neither open step discharged, Collatz not proved. -/
theorem counts : 5450 - 462 = 4988 ∧ 2 ^ 19 = 524288 ∧
    462 < 5450 := by norm_num

theorem j_bounds {J : Nat} (h : 198 ≤ J) :
    396 ≤ 2 * J ∧ 198 ≤ J + 198 := by omega

theorem package {J : Nat} (h : 198 ≤ J) :
    5450 - 462 = 4988 ∧ 396 ≤ 2 * J :=
  ⟨counts.1, (j_bounds h).1⟩

end PaidShellPhaseGapCore
