import Collatz.Community.Ledger.Row314BoardOriginalRemaining

namespace CollatzConjecture.Row314BoardOriginalRemainingClient

open Row314BoardChargePartition (Member)
open Row314BoardOriginalRemaining (Family Required)
open Row314CrossedFloorBatchCriterion (Remaining)

/-- The original ray-40 neighbours have addresses axis (3+e+3n). The
original point is axis 0, and ray 40 is axis (3+3n). -/
theorem axis_parameter (z : ℕ) : Member 34 (10224495779 + 12230590464*z) := by
  change (10224495779 + 12230590464*z) % 4076863488 = 2070768803
  omega

theorem buyer_address (z : ℕ) :
    Row314CommonRank.parent (2*(10224495779 + 12230590464*z)) = Row314NeighbourSources.axis z := by
  change 82 + 288*(2*(10224495779 + 12230590464*z)) = 5889309568786+7044820107264*z
  ring

theorem second_two_mod_nine (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    Required P (10224495779 + 12230590464*(5 + 3*(2 + 9*j))) :=
  Row314BoardOriginalRemaining.axis inv (axis_parameter _)

theorem all_callers (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (families : ∀ i : Fin 34, Family P i) : Remaining P :=
  (Row314BoardOriginalRemaining.remaining_iff inv).mpr families

end CollatzConjecture.Row314BoardOriginalRemainingClient
