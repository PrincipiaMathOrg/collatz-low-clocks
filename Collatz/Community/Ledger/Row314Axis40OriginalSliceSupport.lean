import Collatz.Community.Ledger.Row314Ray40AxisClosed
import Collatz.Community.Ledger.Row314OwnerFloorDiscount

namespace CollatzConjecture.Row314Axis40OriginalSliceSupport

open Row314TwoFamilyIndependentFootprints (Shield)
open Row314NeighbourSources (Slice)
open Row314CrossedFloorBatchCriterion (weight)
open Row314CommonRank (Below)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)

/-- Original Batch support on the full slice, including buyers outside Shield. -/
theorem supports {b : ℕ} (here : Slice b) : Supports weight b (weight b) := by
  by_cases sh : Shield b
  · obtain ⟨z, rfl, live⟩ := (Row314NeighbourSources.slice_iff here).mp sh
    exact Row314Ray40AxisClosed.cert z ((Row314NeighbourSources.axis_iff z).mpr live)
  · have residue := here
    change b % 2348273369088 = 1192762830610 at residue
    have sub : b % 147456 = 93970 := by
      rw [← Nat.mod_mod_of_dvd b (by decide : 147456 ∣ 2348273369088), residue]
    have own : Row314OwnTwoLift.OwnOne b := by
      change b % 576 = 82 ∧ b % 147456 ≠ 65170
      constructor
      · rw [← Nat.mod_mod_of_dvd b (by decide : 576 ∣ 147456), sub]
      · exact sub ▸ (by decide : (93970 : ℕ) ≠ 65170)
    intro P inv below
    exact Row314OwnerFloorDiscount.unmarked_unshielded inv own sh
      (Ray40ChartClassSource.unmarked _ (Row314NeighbourSources.chart here)) below

/-- A literal original Below at any natural buyer in the congruence suffices. -/
theorem pay {P : ℕ → Prop} {b : ℕ} (here : Slice b)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below weight P b) : Q P b :=
  supports here P inv below

end CollatzConjecture.Row314Axis40OriginalSliceSupport
