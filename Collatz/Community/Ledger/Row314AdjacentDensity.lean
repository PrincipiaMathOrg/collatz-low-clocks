import Collatz.Community.Ledger.Row314AdjacentMerger
import Collatz.Community.Ledger.TriplingJoint224225Sparse

namespace CollatzConjecture.Row314AdjacentDensity

open Row314AdjacentMerger (Adjacent paid_of_adjacent)
open Row314CommonRank (Paid)
open TriplingDensity (affineImage countBelow count_affine count_mono ZeroDensity)

/-- Adjacent starts that do not synchronize with their successor. -/
def badStarts : Set ℕ := {n | ¬ Adjacent n}

/-- Parent indices not already paid at the given rank. -/
def unpaid (W : ℕ → ℕ) : Set ℕ := {h | ¬ Paid W h}

private theorem unpaid_subset (W : ℕ → ℕ) :
    unpaid W ⊆ affineImage badStarts 327 1152 0 1 := by
  intro h notPaid
  have missed : ¬ Adjacent (327 + 1152 * h) := fun adjacent =>
    notPaid (paid_of_adjacent W h adjacent)
  exact ⟨h, missed, by simp⟩

/-- The injective adjacent-start map bounds the number of unpaid indices below n. -/
theorem unpaid_count (W : ℕ → ℕ) (n : ℕ) :
    countBelow (unpaid W) n ≤ countBelow badStarts (327 + 1152 * n) := by
  exact Nat.le_trans (count_mono (unpaid_subset W) n)
    (count_affine (E := badStarts) (A := 327) (S := 1152) (x := 0) (y := 1)
      (by decide) (by decide) n)

/-- Density zero for bad adjacent starts implies density zero for unpaid parent indices. -/
theorem unpaid_zeroDensity (W : ℕ → ℕ) (bad : ZeroDensity badStarts) :
    ZeroDensity (unpaid W) :=
  TriplingDensity.ZeroDensity.subset
    (TriplingDensity.ZeroDensity.affine bad 327 1152 0 1 (by decide)) (unpaid_subset W)

#print axioms unpaid_count
#print axioms unpaid_zeroDensity
end CollatzConjecture.Row314AdjacentDensity
