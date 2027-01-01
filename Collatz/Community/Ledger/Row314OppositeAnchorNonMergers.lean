import Collatz.Community.Ledger.Row314OppositeAnchorPayments

namespace CollatzConjecture.Row314OppositeAnchorNonMergers

open Row314CommonRank (parent Paid)
open Row314OppositeAnchorPayments
open OriginalPaidRayResidual (Merged)
open private not_merged_of_phases from Collatz.Community.Ledger.OriginalPaidRayResidual

set_option maxRecDepth 20000
set_option exponentiation.threshold 2048

/-- A positive height-one member is paid by its smaller anchor, although
its two original arms never meet at a common clock. -/
theorem ownOne (E : ℕ → Prop) (L : ℕ) :
    Paid (Row314MiddleRaise.weight E L) (ownOneSource 3) ∧
      ¬ Merged (parent (ownOneSource 3)) := by
  refine ⟨ownOne_positive_paid E L (by decide), ?_⟩
  apply not_merged_of_phases (s := 594)
  exact Or.inl (by decide +kernel)

/-- A positive companion-five member is paid by its smaller Floor anchor,
although its two original arms never meet at a common clock. -/
theorem compFive (E : ℕ → Prop) (L : ℕ) :
    Paid (Row314MiddleRaise.weight E L) (compFiveSource 10) ∧
      ¬ Merged (parent (compFiveSource 10)) := by
  refine ⟨compFive_positive_paid E L (by decide), ?_⟩
  apply not_merged_of_phases (s := 646)
  exact Or.inl (by decide +kernel)

#print axioms ownOne
#print axioms compFive
end CollatzConjecture.Row314OppositeAnchorNonMergers
