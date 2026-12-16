import Collatz.Community.Ledger.OriginalRowZeroDistinctDefects

/-! # Fourth-residual witnesses for two different lower comparison equations

The 15-step source template has 9z=y+16 after the four-step comparison.
The 31-step template has z=y+24. At the indicated live bases both
endpoints belong to the historical fourth residual.
-/
namespace CollatzConjecture.OriginalRowZeroDistinctResidual

open OriginalRowZeroDistinctDefects (Branch chart actual)
open OriginalRowZeroTemplateRealization (Step)
open TriplingFullHorizonResidual (Residual4)
open private UpperMiss residual from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
set_option Elab.async false

/-- The smaller and larger genuine parents of the fifteen-step source
return, with lower meeting clocks 29 and 43. -/
theorem fifteen :
    Step (chart .fifteenA) 0 ∧ Residual4 130710106 ∧ Residual4 108802234 := by
  have witness:=actual .fifteenA
  exact ⟨witness,residual (by decide) (by decide) witness.parent_live (by unfold UpperMiss;decide +kernel),
    residual (by decide) (by decide) witness.child_live (by unfold UpperMiss;decide +kernel)⟩

/-- The smaller and larger genuine parents of the translation by 24,
with lower meeting clocks 36 and 66. -/
theorem thirty_one :
    Step (chart .thirtyOne) 0 ∧ Residual4 4016777566042 ∧ Residual4 3710853532378 := by
  have witness:=actual .thirtyOne
  exact ⟨witness,residual (by decide) (by decide) witness.parent_live (by unfold UpperMiss;decide +kernel),
    residual (by decide) (by decide) witness.child_live (by unfold UpperMiss;decide +kernel)⟩

#print axioms fifteen
#print axioms thirty_one
end CollatzConjecture.OriginalRowZeroDistinctResidual
