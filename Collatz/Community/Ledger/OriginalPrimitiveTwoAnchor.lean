import Collatz.Community.Ledger.OriginalRowZeroPrimitiveChains

/-! # A concrete double primitive return in the fourth residual

The three historical tests and the outer row-zero survival are computed
at the base of the affine lower meeting.
-/
namespace CollatzConjecture.OriginalPrimitiveTwoAnchor
open TriplingFullHorizonResidual (Residual4)
open OriginalRowZeroPrimitiveChains (RowLive)
open private UpperMiss residual from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem live : RowLive 632988715690 := by decide +kernel

theorem anchor : Residual4 632988715690 ∧ Residual4 592757608474 ∧ Residual4 555083485210 := by
  refine ⟨residual (by decide) (by decide) live (by decide +kernel),?_,?_⟩
  · exact residual (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact residual (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms anchor
end CollatzConjecture.OriginalPrimitiveTwoAnchor
