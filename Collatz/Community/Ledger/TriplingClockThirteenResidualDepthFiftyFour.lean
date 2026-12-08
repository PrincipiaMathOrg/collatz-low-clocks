import Collatz.Community.Ledger.TriplingClockThirteenResidualTwoModFourComplete
import Collatz.Community.Ledger.TriplingClockThirteenResidualCrestReturn

namespace CollatzConjecture.TriplingClockThirteenResidualDepthFiftyFour
open TriplingClockThirteenDepthZeroPhaseThreeResidual TriplingClockThirteenResidualCrestReturn

/-- The original parent comparison for the entire exact-depth-54 part of the
clock-thirteen depth-zero, phase-three residual progression. -/
theorem triplingClockThirteenResidualAllExactDepthFiftyFour {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j m : ℕ) (physical : crestResidualX13 j=2^54*m) (odd : Odd m)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  by_cases h : j%4=2
  · exact TriplingClockThirteenResidualTwoModFourComplete.triplingClockThirteenResidualEntireTwoModFour
      hp hw j h below
  apply triplingClockThirteenResidualOddCrestHalfReturn hp hw j 53 m physical _ below
  have coeff : m=2196667297+3486784401*j := by
    unfold crestResidualX13 at physical
    norm_num1 at physical
    omega
  have congr : m%4=(1+j%4)%4 := by
    rw [coeff,Nat.add_mod,Nat.mul_mod]
    norm_num
  obtain ⟨a,ha⟩ := odd
  have mod4 : m%4=1 := by
    clear coeff physical
    omega
  rw [Nat.mul_mod,mod4]
  decide

#print axioms triplingClockThirteenResidualAllExactDepthFiftyFour
end CollatzConjecture.TriplingClockThirteenResidualDepthFiftyFour
