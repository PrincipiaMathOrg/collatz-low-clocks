import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 256, 300, 384

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals.
-/

namespace CollatzConjecture.PureStrongReceiptsA
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower256 :
    2^500 * shortcutStep^[8*6582] (3^(11*MixedLateSquare.grade 256+5)-1) < source 256 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper256 :
    2^500 * shortcutStep^[8*390] (3^(7*MixedLateSquare.grade 256+6)-17) < source 256 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec256 : receipt 256 (8 * 6582 + exponent 256) (8 * 390 + exponent 256) :=
  PureStrongReceipt4096.receipt_of_arms 256 6582 390 lower256 upper256

theorem new256 :
    let h:=max (8*6582+exponent 256) (8*390+exponent 256)
    strong (index 256 h 0) ∧ ¬HeightThreeResidualRank.covered (index 256 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 256 h 0) :=
  fresh rec256 (by omega) (le_max_of_le_left (by omega))

theorem lower300 :
    2^500 * shortcutStep^[8*7485] (3^(11*MixedLateSquare.grade 300+5)-1) < source 300 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper300 :
    2^500 * shortcutStep^[8*403] (3^(7*MixedLateSquare.grade 300+6)-17) < source 300 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec300 : receipt 300 (8 * 7485 + exponent 300) (8 * 403 + exponent 300) :=
  PureStrongReceipt4096.receipt_of_arms 300 7485 403 lower300 upper300

theorem new300 :
    let h:=max (8*7485+exponent 300) (8*403+exponent 300)
    strong (index 300 h 0) ∧ ¬HeightThreeResidualRank.covered (index 300 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 300 h 0) :=
  fresh rec300 (by omega) (le_max_of_le_left (by omega))

theorem lower384 :
    2^500 * shortcutStep^[8*9393] (3^(11*MixedLateSquare.grade 384+5)-1) < source 384 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper384 :
    2^500 * shortcutStep^[8*490] (3^(7*MixedLateSquare.grade 384+6)-17) < source 384 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec384 : receipt 384 (8 * 9393 + exponent 384) (8 * 490 + exponent 384) :=
  PureStrongReceipt4096.receipt_of_arms 384 9393 490 lower384 upper384

theorem new384 :
    let h:=max (8*9393+exponent 384) (8*490+exponent 384)
    strong (index 384 h 0) ∧ ¬HeightThreeResidualRank.covered (index 384 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 384 h 0) :=
  fresh rec384 (by omega) (le_max_of_le_left (by omega))

#print axioms new256
#print axioms new300
#print axioms new384

end CollatzConjecture.PureStrongReceiptsA
