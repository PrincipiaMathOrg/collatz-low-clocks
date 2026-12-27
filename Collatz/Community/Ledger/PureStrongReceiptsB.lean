import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 448, 512, 640

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals.
-/

namespace CollatzConjecture.PureStrongReceiptsB
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower448 :
    2^500 * shortcutStep^[8*10849] (3^(11*MixedLateSquare.grade 448+5)-1) < source 448 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper448 :
    2^500 * shortcutStep^[8*458] (3^(7*MixedLateSquare.grade 448+6)-17) < source 448 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec448 : receipt 448 (8 * 10849 + exponent 448) (8 * 458 + exponent 448) :=
  PureStrongReceipt4096.receipt_of_arms 448 10849 458 lower448 upper448

theorem new448 :
    let h:=max (8*10849+exponent 448) (8*458+exponent 448)
    strong (index 448 h 0) ∧ ¬HeightThreeResidualRank.covered (index 448 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 448 h 0) :=
  fresh rec448 (by omega) (le_max_of_le_left (by omega))

theorem lower512 :
    2^500 * shortcutStep^[8*12405] (3^(11*MixedLateSquare.grade 512+5)-1) < source 512 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper512 :
    2^500 * shortcutStep^[8*442] (3^(7*MixedLateSquare.grade 512+6)-17) < source 512 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec512 : receipt 512 (8 * 12405 + exponent 512) (8 * 442 + exponent 512) :=
  PureStrongReceipt4096.receipt_of_arms 512 12405 442 lower512 upper512

theorem new512 :
    let h:=max (8*12405+exponent 512) (8*442+exponent 512)
    strong (index 512 h 0) ∧ ¬HeightThreeResidualRank.covered (index 512 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 512 h 0) :=
  fresh rec512 (by omega) (le_max_of_le_left (by omega))

theorem lower640 :
    2^500 * shortcutStep^[8*15334] (3^(11*MixedLateSquare.grade 640+5)-1) < source 640 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper640 :
    2^500 * shortcutStep^[8*545] (3^(7*MixedLateSquare.grade 640+6)-17) < source 640 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec640 : receipt 640 (8 * 15334 + exponent 640) (8 * 545 + exponent 640) :=
  PureStrongReceipt4096.receipt_of_arms 640 15334 545 lower640 upper640

theorem new640 :
    let h:=max (8*15334+exponent 640) (8*545+exponent 640)
    strong (index 640 h 0) ∧ ¬HeightThreeResidualRank.covered (index 640 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 640 h 0) :=
  fresh rec640 (by omega) (le_max_of_le_left (by omega))

#print axioms new448
#print axioms new512
#print axioms new640

end CollatzConjecture.PureStrongReceiptsB
