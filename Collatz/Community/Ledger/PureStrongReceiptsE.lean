import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 320, 352, 416, 480

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsE
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower320 :
    2^500 * shortcutStep^[8*7952] (3^(11*MixedLateSquare.grade 320+5)-1) < source 320 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper320 :
    2^500 * shortcutStep^[8*440] (3^(7*MixedLateSquare.grade 320+6)-17) < source 320 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec320 : receipt 320 (8 * 7952 + exponent 320) (8 * 440 + exponent 320) :=
  PureStrongReceipt4096.receipt_of_arms 320 7952 440 lower320 upper320

theorem new320 :
    let h:=max (8*7952+exponent 320) (8*440+exponent 320)
    strong (index 320 h 0) ∧ ¬HeightThreeResidualRank.covered (index 320 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 320 h 0) :=
  fresh rec320 (by omega) (le_max_of_le_left (by omega))

theorem lower352 :
    2^500 * shortcutStep^[8*8730] (3^(11*MixedLateSquare.grade 352+5)-1) < source 352 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper352 :
    2^500 * shortcutStep^[8*407] (3^(7*MixedLateSquare.grade 352+6)-17) < source 352 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec352 : receipt 352 (8 * 8730 + exponent 352) (8 * 407 + exponent 352) :=
  PureStrongReceipt4096.receipt_of_arms 352 8730 407 lower352 upper352

theorem new352 :
    let h:=max (8*8730+exponent 352) (8*407+exponent 352)
    strong (index 352 h 0) ∧ ¬HeightThreeResidualRank.covered (index 352 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 352 h 0) :=
  fresh rec352 (by omega) (le_max_of_le_left (by omega))

theorem lower416 :
    2^500 * shortcutStep^[8*10008] (3^(11*MixedLateSquare.grade 416+5)-1) < source 416 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper416 :
    2^500 * shortcutStep^[8*474] (3^(7*MixedLateSquare.grade 416+6)-17) < source 416 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec416 : receipt 416 (8 * 10008 + exponent 416) (8 * 474 + exponent 416) :=
  PureStrongReceipt4096.receipt_of_arms 416 10008 474 lower416 upper416

theorem new416 :
    let h:=max (8*10008+exponent 416) (8*474+exponent 416)
    strong (index 416 h 0) ∧ ¬HeightThreeResidualRank.covered (index 416 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 416 h 0) :=
  fresh rec416 (by omega) (le_max_of_le_left (by omega))

theorem lower480 :
    2^500 * shortcutStep^[8*11636] (3^(11*MixedLateSquare.grade 480+5)-1) < source 480 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper480 :
    2^500 * shortcutStep^[8*432] (3^(7*MixedLateSquare.grade 480+6)-17) < source 480 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec480 : receipt 480 (8 * 11636 + exponent 480) (8 * 432 + exponent 480) :=
  PureStrongReceipt4096.receipt_of_arms 480 11636 432 lower480 upper480

theorem new480 :
    let h:=max (8*11636+exponent 480) (8*432+exponent 480)
    strong (index 480 h 0) ∧ ¬HeightThreeResidualRank.covered (index 480 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 480 h 0) :=
  fresh rec480 (by omega) (le_max_of_le_left (by omega))

#print axioms new320
#print axioms new352
#print axioms new416
#print axioms new480

end CollatzConjecture.PureStrongReceiptsE
