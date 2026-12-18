import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 1088, 1216, 1344, 1408

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsI
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower1088 :
    2^500 * shortcutStep^[8*25879] (3^(11*MixedLateSquare.grade 1088+5)-1) < source 1088 := by
  rw [show 8*25879 = 8*23 + 256*808 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper1088 :
    2^500 * shortcutStep^[8*702] (3^(7*MixedLateSquare.grade 1088+6)-17) < source 1088 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec1088 : receipt 1088 (8 * 25879 + exponent 1088) (8 * 702 + exponent 1088) :=
  PureStrongReceipt4096.receipt_of_arms 1088 25879 702 lower1088 upper1088

theorem new1088 :
    let h:=max (8*25879+exponent 1088) (8*702+exponent 1088)
    strong (index 1088 h 0) ∧ ¬HeightThreeResidualRank.covered (index 1088 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 1088 h 0) :=
  fresh rec1088 (by omega) (le_max_of_le_left (by omega))

theorem lower1216 :
    2^500 * shortcutStep^[8*29034] (3^(11*MixedLateSquare.grade 1216+5)-1) < source 1216 := by
  rw [show 8*29034 = 8*10 + 256*907 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper1216 :
    2^500 * shortcutStep^[8*694] (3^(7*MixedLateSquare.grade 1216+6)-17) < source 1216 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec1216 : receipt 1216 (8 * 29034 + exponent 1216) (8 * 694 + exponent 1216) :=
  PureStrongReceipt4096.receipt_of_arms 1216 29034 694 lower1216 upper1216

theorem new1216 :
    let h:=max (8*29034+exponent 1216) (8*694+exponent 1216)
    strong (index 1216 h 0) ∧ ¬HeightThreeResidualRank.covered (index 1216 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 1216 h 0) :=
  fresh rec1216 (by omega) (le_max_of_le_left (by omega))

theorem lower1344 :
    2^500 * shortcutStep^[8*31673] (3^(11*MixedLateSquare.grade 1344+5)-1) < source 1344 := by
  rw [show 8*31673 = 8*25 + 256*989 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper1344 :
    2^500 * shortcutStep^[8*771] (3^(7*MixedLateSquare.grade 1344+6)-17) < source 1344 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec1344 : receipt 1344 (8 * 31673 + exponent 1344) (8 * 771 + exponent 1344) :=
  PureStrongReceipt4096.receipt_of_arms 1344 31673 771 lower1344 upper1344

theorem new1344 :
    let h:=max (8*31673+exponent 1344) (8*771+exponent 1344)
    strong (index 1344 h 0) ∧ ¬HeightThreeResidualRank.covered (index 1344 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 1344 h 0) :=
  fresh rec1344 (by omega) (le_max_of_le_left (by omega))

theorem lower1408 :
    2^500 * shortcutStep^[8*33681] (3^(11*MixedLateSquare.grade 1408+5)-1) < source 1408 := by
  rw [show 8*33681 = 8*17 + 256*1052 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper1408 :
    2^500 * shortcutStep^[8*705] (3^(7*MixedLateSquare.grade 1408+6)-17) < source 1408 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec1408 : receipt 1408 (8 * 33681 + exponent 1408) (8 * 705 + exponent 1408) :=
  PureStrongReceipt4096.receipt_of_arms 1408 33681 705 lower1408 upper1408

theorem new1408 :
    let h:=max (8*33681+exponent 1408) (8*705+exponent 1408)
    strong (index 1408 h 0) ∧ ¬HeightThreeResidualRank.covered (index 1408 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 1408 h 0) :=
  fresh rec1408 (by omega) (le_max_of_le_left (by omega))

#print axioms new1088
#print axioms new1216
#print axioms new1344
#print axioms new1408

end CollatzConjecture.PureStrongReceiptsI
