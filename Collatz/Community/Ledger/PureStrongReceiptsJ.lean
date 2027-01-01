import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 1472, 1600, 1664, 1728

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsJ
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower1472 :
    2^500 * shortcutStep^[8*35024] (3^(11*MixedLateSquare.grade 1472+5)-1) < source 1472 := by
  rw [show 8*35024 = 8*16 + 256*1094 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper1472 :
    2^500 * shortcutStep^[8*820] (3^(7*MixedLateSquare.grade 1472+6)-17) < source 1472 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec1472 : receipt 1472 (8 * 35024 + exponent 1472) (8 * 820 + exponent 1472) :=
  PureStrongReceipt4096.receipt_of_arms 1472 35024 820 lower1472 upper1472

theorem new1472 :
    let h:=max (8*35024+exponent 1472) (8*820+exponent 1472)
    strong (index 1472 h 0) ∧ ¬HeightThreeResidualRank.covered (index 1472 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 1472 h 0) :=
  fresh rec1472 (by omega) (le_max_of_le_left (by omega))

theorem lower1600 :
    2^500 * shortcutStep^[8*37818] (3^(11*MixedLateSquare.grade 1600+5)-1) < source 1600 := by
  rw [show 8*37818 = 8*26 + 256*1181 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper1600 :
    2^500 * shortcutStep^[8*857] (3^(7*MixedLateSquare.grade 1600+6)-17) < source 1600 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec1600 : receipt 1600 (8 * 37818 + exponent 1600) (8 * 857 + exponent 1600) :=
  PureStrongReceipt4096.receipt_of_arms 1600 37818 857 lower1600 upper1600

theorem new1600 :
    let h:=max (8*37818+exponent 1600) (8*857+exponent 1600)
    strong (index 1600 h 0) ∧ ¬HeightThreeResidualRank.covered (index 1600 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 1600 h 0) :=
  fresh rec1600 (by omega) (le_max_of_le_left (by omega))

theorem lower1664 :
    2^500 * shortcutStep^[8*39125] (3^(11*MixedLateSquare.grade 1664+5)-1) < source 1664 := by
  rw [show 8*39125 = 8*21 + 256*1222 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper1664 :
    2^500 * shortcutStep^[8*871] (3^(7*MixedLateSquare.grade 1664+6)-17) < source 1664 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec1664 : receipt 1664 (8 * 39125 + exponent 1664) (8 * 871 + exponent 1664) :=
  PureStrongReceipt4096.receipt_of_arms 1664 39125 871 lower1664 upper1664

theorem new1664 :
    let h:=max (8*39125+exponent 1664) (8*871+exponent 1664)
    strong (index 1664 h 0) ∧ ¬HeightThreeResidualRank.covered (index 1664 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 1664 h 0) :=
  fresh rec1664 (by omega) (le_max_of_le_left (by omega))

theorem lower1728 :
    2^500 * shortcutStep^[8*40963] (3^(11*MixedLateSquare.grade 1728+5)-1) < source 1728 := by
  rw [show 8*40963 = 8*3 + 256*1280 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper1728 :
    2^500 * shortcutStep^[8*905] (3^(7*MixedLateSquare.grade 1728+6)-17) < source 1728 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec1728 : receipt 1728 (8 * 40963 + exponent 1728) (8 * 905 + exponent 1728) :=
  PureStrongReceipt4096.receipt_of_arms 1728 40963 905 lower1728 upper1728

theorem new1728 :
    let h:=max (8*40963+exponent 1728) (8*905+exponent 1728)
    strong (index 1728 h 0) ∧ ¬HeightThreeResidualRank.covered (index 1728 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 1728 h 0) :=
  fresh rec1728 (by omega) (le_max_of_le_left (by omega))

#print axioms new1472
#print axioms new1600
#print axioms new1664
#print axioms new1728

end CollatzConjecture.PureStrongReceiptsJ
