import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 544, 608, 672, 736

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsG
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower544 :
    2^500 * shortcutStep^[8*13357] (3^(11*MixedLateSquare.grade 544+5)-1) < source 544 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper544 :
    2^500 * shortcutStep^[8*536] (3^(7*MixedLateSquare.grade 544+6)-17) < source 544 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec544 : receipt 544 (8 * 13357 + exponent 544) (8 * 536 + exponent 544) :=
  PureStrongReceipt4096.receipt_of_arms 544 13357 536 lower544 upper544

theorem new544 :
    let h:=max (8*13357+exponent 544) (8*536+exponent 544)
    strong (index 544 h 0) ∧ ¬HeightThreeResidualRank.covered (index 544 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 544 h 0) :=
  fresh rec544 (by omega) (le_max_of_le_left (by omega))

theorem lower608 :
    2^500 * shortcutStep^[8*14690] (3^(11*MixedLateSquare.grade 608+5)-1) < source 608 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper608 :
    2^500 * shortcutStep^[8*492] (3^(7*MixedLateSquare.grade 608+6)-17) < source 608 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec608 : receipt 608 (8 * 14690 + exponent 608) (8 * 492 + exponent 608) :=
  PureStrongReceipt4096.receipt_of_arms 608 14690 492 lower608 upper608

theorem new608 :
    let h:=max (8*14690+exponent 608) (8*492+exponent 608)
    strong (index 608 h 0) ∧ ¬HeightThreeResidualRank.covered (index 608 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 608 h 0) :=
  fresh rec608 (by omega) (le_max_of_le_left (by omega))

theorem lower672 :
    2^500 * shortcutStep^[8*16479] (3^(11*MixedLateSquare.grade 672+5)-1) < source 672 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper672 :
    2^500 * shortcutStep^[8*542] (3^(7*MixedLateSquare.grade 672+6)-17) < source 672 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec672 : receipt 672 (8 * 16479 + exponent 672) (8 * 542 + exponent 672) :=
  PureStrongReceipt4096.receipt_of_arms 672 16479 542 lower672 upper672

theorem new672 :
    let h:=max (8*16479+exponent 672) (8*542+exponent 672)
    strong (index 672 h 0) ∧ ¬HeightThreeResidualRank.covered (index 672 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 672 h 0) :=
  fresh rec672 (by omega) (le_max_of_le_left (by omega))

theorem lower736 :
    2^500 * shortcutStep^[8*17778] (3^(11*MixedLateSquare.grade 736+5)-1) < source 736 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper736 :
    2^500 * shortcutStep^[8*530] (3^(7*MixedLateSquare.grade 736+6)-17) < source 736 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec736 : receipt 736 (8 * 17778 + exponent 736) (8 * 530 + exponent 736) :=
  PureStrongReceipt4096.receipt_of_arms 736 17778 530 lower736 upper736

theorem new736 :
    let h:=max (8*17778+exponent 736) (8*530+exponent 736)
    strong (index 736 h 0) ∧ ¬HeightThreeResidualRank.covered (index 736 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 736 h 0) :=
  fresh rec736 (by omega) (le_max_of_le_left (by omega))

#print axioms new544
#print axioms new608
#print axioms new672
#print axioms new736

end CollatzConjecture.PureStrongReceiptsG
