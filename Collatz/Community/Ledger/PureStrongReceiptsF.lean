import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 576, 704, 832, 960

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsF
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower576 :
    2^500 * shortcutStep^[8*14030] (3^(11*MixedLateSquare.grade 576+5)-1) < source 576 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper576 :
    2^500 * shortcutStep^[8*495] (3^(7*MixedLateSquare.grade 576+6)-17) < source 576 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec576 : receipt 576 (8 * 14030 + exponent 576) (8 * 495 + exponent 576) :=
  PureStrongReceipt4096.receipt_of_arms 576 14030 495 lower576 upper576

theorem new576 :
    let h:=max (8*14030+exponent 576) (8*495+exponent 576)
    strong (index 576 h 0) ∧ ¬HeightThreeResidualRank.covered (index 576 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 576 h 0) :=
  fresh rec576 (by omega) (le_max_of_le_left (by omega))

theorem lower704 :
    2^500 * shortcutStep^[8*16751] (3^(11*MixedLateSquare.grade 704+5)-1) < source 704 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper704 :
    2^500 * shortcutStep^[8*577] (3^(7*MixedLateSquare.grade 704+6)-17) < source 704 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec704 : receipt 704 (8 * 16751 + exponent 704) (8 * 577 + exponent 704) :=
  PureStrongReceipt4096.receipt_of_arms 704 16751 577 lower704 upper704

theorem new704 :
    let h:=max (8*16751+exponent 704) (8*577+exponent 704)
    strong (index 704 h 0) ∧ ¬HeightThreeResidualRank.covered (index 704 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 704 h 0) :=
  fresh rec704 (by omega) (le_max_of_le_left (by omega))

theorem lower832 :
    2^500 * shortcutStep^[8*19974] (3^(11*MixedLateSquare.grade 832+5)-1) < source 832 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper832 :
    2^500 * shortcutStep^[8*568] (3^(7*MixedLateSquare.grade 832+6)-17) < source 832 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec832 : receipt 832 (8 * 19974 + exponent 832) (8 * 568 + exponent 832) :=
  PureStrongReceipt4096.receipt_of_arms 832 19974 568 lower832 upper832

theorem new832 :
    let h:=max (8*19974+exponent 832) (8*568+exponent 832)
    strong (index 832 h 0) ∧ ¬HeightThreeResidualRank.covered (index 832 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 832 h 0) :=
  fresh rec832 (by omega) (le_max_of_le_left (by omega))

theorem lower960 :
    2^500 * shortcutStep^[8*23223] (3^(11*MixedLateSquare.grade 960+5)-1) < source 960 := by
  rw [show 8*23223 = 8*23 + 256*725 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper960 :
    2^500 * shortcutStep^[8*687] (3^(7*MixedLateSquare.grade 960+6)-17) < source 960 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec960 : receipt 960 (8 * 23223 + exponent 960) (8 * 687 + exponent 960) :=
  PureStrongReceipt4096.receipt_of_arms 960 23223 687 lower960 upper960

theorem new960 :
    let h:=max (8*23223+exponent 960) (8*687+exponent 960)
    strong (index 960 h 0) ∧ ¬HeightThreeResidualRank.covered (index 960 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 960 h 0) :=
  fresh rec960 (by omega) (le_max_of_le_left (by omega))

#print axioms new576
#print axioms new704
#print axioms new832
#print axioms new960

end CollatzConjecture.PureStrongReceiptsF
