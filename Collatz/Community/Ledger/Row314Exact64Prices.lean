import Collatz.Community.Ledger.Row314BatchFloorDoubling
import Collatz.Community.Ledger.TwoHelperCatalogCarry

namespace CollatzConjecture.Row314Exact64Finite

noncomputable abbrev stock := Row314CostedPointed.oldWeight Row314FootRank.high Row314TwoFamilyIndependentPointed.fee

theorem upper_foot {b : ℕ} (five : b%2304=2098) (ordinary : ¬Row314OwnThreeFourFive.Raised b)
    (reg : Row314FootRank.Foot b) : stock b ≤ 2^65*b := by
  have eqn : b=2098+2304*(b/2304) := by omega
  have live : ThreeRow224Price.Live b := eqn ▸ Original54CrossedRank.h2live _
  have openPrice : stock b = Row314TwoFamilyIndependentPointed.fee b * b :=
    ThreeRow314Price.at_open314 live (by omega)
  rw [openPrice]
  apply Nat.mul_le_mul_right
  change Row314TwoFamilyPrice.price _ _ _ _ _ b ≤ _
  rw [Row314TwoFamilyPrice.off_six _ (by omega), Row314FlexiblePrice.at_not_one _ (by omega)]
  exact Row314StratifiedPrice.of_foot _ five ordinary reg

end CollatzConjecture.Row314Exact64Finite
