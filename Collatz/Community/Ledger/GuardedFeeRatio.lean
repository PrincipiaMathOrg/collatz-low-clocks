import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

namespace CollatzConjecture.GuardedFeeRatio

open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)

set_option exponentiation.threshold 2048
set_option maxRecDepth 10000

/-- A companion-five `Floor` helper in the kept layer has fee exactly `1`.
The residue, non-raised, `Keep`, and `Floor` hypotheses are all explicit:
`Floor` alone does not determine the fee at an arbitrary residue. -/
theorem fee_floor_helper {f : ℕ} (five : f % 2304 = 2098)
    (nr : ¬Row314OwnThreeFourFive.Raised f) (keep : Keep f)
    (floor : Row314StratifiedPrice.Floor LowDonors f) : fee f = 1 := by
  unfold fee
  rw [Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_not_one grade (by omega)]
  exact Row314StratifiedPrice.at_floor grade five nr keep floor

/-- Companion-five guarded buyer versus a companion-five Floor helper:
both fees are `1`, so the fee ratio is at least `1` (in fact equal). -/
theorem compFive_fee_ratio_ge_one {v f : ℕ}
    (nrB : ¬Row314OwnThreeFourFive.Raised (2098 + 2304 * v))
    (keepB : Keep (2098 + 2304 * v))
    (floorB : Row314StratifiedPrice.Floor LowDonors (2098 + 2304 * v))
    (fivef : f % 2304 = 2098) (nrf : ¬Row314OwnThreeFourFive.Raised f)
    (keepf : Keep f) (floorf : Row314StratifiedPrice.Floor LowDonors f) :
    fee f ≤ fee (2098 + 2304 * v) ∧ fee (2098 + 2304 * v) = 1 ∧ fee f = 1 := by
  have hB : fee (2098 + 2304 * v) = 1 :=
    fee_floor_helper (by omega) nrB keepB floorB
  have hf : fee f = 1 := fee_floor_helper fivef nrf keepf floorf
  exact ⟨by rw [hB, hf], hB, hf⟩

/-- A guarded Shield buyer at an even height-one index has fee exactly
`2^30`: the buyer is `82 mod 576`, off the six residue `946 mod 4608`,
and `Shield` selects the low tariff. -/
theorem fee_shield_buyer {h : ℕ} (even : h % 2 = 0)
    (shield : Shield (82 + 288 * h)) : fee (82 + 288 * h) = 2 ^ 30 := by
  unfold fee
  rw [Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_low grade (by omega) shield]
  rfl

/-- Guarded Shield buyer versus a companion-five Floor helper: the fee
ratio is at least `2^30` (in fact exactly `2^30`), stated without
division as `2^30 * fee f ≤ fee B`.  The `¬Discounted` hypothesis is
recorded for the weight-rate reading; the fee itself does not depend on it. -/
theorem shield_fee_ratio_ge {h f : ℕ} (even : h % 2 = 0)
    (shield : Shield (82 + 288 * h))
    (_nd : ¬Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep
      Row314TwoFamilyIndependentFootprints.Checked (82 + 288 * h))
    (fivef : f % 2304 = 2098) (nrf : ¬Row314OwnThreeFourFive.Raised f)
    (keepf : Keep f) (floorf : Row314StratifiedPrice.Floor LowDonors f) :
    2 ^ 30 * fee f ≤ fee (82 + 288 * h) ∧ fee (82 + 288 * h) = 2 ^ 30 ∧ fee f = 1 := by
  have hB : fee (82 + 288 * h) = 2 ^ 30 := fee_shield_buyer even shield
  have hf : fee f = 1 := fee_floor_helper fivef nrf keepf floorf
  exact ⟨by rw [hB, hf]; simp, hB, hf⟩

#print axioms fee_floor_helper
#print axioms compFive_fee_ratio_ge_one
#print axioms fee_shield_buyer
#print axioms shield_fee_ratio_ge

end CollatzConjecture.GuardedFeeRatio
