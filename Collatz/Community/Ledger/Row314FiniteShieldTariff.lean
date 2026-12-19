import Collatz.Community.Ledger.Row314FiniteShield
import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314OwnerFloorDiscount

namespace CollatzConjecture.Row314FiniteShieldTariff
open Row314TwoFamilyIndependentFootprints (CheapSix Donors Shield)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314FiniteShield (layer)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

noncomputable abbrev fee :=
  Row314TwoFamilyPrice.price CheapSix (layer CheapSix)
    Row314LocalizedFootprints.LowDonors Donors Row314OwnOneFullGradeTable.grade

theorem fee_eq : Row314TwoFamilyIndependentPointed.fee = fee := by
  unfold Row314TwoFamilyIndependentPointed.fee fee
  change Row314TwoFamilyPrice.price _ (Row314CarrySixShield.Shield CheapSix) _ _ _ = _
  rw [Row314FiniteShield.shield_eq CheapSix]

theorem stock_eq : Row314CostedPointed.oldWeight Row314FootRank.high
      Row314TwoFamilyIndependentPointed.fee =
    Row314CostedPointed.oldWeight Row314FootRank.high fee :=
  congrArg _ fee_eq

noncomputable abbrev charged :=
  Row314CostedPointed.weight Row314FootRank.high fee (layer CheapSix) Keep Extra

/-- The original charged tariff, with its exact original marking and protection rules. -/
theorem charged_eq : Row314CriticalOriginal.old = charged := by
  change Row314CostedPointed.weight _ Row314TwoFamilyIndependentPointed.fee
    (Row314CarrySixShield.Shield CheapSix) _ _ = _
  rw [fee_eq,Row314FiniteShield.shield_eq CheapSix]

theorem original_less (helper buyer : ℕ) :
    charged helper < charged buyer ↔ Row314CriticalOriginal.old helper < Row314CriticalOriginal.old buyer := by
  rw [charged_eq]

theorem original_below (P : ℕ → Prop) (b : ℕ) :
    Row314CommonRank.Below charged P b ↔ Row314CommonRank.Below Row314CriticalOriginal.old P b := by
  rw [charged_eq]

#print axioms fee_eq
#print axioms stock_eq
#print axioms charged_eq
#print axioms original_less
#print axioms original_below
end CollatzConjecture.Row314FiniteShieldTariff
