import Collatz.Community.Ledger.Row314ShieldOriginalLookup
import Collatz.Community.Ledger.Row314FiniteShieldTariff

namespace CollatzConjecture.Row314ShieldNativeTariff
open Row314ShieldOriginalLookup
open Row314TwoFamilyIndependentFootprints (CheapSix Donors Shield)
open Row314TwoFamilyIndependentPointed (Keep)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

noncomputable abbrev fee :=
  Row314TwoFamilyPrice.price (fun b => cheapSix b=true) (fun b => check b=true)
    Row314LocalizedFootprints.LowDonors Donors Row314OwnOneFullGradeTable.grade

theorem fee_eq : Row314TwoFamilyIndependentPointed.fee=fee := by
  have src : (fun b => cheapSix b=true)=CheapSix := funext fun b => propext (cheapSix_iff b)
  have arm : (fun b => check b=true)=Shield := funext fun b => propext (check_iff b)
  unfold fee
  rw [src,arm]

noncomputable abbrev charged := Row314CostedPointed.weight Row314FootRank.high
  fee (fun b => check b=true) Keep Extra

theorem original : Row314CriticalOriginal.old=charged := by
  have arm : (fun b => check b=true)=Shield := funext fun b => propext (check_iff b)
  unfold charged
  rw [← fee_eq,arm]

theorem below (P : ℕ → Prop) (b : ℕ) :
    Row314CommonRank.Below charged P b ↔ Row314CommonRank.Below Row314CriticalOriginal.old P b := by rw [original]

#print axioms fee_eq
#print axioms original
#print axioms below
end CollatzConjecture.Row314ShieldNativeTariff
