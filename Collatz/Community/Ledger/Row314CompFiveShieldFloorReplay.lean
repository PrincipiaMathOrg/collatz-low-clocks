import Collatz.Community.Ledger.Row314OppositeAnchorKeptPrime

/-!
# Replay of the companion-five opposite-anchor payment on the ShieldFloor rank

For `w > 0`, the caller `parent (compFiveSource w)` is paid at
`Row314ShieldFloor.weight' Allowed L`.  Both caller and receiver pay
`highCharge` under `price' Allowed`: the receiver is always
`Promoted' Allowed` (`Row314OppositeAnchorKeptPrime.receiver_promoted`),
and the caller is either `Promoted' Allowed` in the `Keep` case
(`caller_promoted`) or at the old stratified `highCharge` in the
non-`Keep` case.  Contacts are `Row314OppositeAnchorPayments.compFive_contacts`
(160 steps caller, 134 steps receiver, both arms).

This completes the payment replay on the ShieldFloor successor rank.
It does not by itself discharge the companion-five `Kept'` callback in
`Row314ShieldFloor.open_steps_iff_remaining'`: `never_kept` already
excludes this cylinder from the `Tight` antecedent, and the remaining
Sparse callbacks are still open.
-/

namespace CollatzConjecture.Row314CompFiveShieldFloorReplay

open Row314MiddleFootprints (Allowed)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Donors)
open Row314OwnOneFullGradeTable (grade)
open Row314TariffBottom (parent)
open Row314OppositeAnchorCatalogue (aB hB hR caller_eq receiver_eq)

set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem caller_price (w : ℕ) :
    Row314ShieldFloor.price' Allowed (parent (Row314OppositeAnchorPayments.compFiveSource w)) =
      Row314StratifiedPrice.highCharge := by
  rw [caller_eq]
  by_cases keep : Row314StratifiedPrice.Keep LowDonors Donors (aB + hB * w)
  · exact Row314ShieldFloor.on (Row314OppositeAnchorKeptPrime.caller_promoted w keep)
  · have not_promoted : ¬ Row314ShieldFloor.Promoted' Allowed (aB + hB * w) :=
      fun h => keep h.2.2.1
    rw [Row314ShieldFloor.off not_promoted]
    show Row314MiddleRaise.old (aB + hB * w) = Row314StratifiedPrice.highCharge
    rw [Row314MiddleRaise.old,
      Row314TwoFamilyPrice.off_six grade (by unfold aB hB; omega),
      Row314FlexiblePrice.at_not_one grade (by unfold aB hB; omega)]
    refine Row314StratifiedPrice.at_high grade (by unfold aB hB; omega) ?_ keep
    rintro (own3 | own4 | own5 | special)
    · unfold aB hB at own3; omega
    · unfold aB hB at own4; omega
    · unfold aB hB at own5; omega
    · have cut := congrArg (fun n : ℕ => n % 9216) special
      rw [Nat.mod_mod_of_dvd _ (by decide : 9216 ∣ 9437184)] at cut
      unfold aB hB at cut; omega

private theorem receiver_price (w : ℕ) :
    Row314ShieldFloor.price' Allowed (parent (Row314OppositeAnchorPayments.compFiveReceiver w)) =
      Row314StratifiedPrice.highCharge := by
  rw [receiver_eq]
  exact Row314ShieldFloor.on (Row314OppositeAnchorKeptPrime.receiver_promoted w)

/-- The companion-five opposite-anchor caller is paid on the
ShieldFloor successor rank, for every positive `w` and every `L`. -/
theorem compFive_paid_shieldFloor (L w : ℕ) (_pos : 0 < w) :
    Row314CommonRank.Paid (Row314ShieldFloor.weight' Allowed L)
      (Row314OppositeAnchorPayments.compFiveSource w) := by
  refine Row314CompFiveTwinAutomaton.comp5_paid_same_fee
    (L := L) (mult := Row314TariffBottom.ceiling Row314FootRank.high)
    (price := Row314ShieldFloor.price' Allowed)
    (hB := Row314OppositeAnchorPayments.compFiveSource w)
    (hC := Row314OppositeAnchorPayments.compFiveReceiver w) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold Row314OppositeAnchorPayments.compFiveSource; omega
  · unfold Row314OppositeAnchorPayments.compFiveReceiver; omega
  · unfold Row314OppositeAnchorPayments.compFiveSource
      Row314OppositeAnchorPayments.compFiveReceiver; omega
  · rw [receiver_price, caller_price]
  · rw [caller_price]; decide +kernel
  · exact ⟨160, 134, (Row314OppositeAnchorPayments.compFive_contacts w).1⟩
  · exact ⟨160, 134, (Row314OppositeAnchorPayments.compFive_contacts w).2⟩

/-- Combined statement: caller never `Kept'`, receiver always
promoted, and caller paid at the ShieldFloor weight. -/
theorem never_kept_and_paid (L w : ℕ) (pos : 0 < w) :
    ¬ Row314ShieldFloor.Kept'
        (parent (Row314OppositeAnchorPayments.compFiveSource w)) ∧
      Row314ShieldFloor.Promoted' Allowed
        (parent (Row314OppositeAnchorPayments.compFiveReceiver w)) ∧
      Row314CommonRank.Paid (Row314ShieldFloor.weight' Allowed L)
        (Row314OppositeAnchorPayments.compFiveSource w) :=
  ⟨(Row314OppositeAnchorKeptPrime.never_kept w pos).1,
   (Row314OppositeAnchorKeptPrime.never_kept w pos).2,
   compFive_paid_shieldFloor L w pos⟩

end CollatzConjecture.Row314CompFiveShieldFloorReplay
