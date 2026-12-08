import Collatz.Community.Ledger.TriplingClockTwoPricedMerger
import Collatz.Community.Ledger.TriplingLowClockNinthTree

namespace CollatzConjecture.TriplingClockTwoNinthMerger
open TriplingAffineRoute TriplingClockTwoPricedMerger

private theorem old_prices : TriplingLowClockNinthRank.Prices TriplingLowClockRank.rank := by
  intro x k p
  change (TriplingIntervalChargedExcept.avoids x 4608 3520 && TriplingLowClockRank.permit x)=true at p
  exact TriplingLowClockRank.prices x k (Bool.and_eq_true_iff.mp p).2

private theorem old_bounds : PriceBounds TriplingLowClockRank.rank := by
  constructor
  · intro n;unfold TriplingLowClockRank.rank;split <;> omega
  · exact fun x k h _=>TriplingLowClockRank.prices x k h

private theorem new_bounds : PriceBounds TriplingLowClockNinthRank.rank := by
  constructor
  · intro n;unfold TriplingLowClockNinthRank.rank TriplingLowClockListRank.rank;split <;> omega
  · intro x k h off
    apply TriplingLowClockListRank.prices TriplingLowClockNinthRank.banned x k
    change (TriplingIntervalChargedExcept.avoids x 4608 3520 && TriplingLowClockRank.permit x)=true
    exact Bool.and_eq_true_iff.mpr ⟨off,h⟩

/-- The whole progression k=1566+2048j of the clock-two (d,D)=(1,3) family at the 27-class rank. -/
theorem original {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith TriplingLowClockRank.rank P (225550+294912*j)) :
    P (225550+294912*j) ↔ P (9*(225550+294912*j)-1) := by
  apply agreement_of_interval hp j old_bounds _ below
  · exact fun _ pos fee=>TriplingLowClockNinthTree.interval hp old_prices below pos fee
  · unfold TriplingLowClockRank.rank;split <;> omega

/-- The same physical parents at the 28-class rank, with every comparison bought below that parent. -/
theorem agreement {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith TriplingLowClockNinthRank.rank P (225550+294912*j)) :
    P (225550+294912*j) ↔ P (9*(225550+294912*j)-1) := by
  apply agreement_of_interval hp j new_bounds _ below
  · exact fun _ pos fee=>TriplingLowClockNinthTree.interval hp (TriplingLowClockListRank.prices _) below pos fee
  · unfold TriplingLowClockNinthRank.rank TriplingLowClockListRank.rank;split <;> omega

#print axioms original
#print axioms agreement
end CollatzConjecture.TriplingClockTwoNinthMerger
