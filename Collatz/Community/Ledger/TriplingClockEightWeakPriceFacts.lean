import Collatz.Community.Ledger.TriplingClockEightWeakPriceBank
namespace CollatzConjecture.TriplingClockEightWeakPriceBank
open TriplingAffineRoute TriplingAffinePriceBank
theorem rank_eq_of_off (base : ℕ→ℕ) {n : ℕ} (off:n%2359296≠226540) :
    rank base n=TriplingClockNineZeroPriceBank.rank base n := by
  simp only [rank,TriplingClockTwelvePriceBank.raiseRank,ite_eq_right off]
theorem extends_rank_old (base : ℕ→ℕ) (n : ℕ) : TriplingClockNineZeroPriceBank.rank base n≤rank base n := by
  unfold rank TriplingClockTwelvePriceBank.raiseRank
  split
  · exact le_max_left ..
  · exact le_rfl
theorem bounds {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) (n : ℕ) :
    base n≤rank base n ∧ rank base n≤2^20*n := by
  refine ⟨(TriplingClockNineZeroPriceBank.bounds hb n).1.trans (extends_rank_old base n),?_⟩
  have old:=(TriplingClockNineZeroPriceBank.bounds hb n).2
  unfold rank TriplingClockTwelvePriceBank.raiseRank
  split
  · exact max_le old (Nat.mul_le_mul_right n (by decide))
  · exact old
theorem marked (base : ℕ→ℕ) {n : ℕ} (mark:n%2359296=226540) : 2*n≤rank base n := by
  simp only [rank,TriplingClockTwelvePriceBank.raiseRank,ite_eq_left mark]
  exact le_max_right ..
theorem initial_interval {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (oracle : Prices rule V) {B n : ℕ} (below : TriplingAgreementBelowWith V P B)
    (pos:0<n) (fee:38*n<V B) : P n↔P 1 := interval_of_cover hp oracle interval_cover below pos fee
end CollatzConjecture.TriplingClockEightWeakPriceBank
