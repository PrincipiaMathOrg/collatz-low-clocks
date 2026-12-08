import Collatz.Community.Ledger.TriplingClockEightThirdCertificates
import Collatz.Community.Ledger.TriplingClockEightThirdIntervalBank
namespace CollatzConjecture.TriplingClockEightThirdPriceBank
open TriplingAffineRoute TriplingAffinePriceBank

theorem extends_weak (base : ℕ→ℕ) (n : ℕ) : TriplingClockNineWeakPriceBank.rank base n≤rank base n :=
  (TriplingClockEightWeakPriceBank.extends_rank base n).trans (extends_rank base n)

theorem initial_interval {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (oracle : Prices rule V) {B n : ℕ} (below : TriplingAgreementBelowWith V P B)
    (pos:0<n) (fee:38*n<V B) : P n↔P 1 :=
  TriplingClockEightThirdIntervalBank.initial_interval hp oracle below pos fee
end CollatzConjecture.TriplingClockEightThirdPriceBank
