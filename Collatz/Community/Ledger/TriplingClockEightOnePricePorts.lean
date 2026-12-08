import Collatz.Community.Ledger.TriplingClockEightOneCertificates
import Collatz.Community.Ledger.TriplingClockEightOneIntervalBank
import Collatz.Community.Ledger.TriplingClockEightThirdPricePorts
namespace CollatzConjecture.TriplingClockEightOnePriceBank
open TriplingAffineRoute TriplingAffinePriceBank

theorem extends_weak (base : ℕ→ℕ) (n : ℕ) : TriplingClockNineWeakPriceBank.rank base n≤rank base n :=
  (TriplingClockEightThirdPriceBank.extends_weak base n).trans (extends_rank base n)

theorem initial_interval {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (oracle : Prices rule V) {B n : ℕ} (below : TriplingAgreementBelowWith V P B)
    (pos:0<n) (fee:38*n<V B) : P n↔P 1 :=
  TriplingClockEightOneIntervalBank.initial_interval hp oracle below pos fee
end CollatzConjecture.TriplingClockEightOnePriceBank
