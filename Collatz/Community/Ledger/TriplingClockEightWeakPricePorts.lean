import Collatz.Community.Ledger.TriplingClockEightWeakPriceFacts
import Collatz.Community.Ledger.TriplingClockEightWeakCertificates
import Collatz.Community.Ledger.TriplingClockNineZeroRetained
namespace CollatzConjecture.TriplingClockEightWeakPriceBank
open TriplingAffinePriceBank

theorem extends_rank (base : ℕ→ℕ) (n : ℕ) : TriplingClockNineWeakPriceBank.rank base n≤rank base n :=
  (TriplingClockNineZeroPriceBank.extends_rank base n).trans (extends_rank_old base n)

theorem clock_eleven_budget (base : ℕ→ℕ) {n : ℕ} (h:n%36864=4627) : 5*n≤rank base n :=
  (TriplingClockNineZeroPriceBank.clock_eleven_budget base h).trans (extends_rank_old base n)
theorem clock_twelve_budget (base : ℕ→ℕ) {n : ℕ} (h:n%73728=59923) : 3*n≤rank base n :=
  (TriplingClockNineZeroPriceBank.clock_twelve_budget base h).trans (extends_rank_old base n)
theorem residue192_budget (base : ℕ→ℕ) {n : ℕ} (h:n%512=192) : 152*n≤rank base n :=
  (TriplingClockNineZeroPriceBank.residue192_budget base h).trans (extends_rank_old base n)
theorem sparse_budget (base : ℕ→ℕ) {n : ℕ} (h:n%sparseMod=sparseResidue) : 4*n≤rank base n :=
  (TriplingClockNineZeroPriceBank.sparse_budget base h).trans (extends_rank_old base n)
abbrev clock_eleven_certified := TriplingClockEightWeakCertificates.clock_eleven_certified
abbrev clock_twelve_certified := TriplingClockEightWeakCertificates.clock_twelve_certified
abbrev transport_certified := TriplingClockEightWeakCertificates.transport_certified
abbrev high_words := TriplingClockEightWeakCertificates.high_words
end CollatzConjecture.TriplingClockEightWeakPriceBank

namespace CollatzConjecture.TriplingClockEightWeakPricePorts
open TriplingAffineRoute
open private zero_gate_prices from Collatz.Community.Ledger.TriplingClockNineZeroRetained
open private avoids_sound from Collatz.Ledger.TriplingIntervalRoute

theorem thirteen_gate_prices {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base)
    (x : Form) (k : ℕ) (mem:x∈TriplingClockThirteenGateBudget.gates) :
    TriplingClockEightWeakPriceBank.rank base (value x k)≤TriplingClockThirteenGateBudget.fee x*base (value x k) := by
  have prior:=zero_gate_prices hb x k mem
  by_cases hit:(value x k)%2359296=226540
  · rw [TriplingClockEightWeakPriceBank.rank,TriplingClockTwelvePriceBank.raiseRank,ite_eq_left hit]
    apply max_le prior
    have fee:2≤TriplingClockThirteenGateBudget.fee x := by
      rcases TriplingClockEightWeakCertificates.thirteen_prices x mem with off|cap
      · exact False.elim ((avoids_sound off k) hit)
      · exact cap
    exact Nat.mul_le_mul fee ((extendedTriplingWeight_ge _).trans (hb.1 _))
  · rw [TriplingClockEightWeakPriceBank.rank,TriplingClockTwelvePriceBank.raiseRank,ite_eq_right hit]
    exact prior
end CollatzConjecture.TriplingClockEightWeakPricePorts
