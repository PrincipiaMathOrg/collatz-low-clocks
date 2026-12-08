import Collatz.Community.Ledger.TriplingClockEightWeakPriceBank
import Collatz.Community.Ledger.TriplingClockNineZeroRetained
namespace CollatzConjecture.TriplingClockEightWeakCertificates
open TriplingAffineRoute TriplingAffinePriceBank
open private avoids from Collatz.Ledger.TriplingIntervalRoute
open private lowerRow decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open TriplingClockEightWeakPriceBank (rule)
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

theorem high_words : ∀ (i : Fin 9) (j : Fin 2), i.val≠0 ∨ j.val=1 →
    let row := lowerRow i.val (2+j.val)
    checkExit rule row.1 (2^22*9) (2^i.val) 869 (decode row.2)=true := by decide +kernel

theorem clock_eleven_certified : TriplingAffineClockEleven.Certified rule := by decide +kernel

theorem clock_twelve_certified : TriplingAffineClockTwelve.Certified rule := by decide +kernel

theorem transport_certified : TriplingAffineClockTransport.Certified rule := by decide +kernel

theorem thirteen_prices : ∀ x ∈ TriplingClockThirteenGateBudget.gates,
    avoids x 2359296 226540=true ∨ 2≤TriplingClockThirteenGateBudget.fee x := by decide +kernel
#print axioms high_words
#print axioms clock_eleven_certified
#print axioms clock_twelve_certified
#print axioms transport_certified
#print axioms thirteen_prices
end CollatzConjecture.TriplingClockEightWeakCertificates
