import Collatz.Community.Ledger.TriplingClockEightOnePriceBank
import Collatz.Community.Ledger.TriplingClockEightThirdCertificates

namespace CollatzConjecture.TriplingClockEightOnePriceBank
open TriplingAffineRoute TriplingAffinePriceBank
open private avoids avoids_sound from Collatz.Ledger.TriplingIntervalRoute
open private lowerRow decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

theorem bounds {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) (n : ℕ) :
    base n ≤ rank base n ∧ rank base n ≤ 2^20*n := by
  obtain ⟨lo,hi⟩:=TriplingClockEightThirdPriceBank.bounds hb n
  refine ⟨lo.trans (extends_rank base n),?_⟩
  unfold rank
  split
  · exact max_le hi (Nat.mul_le_mul_right n ((charge_le caps (n,0)).trans (by decide)))
  · exact hi

theorem clock_eleven_budget (base : ℕ→ℕ) {n : ℕ} (h:n%36864=4627) : 5*n≤rank base n :=
  (TriplingClockEightThirdPriceBank.clock_eleven_budget base h).trans (extends_rank base n)
theorem clock_twelve_budget (base : ℕ→ℕ) {n : ℕ} (h:n%73728=59923) : 3*n≤rank base n :=
  (TriplingClockEightThirdPriceBank.clock_twelve_budget base h).trans (extends_rank base n)
theorem residue192_budget (base : ℕ→ℕ) {n : ℕ} (h:n%512=192) : 152*n≤rank base n :=
  (TriplingClockEightThirdPriceBank.residue192_budget base h).trans (extends_rank base n)
theorem sparse_budget (base : ℕ→ℕ) {n : ℕ} (h:n%sparseMod=sparseResidue) : 4*n≤rank base n :=
  (TriplingClockEightThirdPriceBank.sparse_budget base h).trans (extends_rank base n)

theorem high_words : ∀ (i : Fin 9) (j : Fin 2), i.val≠0 ∨ j.val=1 →
    let row := lowerRow i.val (2+j.val)
    checkExit rule row.1 (2^22*9) (2^i.val) 869 (decode row.2)=true := by decide +kernel

theorem clock_eleven_certified : TriplingAffineClockEleven.Certified rule := by decide +kernel

theorem clock_twelve_certified : TriplingAffineClockTwelve.Certified rule := by decide +kernel

theorem transport_certified : TriplingAffineClockTransport.Certified rule := by decide +kernel

private theorem thirteen_off : ∀ x∈TriplingClockThirteenGateBudget.gates,
    avoids x 9216 550=true := by decide +kernel

theorem thirteen_gate_prices {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base)
    (x : Form) (k : ℕ) (mem : x∈TriplingClockThirteenGateBudget.gates) :
    rank base (value x k)≤TriplingClockThirteenGateBudget.fee x*base (value x k) := by
  rw [off base (avoids_sound (thirteen_off x mem) k)]
  exact TriplingClockEightThirdPriceBank.thirteen_gate_prices hb x k mem

#print axioms bounds
#print axioms high_words
#print axioms clock_eleven_certified
#print axioms clock_twelve_certified
#print axioms transport_certified
#print axioms thirteen_gate_prices
end CollatzConjecture.TriplingClockEightOnePriceBank
