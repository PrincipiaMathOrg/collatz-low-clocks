import Collatz.Community.Ledger.TriplingClockEightThirdPriceBank
import Collatz.Community.Ledger.TriplingClockEightWeakPricePorts

namespace CollatzConjecture.TriplingClockEightThirdPriceBank
open TriplingAffineRoute TriplingAffinePriceBank
open private avoids avoids_sound from Collatz.Ledger.TriplingIntervalRoute
open private lowerRow decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

theorem bounds {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) (n : ℕ) :
    base n ≤ rank base n ∧ rank base n ≤ 2^20*n := by
  obtain ⟨lo,hi⟩:=TriplingClockEightWeakPriceBank.bounds hb n
  refine ⟨lo.trans (extends_rank base n),?_⟩
  unfold rank
  split
  · exact max_le hi (Nat.mul_le_mul_right n ((charge_le caps (n,0)).trans (by decide)))
  · exact hi

theorem clock_eleven_budget (base : ℕ→ℕ) {n : ℕ} (h:n%36864=4627) : 5*n≤rank base n :=
  (TriplingClockEightWeakPriceBank.clock_eleven_budget base h).trans (extends_rank base n)
theorem clock_twelve_budget (base : ℕ→ℕ) {n : ℕ} (h:n%73728=59923) : 3*n≤rank base n :=
  (TriplingClockEightWeakPriceBank.clock_twelve_budget base h).trans (extends_rank base n)
theorem residue192_budget (base : ℕ→ℕ) {n : ℕ} (h:n%512=192) : 152*n≤rank base n :=
  (TriplingClockEightWeakPriceBank.residue192_budget base h).trans (extends_rank base n)
theorem sparse_budget (base : ℕ→ℕ) {n : ℕ} (h:n%sparseMod=sparseResidue) : 4*n≤rank base n :=
  (TriplingClockEightWeakPriceBank.sparse_budget base h).trans (extends_rank base n)

theorem high_words : ∀ (i : Fin 9) (j : Fin 2), i.val≠0 ∨ j.val=1 →
    let row := lowerRow i.val (2+j.val)
    checkExit rule row.1 (2^22*9) (2^i.val) 869 (decode row.2)=true := by decide +kernel

theorem clock_eleven_certified : TriplingAffineClockEleven.Certified rule := by decide +kernel

theorem clock_twelve_certified : TriplingAffineClockTwelve.Certified rule := by decide +kernel

theorem transport_certified : TriplingAffineClockTransport.Certified rule := by decide +kernel

private theorem thirteen_caps : ∀ x∈TriplingClockThirteenGateBudget.gates,
    avoids x 4608 2323=true ∨ charge caps x≤TriplingClockThirteenGateBudget.fee x := by decide +kernel

theorem thirteen_gate_prices {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base)
    (x : Form) (k : ℕ) (mem : x∈TriplingClockThirteenGateBudget.gates) :
    rank base (value x k)≤TriplingClockThirteenGateBudget.fee x*base (value x k) := by
  have old:=TriplingClockEightWeakPricePorts.thirteen_gate_prices hb x k mem
  by_cases mark : value x k%4608=2323
  · rw [rank,ite_eq_left mark]
    apply max_le old
    rcases thirteen_caps x mem with free|fee
    · exact ((avoids_sound free k) mark).elim
    · exact Nat.mul_le_mul ((charge_at caps x k).trans fee)
        ((extendedTriplingWeight_ge _).trans (hb.1 _))
  · rwa [off base mark]

#print axioms bounds
#print axioms high_words
#print axioms clock_eleven_certified
#print axioms clock_twelve_certified
#print axioms transport_certified
#print axioms thirteen_gate_prices
end CollatzConjecture.TriplingClockEightThirdPriceBank
