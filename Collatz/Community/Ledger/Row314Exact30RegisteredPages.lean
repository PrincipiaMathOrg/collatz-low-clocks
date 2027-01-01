import Collatz.Community.Ledger.Row314Exact30SignedPortfolio
import Collatz.Community.Ledger.Row314Common13WalletAffine

namespace CollatzConjecture.Row314Exact30RegisteredPages
open Row314Common13WalletAffine (Ray Registered accepts bound)
open Row314Common13TicketData (Entry)
open Row314Exact30SignedPortfolio (Verified Available physical intercept slope)
open Row314Exact30OriginalClient (source)
open Row314RunOneSourceOriginalClient (Witness)

/-- The registry price, the original strict interval and both physical contacts are
    checked on the same affine donor. -/
def valid (r : Ray) (e : Entry) : Bool :=
  (e.valid intercept slope && accepts r e.donorBase e.donorStep e.fee) &&
    Row314Common13OddTraces.checked intercept slope 42 true e

theorem verified {r : Ray} {e : Entry} (price : Registered r)
    (ok : valid r e = true) : Verified e := by
  simp only [valid, Bool.and_eq_true] at ok
  exact ⟨ok.1.1, bound price ok.1.2, ok.2⟩

theorem member {r : Ray} {entries : List Entry} (price : Registered r)
    (page : entries.all (valid r) = true) {e : Entry} (mem : e ∈ entries) :
    Verified e := verified price (List.all_eq_true.mp page e mem)

/-- A whole cofactor progression lies inside both selected donors' domains. -/
theorem pair {extend contract : Entry} {base period : Nat}
    (upper : Verified extend) (lower : Verified contract)
    (onPos : ∃ i j, base = extend.first + extend.stride*i ∧ period = extend.stride*j)
    (onNeg : ∃ i j, base = contract.first + contract.stride*i ∧ period = contract.stride*j)
    (positive : extend.signs.testBit 1 = true) (negative : contract.signs.testBit 0 = true)
    (k : Nat) : Witness (source (base+period*k)) := by
  apply Row314Exact30SignedPortfolio.selected
  have limit : physical (base+period*k) < 2 :=
    (Row314Common13UpperPorts.sign ((shortcutStep^[42]) (9*source (base+period*k)-1))).isLt
  by_cases zero : physical (base+period*k) = 0
  · obtain ⟨i,j,first,step⟩ := onNeg
    refine ⟨contract, i+j*k, lower, ?_, ?_⟩
    · rw [first,step]
      ring
    · rwa [zero]
  · have one : physical (base+period*k) = 1 := by omega
    obtain ⟨i,j,first,step⟩ := onPos
    refine ⟨extend, i+j*k, upper, ?_, ?_⟩
    · rw [first,step]
      ring
    · rwa [one]

#print axioms verified
#print axioms member
#print axioms pair
end CollatzConjecture.Row314Exact30RegisteredPages
