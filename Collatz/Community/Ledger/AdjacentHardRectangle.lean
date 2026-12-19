import Collatz.Community.Ledger.PhysicalAdjacentRays
import Collatz.Community.Ledger.Lower16DutyAdjacentCRT
namespace CollatzConjecture.AdjacentHardRectangle
open Lower16DutyEndpoints (b z)
open Lower16DutyAdjacentCRT (Exact)
open PhysicalAdjacentRays (Clear)
open Lower16PhysicalAdjacent (First)
set_option maxHeartbeats 3000000
theorem every (j seed m : ℕ) (odd : Odd m) :
    ∃ off C,∀ n,C<n → let t:=seed+m*(off+Lower16DutyAdjacentCRT.period j*n)
                     Exact t j ∧ Clear (b t) (96+2*j) :=by
  have pow : Lower16DutyAdjacentCRT.period j=2^(46+2*j) :=by
    unfold Lower16DutyAdjacentCRT.period;rw [pow_add,pow_mul];ring
  obtain ⟨off,all⟩:=Lower16DutyAdjacentCRT.every j seed m odd
  let base:=seed+m*off
  refine ⟨off,2^(50+(46+2*j))*(10*b base+1),?_⟩
  intro n large
  refine ⟨all n,?_⟩
  have raw : 96+2*j=50+(46+2*j) :=by omega
  have source : seed+m*(off+Lower16DutyAdjacentCRT.period j*n)=base+2^(46+2*j)*m*n :=by
    dsimp [base];rw [pow];ring
  have paid:=all n
  have sync : First (b (seed+m*(off+Lower16DutyAdjacentCRT.period j*n)))
      (9*b (seed+m*(off+Lower16DutyAdjacentCRT.period j*n))-1) (96+2*j) :=⟨paid.1,paid.2.1⟩
  rw [raw,source] at sync ⊢
  exact PhysicalAdjacentRays.rect odd large sync
theorem rare (j : ℕ) : ∃ off C,∀ n,C<n →
    let t:=6021004+129140163*(off+Lower16DutyAdjacentCRT.period j*n)
    z t%129140163=76024744 ∧ Exact t j ∧ Clear (b t) (96+2*j) :=by
  obtain ⟨off,C,all⟩:=every j 6021004 129140163 (by decide +kernel)
  exact ⟨off,C,fun n large=>⟨Lower16DutyPlacement.scarce _,all n large⟩⟩
#print axioms every
#print axioms rare
end CollatzConjecture.AdjacentHardRectangle
