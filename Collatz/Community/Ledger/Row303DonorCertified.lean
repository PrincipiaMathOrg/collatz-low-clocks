import Collatz.Community.Ledger.Row303DonorContact
import Collatz.Community.Ledger.FundedPopulationPinnedGate

/-!
The surviving 2026 callback of the funded population at `m=52+243*j` is bought
by a row303 donor: the same physical gate is a member of the full funded frontier
of the caller `b`, and its tripling agreement follows from the actual callback
below `b`.
-/
namespace CollatzConjecture.Row303DonorCertified
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open FundedPopulationStrip (b E)
open FundedPopulationHorizon (good)
open Row303DonorContact (w p)
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

theorem height (j : ℕ) : w j=AllDyadicPhysicalGates.gate (853+1512*(52+243*j)) := by
  unfold w p AllDyadicPhysicalGates.gate
  rw [show 853+1512*(52+243*j)=79477+367416*j by omega]

/-- Membership of the gate in the full funded frontier and its purchase from the
genuine callback below the same caller. -/
theorem certified {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {j v : ℕ}
    (hv : v∈good (52+243*j)) (top : 49*2^(E (52+243*j))≤64*v)
    (below : TriplingAgreementBelowWith W P (b (52+243*j) v)) :
    w j∈FundedFullFrontier.frontier (b (52+243*j) v) ∧ IndependentParentFrontier.Q P (w j) := by
  have np : 0<52+243*j := by omega
  obtain ⟨mem,far,fee⟩:=FundedPopulationPinnedGate.member (m:=52+243*j) (v:=v) np hv top
  rw [←height j] at mem
  refine ⟨mem,Row303DonorContact.callback inv below j ?_⟩
  rw [fee,show p j=853+1512*(52+243*j) by unfold p;omega];omega

#print axioms certified
end CollatzConjecture.Row303DonorCertified
