import Collatz.Community.Ledger.OriginalGate54Payment
import Collatz.Community.Ledger.OriginalGate54Population
namespace CollatzConjecture.OriginalGate54Strict
open Finset TriplingNineStackedThree EvenCoverActualParent
open FundedPopulationStrip (a E K b)
open IndependentParentFrontier (Q)
open AllDyadicPhysicalGates (gate)
open OriginalGate54Population (lowP chosen narrow)
open private member_of_window from Collatz.Community.Ledger.FundedPopulationCompanionDonor
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

theorem population {m v : ℕ} (np : 0 < m) (hit : v∈FundedPopulationHorizon.good m) :
    let B:=b m v
    let w:=gate (chosen m v)
    w∈FundedFullFrontier.frontier B ∧ OriginalGate54Payment.Buy B w ∧
      w∉OriginalGate54Payment.frontier B := by
  obtain ⟨hi,lo,phase,_⟩:=FundedPopulationHorizon.info np hit
  obtain ⟨bot,fee,_,_,_⟩:=FundedPopulationFees.fees (m:=m) phase lo hi
  have inside:=FundedPopulationHorizon.inside np hit
  have off:=FundedPopulationLedger.old_root_off (FundedPopulationStrip.address (m:=m) phase)
    (FundedPopulationLedger.exact_off bot fee inside)
  obtain ⟨above,within⟩:=OriginalGate54Population.chosen_window np hit
  have lower : 769≤chosen m v := by
    unfold OriginalGate54Population.chosen
    rw [OriginalGate54Population.exponent]
    split <;> omega
  have mem:=member_of_window lower bot fee off (fun j hj=>(inside j hj).2.1) above within
  have buy:=OriginalGate54Payment.covered (by omega : 24≤chosen m v) fee within
  exact ⟨mem,buy,fun h=>(mem_filter.mp h).2 buy⟩

theorem strict_lower {m v : ℕ} (np : 0 < m) (hit : v∈narrow m) :
    let B:=b m v
    let w:=gate (lowP m)
    w∈FundedPopulationCompanion.frontier B ∧ w∉OriginalGate54Payment.frontier B := by
  obtain ⟨good,_⟩:=OriginalGate54Population.info hit
  have res:=population np good
  rw [OriginalGate54Population.lower_choice np hit] at res
  refine ⟨mem_filter.mpr ⟨res.1,?_⟩,res.2.2⟩
  intro old
  have exp:=OriginalGate54Population.exponent m
  unfold FundedPopulationCompanion.Buy at old
  rw [OriginalGate54Payment.gate_index (by omega : 24≤lowP m)] at old
  omega

theorem cofinal (N : ℕ) : ∃ m v, N < m ∧ N<b m v ∧ v∈narrow m ∧
    gate (lowP m)∈FundedPopulationCompanion.frontier (b m v) ∧
    gate (lowP m)∉OriginalGate54Payment.frontier (b m v) := by
  let m:=N+2^30
  have large : 2^30≤9*m := by unfold m;omega
  have cnt:=OriginalGate54Population.many large
  have nonzero:=Nat.two_pow_pos (E m)
  obtain ⟨v,mem⟩:=card_pos.mp (by omega : 0<(narrow m).card)
  have np : 0 < m := by unfold m;omega
  obtain ⟨good,_⟩:=OriginalGate54Population.info mem
  obtain ⟨hi,lo,_,_⟩:=FundedPopulationHorizon.info np good
  have top:=Nat.two_pow_pos (E m)
  have pos : 0 < v := by omega
  have size:=(FundedPopulationStrip.shape m v pos).2
  have cap:=Nat.le_mul_of_pos_right (2^(a m)) (show 0<K*v by unfold K;positivity)
  have grow:=Nat.lt_two_pow_self (n:=a m)
  have order : N+101 < a m := by unfold a m;omega
  have result:=strict_lower np mem
  exact ⟨m,v,by unfold m;omega,by omega,mem,result⟩
#print axioms population
#print axioms strict_lower
#print axioms cofinal
end CollatzConjecture.OriginalGate54Strict
