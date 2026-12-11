import Collatz.Community.Ledger.FundedPopulationCount
import Collatz.Community.Ledger.EveryHeightThreeCut
namespace CollatzConjecture.FundedPopulationResidual
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open FundedPopulationStrip (b d a K)
open FundedPopulationHorizon (good)
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000
set_option exponentiation.threshold 2000

/-- Every sufficiently large previous-root miss with a funded original tariff
and a lower-arm floor retains a 2026 callback after the fourth-word discount. -/
theorem surviving_gate {B : ℕ} (large : 2^780 < B) (bot : Bottom B) (fee : W B=81000*B)
    (off : HeightTwoLargeFrontier.root B=false)
    (bound : ∀ j ≤ max 768 B.log2,B+288<128*shortcutStep^[j] B) :
    ∃ w∈FundedFullFrontier.frontier B,B≤w ∧ w<2*B+1430 ∧ w%3456=2026 := by
  have before : AllDyadicPhysicalGates.gate 769< B :=
    (by decide +kernel : AllDyadicPhysicalGates.gate 769<2^780).trans large
  obtain ⟨p,early,above,upper⟩:=EveryHeightThreeCut.choose before
  let w:=AllDyadicPhysicalGates.gate p
  change B≤ w at above
  change w<2*B+1430 at upper
  let h:=IndependentParentEndpoints.horizon B
  obtain ⟨j,lim,eq⟩:=IndependentParentEndpoints.attains B h
  have floor:=bound j lim
  change B+288<128*shortcutStep^[j] B at floor
  rw [eq] at floor
  have least : IndependentParentEndpoints.least B h ≤ ReverseTypedFrontier.size B := le_max_left ..
  have room : w<196609*ReverseTypedFrontier.size B := by omega
  have cap:=ReverseTypedFrontier.short B
  have cut:=IndependentParentFrontier.cap_le_top (b:=B) bot
  change IndependentParentEndpoints.cap B ≤ ScaledOuterTrajectories.top B at cut
  have cost : W B ≤ ExactEvenGatePrice.rate*w := by
    have k:=Nat.mul_le_mul_right w (by decide +kernel : 81000 ≤ ExactEvenGatePrice.rate);omega
  have raw:=EveryHeightThreeCut.old (b:=B) (p:=p) early cost (by change w<_;omega)
  have residue:=AllDyadicPhysicalGates.phase p early
  change w%3456=2026 at residue
  have named:=MixedCurrentStrict.remaining (IndependentTypedFrontier.keep B w raw (by omega)) (by omega)
  have old : w∈HeightTwoLargeFrontier.frontier B := by
    change w∈BoundedRepresentativePurchase.guarded HeightTwoLargeFrontier.root
      MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size B
    simp only [BoundedRepresentativePurchase.guarded,off,Bool.false_eq_true,ite_false]
    exact mem_filter.mpr ⟨named,room⟩
  refine ⟨w,mem_filter.mpr ⟨old,?_⟩,above,upper,residue⟩;rintro ⟨matchPhase,_⟩;omega

/-- The dropped gate has a concrete surviving companion in the very same
new menu. These gain counts need not empty an entire original parent. -/
theorem companion {m v : ℕ} (np : 0 < m) (hv : v∈good m) :
    ∃ w∈FundedFullFrontier.frontier (b m v), b m v≤ w ∧ w<2*b m v+1430 ∧ w%3456=2026 := by
  let B:=b m v
  obtain ⟨small,lo,phase,_⟩:=FundedPopulationHorizon.info np hv
  have pv : 0 < v := by omega
  obtain ⟨bot,fee,_,_,_⟩:=FundedPopulationFees.fees (m:=m) phase lo small
  have addr:=FundedPopulationStrip.address (m:=m) phase
  have inside (j : ℕ) (lim : j ≤ max 768 B.log2) := FundedPopulationHorizon.inside np hv j lim
  have off : HeightTwoLargeFrontier.root B=false :=
    FundedPopulationLedger.old_root_off addr (FundedPopulationLedger.exact_off bot fee inside)
  have large : 2^780 < B := by
    have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold a;omega : 786≤ a m)
    have lower:=Nat.le_mul_of_pos_right (2^(a m)) (by unfold K;omega : 0< K*v)
    have eq:=(FundedPopulationStrip.shape m v pv).2
    change B+101=2^(a m)*(K*v) at eq;omega
  exact surviving_gate large bot fee off (fun j lim=>(inside j lim).2.1)

theorem both {m v : ℕ} (np : 0 < m) (hv : v∈good m) :
    d m∈HeightTwoLargeFrontier.frontier (b m v) ∧ d m∉FundedFullFrontier.frontier (b m v) ∧
      (FundedFullFrontier.frontier (b m v)).Nonempty := by
  obtain ⟨before,after⟩:=FundedPopulationLedger.win np hv
  obtain ⟨w,inside,_⟩:=companion np hv
  exact ⟨before,after,⟨w,inside⟩⟩

def live (g : ℕ) := (FundedPopulationCount.fibre g).filter fun B=>(FundedFullFrontier.frontier B).Nonempty

theorem per_gate {m : ℕ} (large : 2^22≤9*m) : 2^(1080*m)≤1024*(live (d m)).card := by
  apply FundedPopulationCount.transfer large
  intro v hv
  have np : 0 < m := by omega
  exact mem_filter.mpr ⟨FundedPopulationCount.member np hv,(both np hv).2.2⟩

theorem power_law {m : ℕ} (large : 2^22≤9*m) :
    (d m)^5≤2^3985*(1024*(live (d m)).card)^7 := by
  have rise:=Nat.pow_le_pow_left (FundedPopulationCount.length m).2.le 5
  have exp : ((2:ℕ)^(797+1512*m))^5=2^3985*(2^(1080*m))^7 := by
    rw [←pow_mul,←pow_mul,←pow_add];congr 1;omega
  exact (rise.trans_eq exp).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (per_gate large) 7))

#print axioms per_gate
#print axioms power_law
#print axioms surviving_gate
#print axioms companion
#print axioms both
end CollatzConjecture.FundedPopulationResidual
