import Collatz.Community.Ledger.TernaryReversal33Frontier
import Collatz.Community.Ledger.OriginalGate54Payment

namespace CollatzConjecture.OriginalFarSiblingWindow
open Finset Function TriplingNineStackedThree EvenCoverActualParent IndependentParentFrontier
open AllDyadicPhysicalGates (gate)
open TernaryReversal33Frontier (frontierOf)
open FundedParentGeometry (outer)
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
set_option exponentiation.threshold 1600

/-- The two prices can be removed from any existing original-rank menu. -/
def filtered (F : Menu) (b : ℕ) := ((F b).filter fun w=>¬FundedPopulationCompanion.Buy b w).filter
  fun w=>¬OriginalGate54Payment.Buy b w

theorem refines (F : Menu) : Refines F (filtered F) := by
  have first : Refines F (fun B=>(F B).filter fun w=>¬FundedPopulationCompanion.Buy B w) := by
    apply filter_paid
    intro P inv B below w hit
    exact FundedPopulationCompanion.funded inv below hit
  apply IndependentParentFrontier.trans first
  apply filter_paid
  intro P inv B below w hit
  exact OriginalGate54Payment.funded inv below hit

/-- A whole seven-gate interval is within the physical horizon and beyond
both exact donor wallets. The statement is uniform over every previous root. -/
theorem siblings {B : ℕ} {g : ℕ→Bool} (large : 2^780 < B) (bot : Bottom B)
    (fee : W B=81000*B) (old : (frontierOf g B).Nonempty)
    (bound : ∀ j ≤ max 768 B.log2,B+288 < 128*shortcutStep^[j] B) :
    ∃ p, 769 ≤ p ∧ B ≤ gate p ∧ gate p < 2*B+1430 ∧ ∀ i : ℕ, 3 ≤ i → i ≤ 9 →
      gate (p+i)∈filtered (frontierOf g) B ∧ gate (p+i)%3456=2026 ∧
      8*B ≤ gate (p+i) ∧ gate (p+i) < 1024*B+1462890 ∧
      B < 45*2^(p+i) ∧ B < 54*2^(p+i)-332 := by
  obtain ⟨w0,member⟩:=old
  have goff : g B=false := by
    apply Bool.eq_false_iff.mpr;intro hit;simp [frontierOf,hit] at member
  have was : w0∈FundedFullFrontier.frontier B := by simpa [frontierOf,goff] using member
  have prior : w0∈HeightTwoLargeFrontier.frontier B := (mem_filter.mp was).1
  have off : HeightTwoLargeFrontier.root B=false := by
    apply Bool.eq_false_iff.mpr;intro hit
    change w0∈BoundedRepresentativePurchase.guarded HeightTwoLargeFrontier.root
      MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size B at prior
    simp [BoundedRepresentativePurchase.guarded,hit] at prior
  have before : gate 769 < B := (by decide +kernel : gate 769 < 2^780).trans large
  obtain ⟨p,early,above,upper⟩:=EveryHeightThreeCut.choose before
  refine ⟨p,early,above,upper,?_⟩
  intro i lo hi
  let w:=gate (p+i)
  have word : 769 ≤ p+i := by omega
  have eight : 8 ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) lo
  have limit : (2:ℕ)^i ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi
  have ge:=Nat.mul_le_mul_left (2^p) eight
  have le:=Nat.mul_le_mul_left (2^p) limit
  rw [←pow_add] at ge le
  have pbig : 16 ≤ (2:ℕ)^p := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 4 ≤ p)
  have span : 8*B ≤ w ∧ w < 1024*B+1462890 ∧ B < 45*2^(p+i) ∧ B < 54*2^(p+i)-332 := by
    change B ≤ 243*2^p-1430 at above
    change 243*2^p-1430 < 2*B+1430 at upper
    change 8*B ≤ 243*2^(p+i)-1430 ∧ 243*2^(p+i)-1430 < _ ∧ _
    exact ⟨by omega,by omega,by omega,by omega⟩
  let h:=IndependentParentEndpoints.horizon B
  obtain ⟨j,lim,eq⟩:=IndependentParentEndpoints.attains B h
  have floor:=bound j lim
  change B+288 < 128*shortcutStep^[j] B at floor
  rw [eq] at floor
  have least : IndependentParentEndpoints.least B h ≤ ReverseTypedFrontier.size B := le_max_left ..
  have room : w < 196609*ReverseTypedFrontier.size B := by omega
  have cap:=ReverseTypedFrontier.short B
  have cut:=IndependentParentFrontier.cap_le_top (b:=B) bot
  change IndependentParentEndpoints.cap B ≤ ScaledOuterTrajectories.top B at cut
  have cost : W B ≤ ExactEvenGatePrice.rate*w := by
    have k:=Nat.mul_le_mul_right w (by decide +kernel : 81000 ≤ ExactEvenGatePrice.rate);omega
  have raw:=EveryHeightThreeCut.old (b:=B) (p:=p+i) word cost (by change w < _;omega)
  have residue:=AllDyadicPhysicalGates.phase (p+i) word
  change w%3456=2026 at residue
  have named:=MixedCurrentStrict.remaining (IndependentTypedFrontier.keep B w raw (by omega)) (by omega)
  have mid : w∈HeightTwoLargeFrontier.frontier B := by
    change w∈BoundedRepresentativePurchase.guarded HeightTwoLargeFrontier.root
      MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size B
    simp only [BoundedRepresentativePurchase.guarded,off,Bool.false_eq_true,ite_false]
    exact mem_filter.mpr ⟨named,room⟩
  have full : w∈FundedFullFrontier.frontier B := by
    refine mem_filter.mpr ⟨mid,?_⟩;rintro ⟨phase,_⟩;omega
  have eqIdx:=OriginalGate54Payment.gate_index (p:=p+i) (by omega : 24 ≤ p+i)
  have first : ¬FundedPopulationCompanion.Buy B w := by
    unfold FundedPopulationCompanion.Buy;dsimp only [w];rw [eqIdx,fee];omega
  have second : ¬OriginalGate54Payment.Buy B w := by
    unfold OriginalGate54Payment.Buy;dsimp only [w];rw [eqIdx,fee];omega
  have live : w∈frontierOf g B := by simpa [frontierOf,goff] using full
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨live,first⟩,second⟩,residue,span⟩

#print axioms refines
#print axioms siblings
end CollatzConjecture.OriginalFarSiblingWindow
