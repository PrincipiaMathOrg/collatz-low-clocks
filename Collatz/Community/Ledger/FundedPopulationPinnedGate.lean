import Collatz.Community.Ledger.FundedPopulationResidual

/-!
The surviving 2026 callback of a funded population caller, with its dyadic
height named.  `FundedPopulationResidual.surviving_gate` only says that some gate
`243*2^p-1430` in the factor-two window survives; here the height is an input, and
on the upper band `49*2^E ≤ 64*v` of the population it is `p=853+1512*m`.
-/
namespace CollatzConjecture.FundedPopulationPinnedGate
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open FundedPopulationStrip (b a E K)
open FundedPopulationHorizon (good)
open AllDyadicPhysicalGates (gate)
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000
set_option exponentiation.threshold 2000

/-- A named dyadic gate in the factor-two window above a funded previous-root miss
is a member of the full funded frontier. -/
theorem pinned {B p : ℕ} (early : 769 ≤ p) (above : B ≤ gate p) (upper : gate p<2*B+1430)
    (bot : Bottom B) (fee : W B=81000*B) (off : HeightTwoLargeFrontier.root B=false)
    (bound : ∀ j ≤ max 768 B.log2,B+288<128*shortcutStep^[j] B) :
    gate p∈FundedFullFrontier.frontier B := by
  let w:=gate p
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
  refine mem_filter.mpr ⟨old,?_⟩;rintro ⟨matchPhase,_⟩;omega

/-- On the upper band of the population the caller sits in the factor-two window
below the gate of height `853+1512*m`, and at least `100*2^p` above zero. -/
theorem band {m v : ℕ} (hi : v<2^(E m)) (top : 49*2^(E m)≤64*v) :
    b m v≤ gate (853+1512*m) ∧ gate (853+1512*m)<2*b m v+1430 ∧
      100*2^(853+1512*m)≤ b m v := by
  have pE:=Nat.two_pow_pos (E m)
  have pA:=Nat.two_pow_pos (a m)
  have pv : 0<v := by omega
  obtain ⟨_,sh⟩:=FundedPopulationStrip.shape m v pv
  let s:=2^(a m)*v
  let t:=2^(a m)*2^(E m)
  have e1 : 2^(a m)*(K*v)=23698162860765431943225*s := by dsimp [s];unfold K;ring
  have e2 : (2:ℕ)^(853+1512*m)=147573952589676412928*t := by
    dsimp [t];rw [←pow_add,show 853+1512*m=67+(a m+E m) by unfold a E;omega,pow_add];rfl
  have lt : s<t := Nat.mul_lt_mul_of_pos_left hi pA
  have ge : 49*t≤64*s := by
    have:=Nat.mul_le_mul_left (2^(a m)) top
    dsimp [s,t];rw [show 49*(2^(a m)*2^(E m))=2^(a m)*(49*2^(E m)) by ring,
      show 64*(2^(a m)*v)=2^(a m)*(64*v) by ring];exact this
  have pt : 0<t := Nat.mul_pos pA pE
  rw [e1] at sh
  unfold gate;rw [e2];omega

/-- The physical gate of height `853+1512*m` is a member of the full funded
frontier of every retained upper-band caller, whose original fee is exact. -/
theorem member {m v : ℕ} (np : 0 < m) (hv : v∈good m) (top : 49*2^(E m)≤64*v) :
    gate (853+1512*m)∈FundedFullFrontier.frontier (b m v) ∧
      100*2^(853+1512*m)≤ b m v ∧ W (b m v)=81000*b m v := by
  let B:=b m v
  obtain ⟨small,lo,phase,_⟩:=FundedPopulationHorizon.info np hv
  obtain ⟨bot,fee,_,_,_⟩:=FundedPopulationFees.fees (m:=m) phase lo small
  have addr:=FundedPopulationStrip.address (m:=m) phase
  have inside (j : ℕ) (lim : j ≤ max 768 B.log2) := FundedPopulationHorizon.inside np hv j lim
  have off : HeightTwoLargeFrontier.root B=false :=
    FundedPopulationLedger.old_root_off addr (FundedPopulationLedger.exact_off bot fee inside)
  obtain ⟨above,upper,far⟩:=band small top
  exact ⟨pinned (by omega) above upper bot fee off (fun j lim=>(inside j lim).2.1),far,fee⟩

#print axioms member
end CollatzConjecture.FundedPopulationPinnedGate
