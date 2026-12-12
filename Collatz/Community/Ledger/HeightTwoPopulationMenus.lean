import Collatz.Community.Ledger.HeightTwoPopulationGrid
import Collatz.Community.Ledger.HeightTwoLargeFrontier
namespace CollatzConjecture.HeightTwoPopulationMenus
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open HeightTwoPopulationGrid (address source)
open HeightTwoPopulationTrajectory (limit)
open private cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow
set_option maxHeartbeats 2300000

def Deleted (b : ℕ) : Prop :=
  HeightTwoLargeFrontier.frontier b=∅ ∧ (HeightTwoLargeFrontier.old b).Nonempty

private theorem bot (t w : ℕ) : Bottom (source t w) := by
  rw [HeightTwoPopulationGrid.position]
  exact Or.inr (Or.inr (by omega))

private theorem capW (t w : ℕ) : W (source t w)≤2097152000*source t w := by
  have h:=cap_rank 1 (source t w) (by decide)
  simpa only [Nat.mul_one,ThreeOriginalPrices.rank_bottom _ (bot t w)] using h

theorem exact_off {t w : ℕ} (hu : 1+9*w ≤ limit (HeightTwoPopulationGrid.grade t)) :
    ExactEvenGateCriterion.accepts (source t w)=false := by
  let b:=source t w
  have h (j : ℕ) (lim : j ≤ max 768 b.log2) :
      2 < shortcutStep^[j] b ∧ b≤78*shortcutStep^[j] b ∧
      shortcutStep^[j] b≠shortcutStep^[j] (9*b-1) :=
    HeightTwoPopulationTrajectory.wall _ _ j (by unfold HeightTwoPopulationGrid.grade;omega) (by omega) hu lim
  apply Bool.eq_false_iff.mpr;intro yes
  rcases (ExactEvenGateCriterion.normal (bot t w)).mp yes with con|pair
  · obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp con
    have lim:=List.mem_range.mp mem
    change j < max 768 b.log2+1 at lim
    obtain ⟨above,_,apart⟩:=h j (by omega)
    rcases of_decide_eq_true ok with same|⟨one,_⟩|⟨two,_⟩
    · exact apart same
    · change shortcutStep^[j] b=1 at one;omega
    · change shortcutStep^[j] b=2 at two;omega
  obtain ⟨j,lim,px,cheap⟩:=(ExactEvenGateCriterion.arm_iff _ _).mp pair.1
  let x:=shortcutStep^[j] b
  obtain ⟨_,floor,_⟩:=h j lim
  change b≤78*x at floor
  change 0 < x at px
  change ExactEvenGatePrice.rate*ExactEvenGatePrice.last x < W b at cheap
  have gate:=((ExactEvenGatePrice.maximum px).2 x).mp (by omega)
  have rate:=Nat.mul_le_mul_right (ExactEvenGatePrice.last x)
    (by decide +kernel : 2097152000*78 ≤ ExactEvenGatePrice.rate)
  have bound : W b≤2097152000*b := capW t w
  omega

theorem previous_off {t w : ℕ} (hu : 1+9*w ≤ limit (HeightTwoPopulationGrid.grade t))
    (hit : HeightTwoLargeBook.accepted (address t w)=true) : HeightTwoLargeFrontier.previous (source t w)=false := by
  let b:=source t w
  have power:=HeightTwoPopulationGrid.not_power t w (b+12).log2
  have first : OriginalPaidCallers.bought b=false := by
    unfold OriginalPaidCallers.bought;apply decide_eq_false;intro ok;exact power ok.1
  have second : MixedAllElevenPurchase.covered b=false := by
    unfold MixedAllElevenPurchase.covered;apply decide_eq_false;intro ok;exact power ok.1
  have third : OriginalSinglePurchase.covers b=false := by
    unfold OriginalSinglePurchase.covers;apply decide_eq_false;intro ok;exact power ok.1
  have fourth : OriginalZeroFrontier.covers b=false := by
    unfold OriginalZeroFrontier.covers;apply decide_eq_false;intro ok;exact power ok.1
  have form : b=HeightTwoLiteralPrice.parent (address t w) := HeightTwoPopulationGrid.position t w
  have anchor : CommonPredecessorWallet.hit b=false := by
    apply decide_eq_false;intro big
    have avoid:=HeightTwoLargeFrontier.all_avoid_anchor hit
    rw [←form] at avoid
    exact avoid ((by decide +kernel : (2187:ℕ)∣3^171).trans big)
  obtain ⟨other314,other303⟩:=HeightTwoPopulationGrid.old_rows t w
  have two : OriginalTwoRowDonation.covered b=false := by
    apply decide_eq_false
    change b%589824≠128971 at other303
    change b%147456=65458 at other314
    omega
  have six : TernaryDonorGuard.covered b=false := by
    apply Bool.eq_false_iff.mpr;intro yes
    obtain ⟨s,mem,yes⟩:=List.any_eq_true.mp yes
    have rem : b%s.span=s.base := of_decide_eq_true yes
    have eq : b=TernaryDonorWords.source s (b/s.span) := by
      unfold TernaryDonorWords.source;rw [←rem];exact (Nat.mod_add_div ..).symm
    have row:=(TernaryDonorWords.prices mem (b/s.span)).2.2.1
    rw [←eq] at row
    change b%147456=65458 at other314
    omega
  have exactFalse : ExactEvenGateCriterion.accepts b=false:=exact_off hu
  change HeightTwoLargeFrontier.previous b=false
  simp [HeightTwoLargeFrontier.previous,OriginalZeroFrontier.root,MixedCurrentParentUnion.root,
    TernaryDonorGuard.root,MixedPredecessorGuard.root,exactFalse,anchor,six,two,first,second,third,fourth]

theorem witness {t w : ℕ} (hu : 1+9*w ≤ limit (HeightTwoPopulationGrid.grade t)) (hit : HeightTwoLargeBook.accepted (address t w)=true) :
    ∃ d∈HeightTwoLargeFrontier.old (source t w),d%3456=2026 := by
  let b:=source t w
  have huge : 2^780 < b := (HeightTwoPopulationTrajectory.within _ _ (by unfold HeightTwoPopulationGrid.grade;omega)
    (by omega : 0<1+9*w) hu).1
  have before : AllDyadicPhysicalGates.gate 769 < b :=
    (by decide +kernel : AllDyadicPhysicalGates.gate 769<2^780).trans huge
  obtain ⟨p,early,above,upper⟩:=EveryHeightThreeCut.choose before
  let d:=AllDyadicPhysicalGates.gate p
  change b ≤ d at above
  change d<2*b+1430 at upper
  let h:=IndependentParentEndpoints.horizon b
  obtain ⟨j,lim,eq⟩:=IndependentParentEndpoints.attains b h
  have floor:=(HeightTwoPopulationTrajectory.wall _ _ j (by unfold HeightTwoPopulationGrid.grade;omega)
    (by omega : 0<1+9*w) hu lim).2.1
  change b≤78*shortcutStep^[j] b at floor;rw [eq] at floor
  have least : IndependentParentEndpoints.least b h ≤ ReverseTypedFrontier.size b := le_max_left ..
  have room : d<196609*ReverseTypedFrontier.size b := by omega
  have cap:=ReverseTypedFrontier.short b
  have cut:=IndependentParentFrontier.cap_le_top (bot t w)
  change IndependentParentEndpoints.cap b ≤ ScaledOuterTrajectories.top b at cut
  have enough : W b ≤ ExactEvenGatePrice.rate*d := by
    have top : W b≤2097152000*b:=capW t w
    have numeral:=Nat.mul_le_mul_right d (by decide +kernel : 2097152000 ≤ ExactEvenGatePrice.rate)
    omega
  have raw:=EveryHeightThreeCut.old (b:=b) (p:=p) early enough (by change d<_;omega)
  have phase:=AllDyadicPhysicalGates.phase p early
  change d%3456=2026 at phase
  have named:=MixedCurrentStrict.remaining (IndependentTypedFrontier.keep b d raw (by omega)) (by omega)
  have off : HeightTwoLargeFrontier.previous b=false:=previous_off hu hit
  refine ⟨d,?_,phase⟩
  change d∈BoundedRepresentativePurchase.guarded HeightTwoLargeFrontier.previous
    MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size b
  simp only [BoundedRepresentativePurchase.guarded,off,Bool.false_eq_true,ite_false]
  exact mem_filter.mpr ⟨named,room⟩

theorem removed {t w : ℕ} (hu : 1+9*w ≤ limit (HeightTwoPopulationGrid.grade t)) (hit : HeightTwoLargeBook.accepted (address t w)=true) :
    Deleted (source t w) := by
  obtain ⟨d,mem,_⟩:=witness hu hit
  refine ⟨?_,⟨d,mem⟩⟩
  rw [show source t w=HeightTwoLiteralPrice.parent (address t w) from HeightTwoPopulationGrid.position t w]
  exact HeightTwoLargeFrontier.empty hit

#print axioms exact_off
#print axioms previous_off
#print axioms witness
#print axioms removed
end CollatzConjecture.HeightTwoPopulationMenus
