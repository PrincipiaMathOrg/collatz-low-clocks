import Collatz.Community.Ledger.FundedFullFrontier
import Collatz.Community.Ledger.FundedPopulationHorizon
import Collatz.Community.Ledger.FundedPopulationFees
namespace CollatzConjecture.FundedPopulationLedger
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open FundedPopulationStrip (b d)
open FundedPopulationHorizon (good)
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000

/-- A general full-horizon price obstruction on the original row303 tariff. -/
theorem exact_off {b : ℕ} (bot : Bottom b) (fee : W b=81000*b)
    (inside : ∀ j≤ max 768 b.log2,2 < shortcutStep^[j] b ∧
      b+288<128*shortcutStep^[j] b ∧ shortcutStep^[j] b≠shortcutStep^[j] (9*b-1)) :
    ExactEvenGateCriterion.accepts b=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases (ExactEvenGateCriterion.normal bot).mp yes with con|pair
  · obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp con
    have lim:=List.mem_range.mp mem
    change j < max 768 b.log2+1 at lim
    obtain ⟨big,_,ne⟩:=inside j (by omega)
    rcases of_decide_eq_true ok with same|⟨one,_⟩|⟨two,_⟩
    · exact ne same
    · change shortcutStep^[j] b=1 at one;omega
    · change shortcutStep^[j] b=2 at two;omega
  obtain ⟨j,lim,px,cheap⟩:=(ExactEvenGateCriterion.arm_iff _ _).mp pair.1
  let x:=shortcutStep^[j] b
  obtain ⟨_,lb,_⟩:=inside j lim
  change b+288<128*x at lb
  change 0< x at px
  change ExactEvenGatePrice.rate*ExactEvenGatePrice.last x < W b at cheap
  have bound:=((ExactEvenGatePrice.maximum px).2 x).mp (by omega)
  have rate:=Nat.mul_le_mul_right (ExactEvenGatePrice.last x)
    (by decide +kernel : 81000*128≤ ExactEvenGatePrice.rate)
  omega

theorem not_power {b : ℕ} (addr : ∃ z,b=2555803+5308416*z) (k : ℕ) : b+12≠2^k := by
  obtain ⟨z,form⟩:=addr
  cases k with
  | zero=>rw [form];omega
  | succ k=>rw [form,pow_succ];omega

theorem old_root_off {b : ℕ} (addr : ∃ z,b=2555803+5308416*z) (exactFalse : ExactEvenGateCriterion.accepts b=false) :
    HeightTwoLargeFrontier.root b=false := by
  obtain ⟨z,form⟩:=addr
  have phase : b%81=10 := by rw [form];omega
  have power:=not_power ⟨z,form⟩ (b+12).log2
  have first : OriginalPaidCallers.bought b=false := by
    unfold OriginalPaidCallers.bought;apply decide_eq_false;intro ok;exact power ok.1
  have second : MixedAllElevenPurchase.covered b=false := by
    unfold MixedAllElevenPurchase.covered;apply decide_eq_false;intro ok;exact power ok.1
  have third : OriginalSinglePurchase.covers b=false := by
    unfold OriginalSinglePurchase.covers;apply decide_eq_false;intro ok;exact power ok.1
  have fourth : OriginalZeroFrontier.covers b=false := by
    unfold OriginalZeroFrontier.covers;apply decide_eq_false;intro ok;exact power ok.1
  have anchors : CommonPredecessorWallet.hit b=false := by
    apply Bool.eq_false_iff.mpr;intro yes
    have dvd : 3^171 ∣ 32*b-5 := of_decide_eq_true yes
    have off:=Nat.mod_eq_zero_of_dvd ((by decide +kernel : (81:ℕ)∣3^171).trans dvd)
    omega
  have six : TernaryDonorGuard.covered b=false := by
    apply Bool.eq_false_iff.mpr;intro yes
    obtain ⟨w,mem,ok⟩:=List.any_eq_true.mp yes
    have mismatch : TernaryDonorWords.strips.all (fun z=>decide (81∣z.span ∧ z.base%81≠10))=true := by decide +kernel
    obtain ⟨dv,ne⟩:=of_decide_eq_true (List.all_eq_true.mp mismatch w mem)
    apply ne
    have eq : b%w.span=w.base := of_decide_eq_true ok
    rw [←eq,Nat.mod_mod_of_dvd _ dv];exact phase
  have two : OriginalTwoRowDonation.covered b=false := by
    apply decide_eq_false;change ¬(b%589824=128971 ∨ b%147456=119602);rw [form];omega
  have residue : b%1152≠946 := by rw [form];omega
  have more : HeightTwoLargePurchase.covered b=false := by simp [HeightTwoLargePurchase.covered,residue]
  change HeightTwoLargeFrontier.root b=false
  simp [HeightTwoLargeFrontier.root,HeightTwoLargeFrontier.previous,OriginalZeroFrontier.root,
    MixedCurrentParentUnion.root,TernaryDonorGuard.root,MixedPredecessorGuard.root,
    exactFalse,anchors,six,two,first,second,third,fourth,more]

theorem win {m v : ℕ} (np : 0 < m) (member : v∈good m) :
    d m∈HeightTwoLargeFrontier.frontier (b m v) ∧ d m∉FundedFullFrontier.frontier (b m v) := by
  let B:=b m v
  let g:=d m
  obtain ⟨hi,lo,phase,_⟩:=FundedPopulationHorizon.info np member
  have addr : ∃ z,B=2555803+5308416*z := FundedPopulationStrip.address phase
  obtain ⟨bot,fee,small,low,high⟩:=FundedPopulationFees.fees (m:=m) phase lo hi
  have initialAnd:=FundedPopulationFees.physical (b:=B) (t:=28*m) bot small low high
  change g∈SingleBottomPrice.frontier B ∧ g∉FourthWordPurchase.frontier B at initialAnd
  obtain ⟨initial,removed⟩:=initialAnd
  have unlike (s : ℕ) : B≠MixedNamedEvenHelper.B (9*s) := by
    have large:=Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show 4≤ MixedNamedEvenHelper.a (9*s) by unfold MixedNamedEvenHelper.a;omega)
    have no:=not_power addr (MixedNamedEvenHelper.a (9*s))
    unfold MixedNamedEvenHelper.B;omega
  have inside (j : ℕ) (lim : j≤ max 768 B.log2) := FundedPopulationHorizon.inside np member j lim
  have first : ¬MersenneNamedReceipt.test B g := fun h=>unlike _ h.1
  have second : ¬AdjacentReversePurchase.test B g := fun h=>unlike _ h.1
  have named : g∈MixedCurrentParentUnion.callbacks B :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨initial,first⟩,second⟩
  obtain ⟨i,lim,eq⟩:=IndependentParentEndpoints.attains B (IndependentParentEndpoints.horizon B)
  have lb:=(inside i lim).2.1
  change B+288<128*shortcutStep^[i] B at lb;rw [eq] at lb
  have lower : IndependentParentEndpoints.least B (IndependentParentEndpoints.horizon B)≤
      ReverseTypedFrontier.size B := le_max_left ..
  have cap : g<196609*ReverseTypedFrontier.size B := by omega
  constructor
  · change g∈BoundedRepresentativePurchase.guarded HeightTwoLargeFrontier.root MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size B
    have off : HeightTwoLargeFrontier.root B=false:=old_root_off addr (exact_off bot fee inside)
    simp only [BoundedRepresentativePurchase.guarded,off,Bool.false_eq_true,ite_false]
    exact mem_filter.mpr ⟨named,cap⟩
  intro kept
  exact removed (mem_filter.mpr ⟨initial,(mem_filter.mp kept).2⟩)


#print axioms exact_off
#print axioms old_root_off
#print axioms win
end CollatzConjecture.FundedPopulationLedger
