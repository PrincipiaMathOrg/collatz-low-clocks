import Collatz.Community.Ledger.FundedParentCosts
import Collatz.Community.Ledger.FourthCofinalReverse
import Collatz.Community.Ledger.HeightTwoLargeFrontier

namespace CollatzConjecture.FundedFullFrontier
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open FourthCofinalGeometry (gate q)
open FundedParentGeometry (outer)
open IndependentParentFrontier (Q)
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000

theorem old_exact (t : ℕ) : ExactEvenGateCriterion.accepts (outer t)=false := by
  let b:=outer t
  obtain ⟨bot,fee,_,_,_⟩:=FundedParentCosts.costs t
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases (ExactEvenGateCriterion.normal bot).mp yes with con|pair
  · obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp con
    have lim:=List.mem_range.mp mem
    change j < max 768 (outer t).log2+1 at lim
    obtain ⟨big,_,ne⟩:=FundedParentGeometry.inside t j (by omega)
    rcases of_decide_eq_true ok with same|⟨one,_⟩|⟨two,_⟩
    · exact ne same
    · change shortcutStep^[j] (outer t)=1 at one;omega
    · change shortcutStep^[j] (outer t)=2 at two;omega
  obtain ⟨j,lim,px,cheap⟩:=(ExactEvenGateCriterion.arm_iff _ _).mp pair.1
  let x:=shortcutStep^[j] (outer t)
  obtain ⟨_,lb,_⟩:=FundedParentGeometry.inside t j lim
  change outer t+288<128*x at lb
  change 0<x at px
  change ExactEvenGatePrice.rate*ExactEvenGatePrice.last x < W (outer t) at cheap
  have bound:=((ExactEvenGatePrice.maximum px).2 x).mp (by omega)
  have rate:=Nat.mul_le_mul_right (ExactEvenGatePrice.last x)
    (by decide +kernel : 81000*128≤ExactEvenGatePrice.rate)
  omega

private theorem notPower (t k : ℕ) : outer t+12≠2^k := by
  obtain ⟨z,form⟩:=FundedParentGeometry.address t
  cases k with
  | zero=>rw [form];omega
  | succ k=>rw [form,pow_succ];omega

theorem previous_false (t : ℕ) : HeightTwoLargeFrontier.root (outer t)=false := by
  let b:=outer t
  obtain ⟨z,form⟩:=FundedParentGeometry.address t
  change b=2555803+5308416*z at form
  have phase : b%81=10 := by rw [form];omega
  have power:=notPower t (b+12).log2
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
  have exactFalse : ExactEvenGateCriterion.accepts b=false:=old_exact t
  change HeightTwoLargeFrontier.root b=false
  simp [HeightTwoLargeFrontier.root,HeightTwoLargeFrontier.previous,OriginalZeroFrontier.root,
    MixedCurrentParentUnion.root,TernaryDonorGuard.root,MixedPredecessorGuard.root,
    exactFalse,anchors,six,two,first,second,third,fourth,more]

private theorem unlike (t s : ℕ) : outer t≠MixedNamedEvenHelper.B (9*s) := by
  intro eq
  have large:=Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
    (show 4≤MixedNamedEvenHelper.a (9*s) by unfold MixedNamedEvenHelper.a;omega)
  apply notPower t (MixedNamedEvenHelper.a (9*s))
  unfold MixedNamedEvenHelper.B at eq
  omega

def frontier (b : ℕ) := (HeightTwoLargeFrontier.frontier b).filter fun d =>
  ¬(d%3456=298 ∧ W d≤FourthWordBook.gain (d/3456)*W b)

theorem win (t : ℕ) : gate t∈HeightTwoLargeFrontier.frontier (outer t) ∧ gate t∉frontier (outer t) := by
  let b:=outer t
  let d:=gate t
  obtain ⟨initial,removed⟩:=FundedParentCosts.physical t
  have first : ¬MersenneNamedReceipt.test b d := fun h=>unlike t _ h.1
  have second : ¬AdjacentReversePurchase.test b d := fun h=>unlike t _ h.1
  have named : d∈MixedCurrentParentUnion.callbacks b :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨initial,first⟩,second⟩
  obtain ⟨i,lim,eq⟩:=IndependentParentEndpoints.attains b (IndependentParentEndpoints.horizon b)
  have lb:=(FundedParentGeometry.inside t i lim).2.1
  change b+288<128*shortcutStep^[i] b at lb;rw [eq] at lb
  have small : d<b := (FundedParentCosts.costs t).2.2.1
  have lower : IndependentParentEndpoints.least b (IndependentParentEndpoints.horizon b)≤
      ReverseTypedFrontier.size b := le_max_left ..
  have cap : d<196609*ReverseTypedFrontier.size b := by omega
  constructor
  · change d∈BoundedRepresentativePurchase.guarded HeightTwoLargeFrontier.root MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size b
    have off : HeightTwoLargeFrontier.root b=false:=previous_false t
    simp only [BoundedRepresentativePurchase.guarded,off,Bool.false_eq_true,ite_false]
    exact mem_filter.mpr ⟨named,cap⟩
  intro kept
  exact removed (mem_filter.mpr ⟨initial,(mem_filter.mp kept).2⟩)

theorem cofinal (N : ℕ) : ∃ t,N<gate t ∧ N<outer t ∧
    gate t∈HeightTwoLargeFrontier.frontier (outer t) ∧ gate t∉frontier (outer t) := by
  obtain ⟨t,gt,_,_⟩:=FourthCofinalReverse.cofinal N
  exact ⟨t,gt,gt.trans (FundedParentCosts.costs t).2.2.1,win t⟩

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) := by
  constructor
  · intro h b bot outer d mem
    exact (HeightTwoLargeFrontier.criterion inv).mp h b bot outer d (mem_filter.mp mem).1
  intro all
  apply (HeightTwoLargeFrontier.criterion inv).mpr
  intro b bot old d mem
  by_cases paid : d%3456=298 ∧ W d≤FourthWordBook.gain (d/3456)*W b
  · let k:=d/3456
    have shape : d=EightGateMixedRow.source k := by dsimp [k,EightGateMixedRow.source];omega
    have fit : W (EightGateMixedRow.source k)≤FourthWordBook.gain k*W b:=shape ▸ paid.2
    rw [shape];exact FourthWordPurchase.pay inv fit old
  exact all b bot old d (mem_filter.mpr ⟨mem,paid⟩)

#print axioms old_exact
#print axioms previous_false
#print axioms win
#print axioms cofinal
#print axioms criterion
end CollatzConjecture.FundedFullFrontier
