import Collatz.Community.Ledger.CommonPredecessorWallet
import Collatz.Community.Ledger.PredecessorMixedPhase
import Collatz.Community.Ledger.ReverseTypedFrontier
namespace CollatzConjecture.MixedPredecessorGuard
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open MixedNamedEvenHelper (a B)
open IndependentParentFrontier (Q)
open ReverseTypedFrontier (witness)
set_option maxHeartbeats 2400000

private theorem bot (t : ℕ) : Bottom (B t) := by
  left
  have h:=MixedPhysicalMember.chart t
  unfold HeightThreeNormalForm.source at h;omega

/-- At these callers the existing exact forward root guard has no receipt:
all lower prices stay above the original wallet and ordinary contact fails. -/
theorem old_false {t : ℕ} (phase : t%11=7) : ExactEvenGateCriterion.accepts (B t)=false := by
  let s:=t/11
  have ae : a t=CommonRankMixedCentre.a s := by unfold a CommonRankMixedCentre.a;dsimp [s];omega
  have be : B t=CommonRankMixedCentre.B s := by unfold B CommonRankMixedCentre.B;rw [ae]
  have big := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤a t by unfold a;omega)
  have huge : 64<B t := by unfold B;omega
  have stuck (j : ℕ) (lim : j ≤ max 768 (B t).log2) :
      B t ≤ 32*shortcutStep^[j] (B t) ∧ shortcutStep^[j] (B t) ≠ shortcutStep^[j] (9*B t-1) := by
    have L:=ReverseParentMinimum.limit t
    change max 768 (B t).log2<a t at L
    rw [be]
    exact CommonRankMixedCentre.stubborn s j (by omega)
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases (ExactEvenGateCriterion.normal (bot t)).mp yes with con|pair
  · obtain ⟨j,mem,h⟩:=List.any_eq_true.mp con
    have clock:=List.mem_range.mp mem
    change j < max 768 (B t).log2+1 at clock
    obtain ⟨lo,disjoint⟩:=stuck j (by omega)
    rcases of_decide_eq_true h with eq|⟨x,_⟩|⟨x,_⟩
    · exact disjoint eq
    · omega
    · omega
  obtain ⟨j,lim,pos,cheap⟩:=(ExactEvenGateCriterion.arm_iff _ _).mp pair.1
  let x:=shortcutStep^[j] (B t)
  have lower : B t≤32*x := (stuck j lim).1
  have inrange : 10+288*x<196609*x := by change 0<x at pos;omega
  have gate:=((ExactEvenGatePrice.maximum pos).2 x).mp inrange
  change 10+288*x≤ExactEvenGatePrice.last x at gate
  change ExactEvenGatePrice.rate*ExactEvenGatePrice.last x<W (B t) at cheap
  rw [MixedPhysicalMember.price] at cheap
  have floor:=Nat.mul_le_mul_right (ExactEvenGatePrice.last x)
    (by decide +kernel : 81000*32≤ExactEvenGatePrice.rate)
  omega

def root (b : ℕ) := ExactEvenGateCriterion.accepts b || CommonPredecessorWallet.hit b
def frontier := ReverseTypedFrontier.guarded root

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) := by
  apply ReverseTypedFrontier.guarded_criterion inv root
  intro b isBot below yes
  rcases Bool.or_eq_true_iff.mp yes with old|fresh
  · exact ExactEvenGateCriterion.paid inv isBot below old
  exact CommonPredecessorWallet.sound inv isBot below fresh

theorem subset (b : ℕ) : frontier b ⊆ IndependentTypedFrontier.guarded b := by
  by_cases a : ExactEvenGateCriterion.accepts b=true
  · simp [frontier,ReverseTypedFrontier.guarded,BoundedRepresentativePurchase.guarded,root,a]
  by_cases c : CommonPredecessorWallet.hit b=true
  · simp [frontier,ReverseTypedFrontier.guarded,BoundedRepresentativePurchase.guarded,root,c]
  simpa [frontier,ReverseTypedFrontier.guarded,BoundedRepresentativePurchase.guarded,
    root,a,c,ReverseTypedFrontier.frontier,IndependentTypedFrontier.guarded,IndependentRootGuard.guarded,
    IndependentTypedFrontier.frontier] using ReverseTypedFrontier.subset b

theorem before {t : ℕ} (p : t%11=7) : witness t∈IndependentTypedFrontier.guarded (B t) := by
  simpa [IndependentTypedFrontier.guarded,IndependentRootGuard.guarded,old_false p,
    IndependentTypedFrontier.frontier] using ReverseTypedFrontier.old t

/-- The previous direct guard fails but the shorter positive word removes an
actual original callback. This holds, in particular, for t=5837+8019i. -/
theorem strict_short {w : ReverseParentWords.Word} (mem : w∈ReverseParentWords.words)
    {t : ℕ} (phase : t%729=w.phase) (p : t%11=7) : frontier (B t) ⊂ IndependentTypedFrontier.guarded (B t) := by
  apply (Finset.ssubset_iff_of_subset (subset _)).mpr
  refine ⟨_,before p,?_⟩
  by_cases yes : root (B t)=true
  · simp [frontier,ReverseTypedFrontier.guarded,BoundedRepresentativePurchase.guarded,yes]
  simpa [frontier,ReverseTypedFrontier.guarded,BoundedRepresentativePurchase.guarded,yes,ReverseTypedFrontier.frontier]
    using ReverseTypedFrontier.excluded mem phase

theorem primary_strict (i : ℕ) :
    frontier (B (5837+8019*i)) ⊂ IndependentTypedFrontier.guarded (B (5837+8019*i)) := by
  apply strict_short (w:=⟨5,130268,16063,16,1⟩) (by decide +kernel)
  · change (5837+8019*i)%729=5;omega
  · omega

/-- The ternary pair pays the entire original root despite an old live
callback, with t ranging over an infinite explicit arithmetic progression. -/
theorem full (i : ℕ) :
    let t:=PredecessorMixedPhase.index i
    frontier (B t)=∅ ∧ witness t∈IndependentTypedFrontier.guarded (B t) := by
  dsimp only
  have new : CommonPredecessorWallet.hit (B (PredecessorMixedPhase.index i))=true :=
    decide_eq_true (PredecessorMixedPhase.divides i)
  exact ⟨by simp [frontier,ReverseTypedFrontier.guarded,BoundedRepresentativePurchase.guarded,root,new],
    before (PredecessorMixedPhase.phase i)⟩

#print axioms old_false
#print axioms criterion
#print axioms primary_strict
#print axioms full
end CollatzConjecture.MixedPredecessorGuard
