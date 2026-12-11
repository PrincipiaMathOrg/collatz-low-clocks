import Collatz.Community.Ledger.OriginalTwoRowGuard
import Collatz.Community.Ledger.MixedCurrentStrict
import Collatz.Community.Ledger.OriginalSinglePurchase
namespace CollatzConjecture.OriginalTwoRowLanded
open Finset TriplingNineStackedThree EvenCoverActualParent OriginalTwoRowWords
open IndependentParentFrontier (Q)
set_option maxHeartbeats 2000000

def prior (b : ℕ) := MixedCurrentParentUnion.root b || OriginalSinglePurchase.covers b
def frontier := OriginalTwoRowGuard.combined MixedCurrentParentUnion.callbacks prior

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) := by
  apply OriginalTwoRowGuard.combined_criterion MixedCurrentParentUnion.receipts inv
  intro b bot below h
  rcases Bool.or_eq_true_iff.mp h with old|more
  · exact MixedCurrentParentUnion.pay inv bot below old
  exact OriginalSinglePurchase.pay inv more below

theorem prior_false (r : Bool) (t : ℕ) : prior (value r t)=false := by
  let b:=value r t
  have miss := not_mixed r t (b+12).log2
  have one : OriginalPaidCallers.bought b=false := by
    unfold OriginalPaidCallers.bought
    apply decide_eq_false;intro h;exact miss h.1
  have two : MixedAllElevenPurchase.covered b=false := by
    unfold MixedAllElevenPurchase.covered
    apply decide_eq_false;intro h;exact miss h.1
  have four : OriginalSinglePurchase.covers b=false := by
    unfold OriginalSinglePurchase.covers
    apply decide_eq_false;intro h;exact miss h.1
  change prior b=false
  have old : TernaryDonorGuard.root b=false:=OriginalTwoRowGuard.previous_root r t
  simp [prior,MixedCurrentParentUnion.root,old,one,two,four]

theorem gain (r : Bool) (t : ℕ) : frontier (value r t)=∅ ∧
    OriginalTwoRowWall.witness t∈BoundedRepresentativePurchase.guarded prior
      MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size (value r t) := by
  obtain ⟨i,e⟩:=(dyadic r t).1
  constructor
  · rw [e];exact OriginalTwoRowGuard.combined_empty _ _ _ _
  have old:=OriginalTwoRowGuard.old_gate r t
  have disabled:=OriginalTwoRowGuard.previous_root r t
  change OriginalTwoRowWall.witness t∈BoundedRepresentativePurchase.guarded TernaryDonorGuard.root
    SingleBottomPrice.frontier ReverseTypedFrontier.size (value r t) at old
  simp only [BoundedRepresentativePurchase.guarded,disabled,Bool.false_eq_true,ite_false] at old
  obtain ⟨raw,short⟩:=mem_filter.mp old
  have clock : 769 ≤ exponent t-10 := by unfold exponent;omega
  have fee:=AllDyadicPhysicalGates.phase (exponent t-10) clock
  change OriginalTwoRowWall.witness t%3456=2026 at fee
  simp only [BoundedRepresentativePurchase.guarded,prior_false,Bool.false_eq_true,ite_false]
  exact mem_filter.mpr ⟨MixedCurrentStrict.remaining raw (by omega),short⟩

/-- Keep any further direct purchase; the single- and multi-donor
original mixed guards all test an exact binary power at the outer root. -/
def withExtra (extra : ℕ→Bool) := OriginalTwoRowGuard.combined MixedCurrentParentUnion.callbacks
  (fun b=>MixedCurrentParentUnion.root b || (OriginalSinglePurchase.covers b || extra b))

theorem extend {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ→Bool)
    (pay : ∀ b,Bottom b → TriplingAgreementBelowWith W P b → extra b=true → Q P b) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈withExtra extra b,Q P d) := by
  apply OriginalTwoRowGuard.combined_criterion MixedCurrentParentUnion.receipts inv
  intro b bot below yes
  rcases Bool.or_eq_true_iff.mp yes with old|more
  · exact MixedCurrentParentUnion.pay inv bot below old
  rcases Bool.or_eq_true_iff.mp more with single|fresh
  · exact OriginalSinglePurchase.pay inv single below
  exact pay b bot below fresh

theorem extra_gain (extra : ℕ→Bool) (power : ∀ b,extra b=true → ∃ e,b+12=2^e) (r : Bool) (t : ℕ) :
    withExtra extra (value r t)=∅ ∧ OriginalTwoRowWall.witness t∈BoundedRepresentativePurchase.guarded
      (fun b=>MixedCurrentParentUnion.root b || (OriginalSinglePurchase.covers b || extra b))
      MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size (value r t) := by
  have off : extra (value r t)=false := by
    apply Bool.eq_false_iff.mpr;intro yes
    obtain ⟨e,b⟩:=power _ yes
    exact not_mixed r t e b
  obtain ⟨i,e⟩:=(dyadic r t).1
  constructor
  · rw [e];exact OriginalTwoRowGuard.combined_empty _ _ _ _
  have was:=(gain r t).2
  have prev:=prior_false r t
  have combinedOff : (MixedCurrentParentUnion.root (value r t) ||
      (OriginalSinglePurchase.covers (value r t) || extra (value r t)))=false := by
    rw [off,Bool.or_false];exact prev
  unfold BoundedRepresentativePurchase.guarded at was ⊢
  rw [if_neg (by simp [prev])] at was
  rw [if_neg (by simp [combinedOff])]
  exact was

#print axioms extend
#print axioms extra_gain
#print axioms criterion
#print axioms prior_false
#print axioms gain
end CollatzConjecture.OriginalTwoRowLanded
