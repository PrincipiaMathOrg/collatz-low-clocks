import Collatz.Community.Ledger.OriginalTwoRowWall
import Collatz.Community.Ledger.OriginalTwoRowDonation
import Collatz.Community.Ledger.TernaryDonorGuard
namespace CollatzConjecture.OriginalTwoRowGuard
open Function Finset TriplingNineStackedThree EvenCoverActualParent OriginalTwoRowWords
open IndependentParentFrontier (Q)
open private cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow
set_option maxHeartbeats 2400000

private theorem bot (r : Bool) (t : ℕ) : Bottom (value r t) := by
  obtain ⟨i,eq⟩:=(dyadic r t).1
  rw [eq];exact (OriginalTwoRowDonation.actual_rows r i).1

private theorem capW (r : Bool) (t : ℕ) : W (value r t)≤2097152000*value r t := by
  have h:=cap_rank 1 (value r t) (by decide)
  simpa only [Nat.mul_one,ThreeOriginalPrices.rank_bottom _ (bot r t)] using h

theorem old_exact (r : Bool) (t : ℕ) : ExactEvenGateCriterion.accepts (value r t)=false := by
  let b:=value r t
  have huge : 34359738368<b := by
    have pow:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 40≤exponent t by unfold exponent;omega)
    have eq:=OriginalTwoRowWall.shape r t
    have bound : seed r≤11470 := by cases r <;> decide
    change 34359738368<value r t;omega
  have h (j : ℕ) (lim : j ≤ max 768 b.log2) :
      2<shortcutStep^[j] b ∧ b≤11470*shortcutStep^[j] b ∧
        shortcutStep^[j] b≠shortcutStep^[j] (9*b-1) := by
    have horizon:=OriginalTwoRowWall.horizon r t
    change max 768 b.log2<exponent t at horizon
    have floor:=OriginalTwoRowWall.bound (r:=r) (t:=t) (j:=j) (by omega)
    change b ≤ seed r*shortcutStep^[j] b at floor
    have upper:=floor.trans (Nat.mul_le_mul_right _ (by cases r <;> decide : seed r≤11470))
    exact ⟨by omega,upper,OriginalTwoRowWall.apart r t j (by omega)⟩
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases (ExactEvenGateCriterion.normal (bot r t)).mp yes with con|pair
  · obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp con
    have lim:=List.mem_range.mp mem
    change j < max 768 b.log2+1 at lim
    obtain ⟨big,_,ne⟩:=h j (by omega)
    rcases of_decide_eq_true ok with same|⟨one,_⟩|⟨two,_⟩
    · exact ne same
    · change shortcutStep^[j] b=1 at one;omega
    · change shortcutStep^[j] b=2 at two;omega
  obtain ⟨j,lim,px,cheap⟩:=(ExactEvenGateCriterion.arm_iff _ _).mp pair.1
  let x:=shortcutStep^[j] b
  obtain ⟨big,lb,_⟩:=h j lim
  change b≤11470*x at lb
  change 0<x at px
  change ExactEvenGatePrice.rate*ExactEvenGatePrice.last x<W b at cheap
  have gate:=((ExactEvenGatePrice.maximum px).2 x).mp (by omega)
  have rate:=Nat.mul_le_mul_right (ExactEvenGatePrice.last x)
    (by decide +kernel : 2097152000*11470≤ExactEvenGatePrice.rate)
  have wall : W b≤2097152000*b := capW r t
  omega

theorem previous_root (r : Bool) (t : ℕ) : TernaryDonorGuard.root (value r t)=false := by
  have ter : CommonPredecessorWallet.hit (value r t)=false := decide_eq_false (dyadic r t).2
  have strip : TernaryDonorGuard.covered (value r t)=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨s,mem,eq⟩:=List.any_eq_true.mp yes
    let b:=value r t
    have mod : b%s.span=s.base := of_decide_eq_true eq
    have form : b=TernaryDonorWords.source s (b/s.span) := by
      unfold TernaryDonorWords.source;rw [←mod];exact (Nat.mod_add_div ..).symm
    have target:=(TernaryDonorWords.prices mem (b/s.span)).2.2.1
    rw [←form] at target
    obtain ⟨i,hit⟩:=(dyadic r t).1
    change value r t%288=244 at target
    rw [hit] at target
    cases r <;> simp only [source,base,span,Bool.false_eq_true,ite_false,ite_true] at target <;> omega
  simp [TernaryDonorGuard.root,MixedPredecessorGuard.root,old_exact r t,ter,strip]

theorem old_gate (r : Bool) (t : ℕ) :
    OriginalTwoRowWall.witness t∈TernaryDonorGuard.frontier (value r t) := by
  let b:=value r t
  let w:=OriginalTwoRowWall.witness t
  have p : 769≤exponent t-10 := by unfold exponent;omega
  obtain ⟨wide,short⟩:=OriginalTwoRowWall.geometry r t
  change b≤8*w at wide
  change w<196609*ReverseTypedFrontier.size b at short
  have enough : W b≤ExactEvenGatePrice.rate*w := by
    have budget : W b≤2097152000*b:=capW r t
    have num:=Nat.mul_le_mul_right w (by decide +kernel : 2097152000*8≤ExactEvenGatePrice.rate)
    omega
  have h:=IndependentParentFrontier.cap_le_top (bot r t)
  have best:=ReverseTypedFrontier.short b
  have room : w<196609*ScaledOuterTrajectories.top b := by
    change IndependentParentEndpoints.cap b≤ScaledOuterTrajectories.top b at h
    omega
  have raw:=EveryHeightThreeCut.old (b:=b) (p:=exponent t-10) p enough room
  have phase:=AllDyadicPhysicalGates.phase (exponent t-10) p
  change w%3456=2026 at phase
  have receipt:=IndependentTypedFrontier.keep b w raw (by omega)
  have member : w∈BoundedRepresentativePurchase.cut SingleBottomPrice.frontier ReverseTypedFrontier.size b :=
    mem_filter.mpr ⟨receipt,short⟩
  change w∈TernaryDonorGuard.frontier b
  have off : TernaryDonorGuard.root b=false:=previous_root r t
  simpa only [TernaryDonorGuard.frontier,ReverseTypedFrontier.guarded,BoundedRepresentativePurchase.guarded,
    off,Bool.false_eq_true,ite_false] using member

def root (b : ℕ) := TernaryDonorGuard.root b || OriginalTwoRowDonation.covered b
def frontier := ReverseTypedFrontier.guarded root

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) := by
  apply ReverseTypedFrontier.guarded_criterion inv root
  intro b bot below yes
  rcases Bool.or_eq_true_iff.mp yes with prev|row
  · rcases Bool.or_eq_true_iff.mp prev with prev|donor
    · rcases Bool.or_eq_true_iff.mp prev with gate|ter
      · exact ExactEvenGateCriterion.paid inv bot below gate
      exact CommonPredecessorWallet.sound inv bot below ter
    exact TernaryDonorGuard.pay inv below donor
  exact OriginalTwoRowDonation.of_hit inv below row

theorem empty (r : Bool) (i : ℕ) : frontier (source r i)=∅ := by
  simp [frontier,ReverseTypedFrontier.guarded,BoundedRepresentativePurchase.guarded,root,OriginalTwoRowDonation.on_strip]

theorem gain (r : Bool) (t : ℕ) : frontier (value r t)=∅ ∧
    OriginalTwoRowWall.witness t∈TernaryDonorGuard.frontier (value r t) := by
  obtain ⟨i,e⟩:=(dyadic r t).1
  refine ⟨?_,old_gate r t⟩
  rw [e];exact empty r i

/-- Attach the two whole-row receipts to any current original callbacks
and previous funded direct guard. -/
def combined (F : IndependentParentFrontier.Menu) (prior : ℕ→Bool) :=
  BoundedRepresentativePurchase.guarded (fun b=>prior b || OriginalTwoRowDonation.covered b) F ReverseTypedFrontier.size

theorem combined_criterion {F : IndependentParentFrontier.Menu}
    (receipts : IndependentParentFrontier.Refines ScaledResidualRecursion.frontier F)
    {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (prior : ℕ→Bool)
    (old : ∀ b,Bottom b → TriplingAgreementBelowWith W P b → prior b=true → Q P b) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈combined F prior b,Q P d) := by
  apply BoundedRepresentativePurchase.criterion receipts (fun b _=>ReverseTypedFrontier.short b)
    ReverseTypedFrontier.supports inv
  intro b bot below yes
  rcases Bool.or_eq_true_iff.mp yes with prev|row
  · exact old b bot below prev
  exact OriginalTwoRowDonation.of_hit inv below row

theorem combined_empty (F : IndependentParentFrontier.Menu) (prior : ℕ→Bool) (r : Bool) (i : ℕ) :
    combined F prior (source r i)=∅ := by
  simp [combined,BoundedRepresentativePurchase.guarded,OriginalTwoRowDonation.on_strip]

#print axioms combined_criterion
#print axioms old_exact
#print axioms old_gate
#print axioms criterion
#print axioms gain
end CollatzConjecture.OriginalTwoRowGuard
