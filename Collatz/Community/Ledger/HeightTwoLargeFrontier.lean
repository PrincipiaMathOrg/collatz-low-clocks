import Collatz.Community.Ledger.HeightTwoLargePurchase
import Collatz.Community.Ledger.HeightTwoLargeWall
import Collatz.Community.Ledger.OriginalZeroFrontier
import Collatz.Community.Ledger.OriginalTwoRowLanded

namespace CollatzConjecture.HeightTwoLargeFrontier
open Function Finset TriplingNineStackedThree EvenCoverActualParent HeightTwoLargeWall
open IndependentParentFrontier (Q)
open private cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow
set_option maxHeartbeats 2800000

def previous (b : ℕ) := OriginalZeroFrontier.root b || OriginalTwoRowDonation.covered b
def old := BoundedRepresentativePurchase.guarded previous MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size
def root (b : ℕ) := previous b || HeightTwoLargePurchase.covered b
def frontier := BoundedRepresentativePurchase.guarded root MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size

private theorem bot (t : ℕ) : Bottom (source t) := by
  have phase:=(residues t).1
  exact Or.inr (Or.inr (by omega))

private theorem capW (t : ℕ) : W (source t)≤2097152000*source t := by
  have h:=cap_rank 1 (source t) (by decide)
  simpa only [Nat.mul_one,ThreeOriginalPrices.rank_bottom _ (bot t)] using h

theorem old_exact (t : ℕ) : ExactEvenGateCriterion.accepts (source t)=false := by
  let b:=source t
  have huge : 34359738368 < b := by
    have pow:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 40 ≤ exponent t by unfold exponent;omega)
    have eq:=shape t
    change 34359738368 < source t;omega
  have h (j : ℕ) (lim : j ≤ max 768 b.log2) :
      2 < shortcutStep^[j] b ∧ b≤78*shortcutStep^[j] b ∧
        shortcutStep^[j] b≠shortcutStep^[j] (9*b-1) := by
    have horizon:=HeightTwoLargeWall.horizon t
    change max 768 b.log2 < exponent t at horizon
    have floor:=HeightTwoLargeWall.bound t j (by omega)
    change b≤78*shortcutStep^[j] b at floor
    exact ⟨by omega,floor,HeightTwoLargeWall.apart t j (by omega)⟩
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases (ExactEvenGateCriterion.normal (bot t)).mp yes with con|pair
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
  change b≤78*x at lb
  change 0 < x at px
  change ExactEvenGatePrice.rate*ExactEvenGatePrice.last x < W b at cheap
  have gate:=((ExactEvenGatePrice.maximum px).2 x).mp (by omega)
  have rate:=Nat.mul_le_mul_right (ExactEvenGatePrice.last x)
    (by decide +kernel : 2097152000*78 ≤ ExactEvenGatePrice.rate)
  have wall : W b≤2097152000*b := capW t
  omega

theorem previous_false (t : ℕ) : previous (source t)=false := by
  let b:=source t
  obtain ⟨phase,other314,other303,anch⟩:=residues t
  have power:=not_mixed t (b+12).log2
  have first : OriginalPaidCallers.bought b=false := by
    unfold OriginalPaidCallers.bought;apply decide_eq_false;intro ok;exact power ok.1
  have second : MixedAllElevenPurchase.covered b=false := by
    unfold MixedAllElevenPurchase.covered;apply decide_eq_false;intro ok;exact power ok.1
  have third : OriginalSinglePurchase.covers b=false := by
    unfold OriginalSinglePurchase.covers;apply decide_eq_false;intro ok;exact power ok.1
  have fourth : OriginalZeroFrontier.covers b=false := by
    unfold OriginalZeroFrontier.covers;apply decide_eq_false;intro ok;exact power ok.1
  have anchors : CommonPredecessorWallet.hit b=false := decide_eq_false anch
  have two : OriginalTwoRowDonation.covered b=false := by
    apply decide_eq_false
    change b%589824≠128971 at other303
    change b%147456=65458 at other314
    omega
  have six : TernaryDonorGuard.covered b=false := by
    apply Bool.eq_false_iff.mpr;intro yes
    obtain ⟨s,mem,h⟩:=List.any_eq_true.mp yes
    have rem : b%s.span=s.base := of_decide_eq_true h
    have eq : b=TernaryDonorWords.source s (b/s.span) := by
      unfold TernaryDonorWords.source;rw [←rem];exact (Nat.mod_add_div ..).symm
    have row:=(TernaryDonorWords.prices mem (b/s.span)).2.2.1
    rw [←eq] at row
    change b%10368=10162 at phase
    omega
  have exactFalse : ExactEvenGateCriterion.accepts b=false:=old_exact t
  change previous b=false
  simp [previous,OriginalZeroFrontier.root,MixedCurrentParentUnion.root,TernaryDonorGuard.root,
    MixedPredecessorGuard.root,exactFalse,anchors,six,two,first,second,third,fourth]

/-- The entire 554-residue book avoids the old ternary predecessor,
already at the much smaller modulus 3^7. -/
theorem all_avoid_anchor {q : ℕ} (yes : HeightTwoLargeBook.accepted q=true) :
    ¬2187 ∣ 32*HeightTwoLiteralPrice.parent q-5 := by
  have cell : ∀ r : Fin 2187, HeightTwoLargeBook.accepted r.val=true →
      ¬2187 ∣ 32*(946+1152*r.val)-5 := by decide +kernel
  have hit : HeightTwoLargeBook.accepted (q%2187)=true :=
    (HeightTwoLargeBook.periodic q).trans yes
  have lost:=cell ⟨q%2187,Nat.mod_lt _ (by decide)⟩ hit
  change ¬2187 ∣ 32*(946+1152*(q%2187))-5 at lost
  unfold HeightTwoLiteralPrice.parent
  omega

theorem hits (t : ℕ) : HeightTwoLargePurchase.covered (source t)=true := by
  have rem:=(residues t).1
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (by omega),?_⟩
  apply List.any_eq_true.mpr
  refine ⟨HeightTwoLargeBook.primary,HeightTwoLargeBook.primary_mem,decide_eq_true ?_⟩
  change (source t/1152)%9=8
  omega

theorem old_gate (t : ℕ) :
    witness t∈old (source t) := by
  let b:=source t
  let w:=witness t
  have p : 769 ≤ exponent t-10 := by unfold exponent;omega
  obtain ⟨wide,short⟩:=geometry t
  change b≤8*w at wide
  change w<196609*ReverseTypedFrontier.size b at short
  have enough : W b ≤ ExactEvenGatePrice.rate*w := by
    have budget : W b≤2097152000*b:=capW t
    have num:=Nat.mul_le_mul_right w (by decide +kernel : 2097152000*8 ≤ ExactEvenGatePrice.rate)
    omega
  have h:=IndependentParentFrontier.cap_le_top (bot t)
  have best:=ReverseTypedFrontier.short b
  have room : w<196609*ScaledOuterTrajectories.top b := by
    change IndependentParentEndpoints.cap b ≤ ScaledOuterTrajectories.top b at h
    omega
  have raw:=EveryHeightThreeCut.old (b:=b) (p:=exponent t-10) p enough room
  have phase:=AllDyadicPhysicalGates.phase (exponent t-10) p
  change w%3456=2026 at phase
  have receipt:=IndependentTypedFrontier.keep b w raw (by omega)
  have named:=MixedCurrentStrict.remaining receipt (by omega)
  change w∈BoundedRepresentativePurchase.guarded previous MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size b
  have off : previous b=false:=previous_false t
  simp only [BoundedRepresentativePurchase.guarded,off,Bool.false_eq_true,ite_false]
  exact mem_filter.mpr ⟨named,short⟩

theorem previous_pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ}
    (bot : Bottom b) (below : TriplingAgreementBelowWith W P b) (h : previous b=true) : Q P b := by
  rcases Bool.or_eq_true_iff.mp h with earlier|two
  · rcases Bool.or_eq_true_iff.mp earlier with main|late
    · exact MixedCurrentParentUnion.pay inv bot below main
    rcases Bool.or_eq_true_iff.mp late with single|zero
    · exact OriginalSinglePurchase.pay inv single below
    exact OriginalZeroFrontier.pay inv zero below
  exact OriginalTwoRowDonation.of_hit inv below two

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ}
    (bot : Bottom b) (below : TriplingAgreementBelowWith W P b) (h : root b=true) : Q P b := by
  rcases Bool.or_eq_true_iff.mp h with prev|new
  · exact previous_pay inv bot below prev
  exact HeightTwoLargePurchase.of_hit inv below new

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0 < n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) :=
  BoundedRepresentativePurchase.criterion MixedCurrentParentUnion.receipts (fun b _=>ReverseTypedFrontier.short b)
    ReverseTypedFrontier.supports inv root (fun _ h below yes=>pay inv h below yes)

theorem empty {q : ℕ} (ok : HeightTwoLargeBook.accepted q=true) : frontier (HeightTwoLiteralPrice.parent q)=∅ := by
  have yes : HeightTwoLargePurchase.covered (HeightTwoLiteralPrice.parent q)=true :=
    (HeightTwoLargePurchase.covered_parent q).trans ok
  simp [frontier,BoundedRepresentativePurchase.guarded,root,yes]

theorem gain (t : ℕ) : frontier (source t)=∅ ∧ witness t∈old (source t) := by
  refine ⟨?_,old_gate t⟩
  simp [frontier,BoundedRepresentativePurchase.guarded,root,hits]

theorem extend {F : IndependentParentFrontier.Menu} (funded : IndependentParentFrontier.Refines
    ScaledResidualRecursion.frontier F) {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (additional : ℕ→Bool) (paid : ∀ b,Bottom b → TriplingAgreementBelowWith W P b → additional b=true → Q P b) :
    (∀ n : ℕ,0 < n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b →
      ∀ d∈BoundedRepresentativePurchase.guarded (fun x=>additional x || root x) F ReverseTypedFrontier.size b,Q P d) := by
  apply BoundedRepresentativePurchase.criterion funded (fun b _=>ReverseTypedFrontier.short b)
    ReverseTypedFrontier.supports inv
  intro b bot below h
  rcases Bool.or_eq_true_iff.mp h with extra|current
  · exact paid b bot below extra
  exact pay inv bot below current

#print axioms previous_false
#print axioms all_avoid_anchor
#print axioms old_gate
#print axioms criterion
#print axioms gain
#print axioms extend
end CollatzConjecture.HeightTwoLargeFrontier
