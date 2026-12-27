import Collatz.Community.Ledger.AdjacentEighteen
import Collatz.Community.Ledger.MersenneActualHelper
import Collatz.Community.Ledger.MixedForwardWall
import Collatz.Community.Ledger.IndependentTypedFrontier
namespace CollatzConjecture.MersenneNamedReceipt
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open MixedNamedEvenHelper (a B c)
open IndependentParentFrontier (Menu Q Refines)
open private progression named_price from Collatz.Community.Ledger.EightGateOuterPurchase
open private not_old not_smaller from Collatz.Community.Ledger.ScaledPersistentGates
set_option maxRecDepth 40000
set_option maxHeartbeats 1600000

theorem purchase {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (s : ℕ)
    (hit : s%32768∈AdjacentEighteen.book) (below : TriplingAgreementBelowWith W P (B (9*s))) :
    Q P (c (9*s)) := (MersenneAdjacentPrice.source inv s below).mpr (AdjacentEighteen.reduced inv s hit)

def test (b d : ℕ) : Prop :=
  let s:=((b+12).log2-770)/54
  b=B (9*s) ∧ d=c (9*s) ∧ AdjacentPhaseTree.passes AdjacentEighteen.chart s=true

instance (b d : ℕ) : Decidable (test b d) := by unfold test;infer_instance

def menu (F : Menu) (b : ℕ) := (F b).filter fun d=>¬test b d

theorem paid {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {b d : ℕ}
    (below : TriplingAgreementBelowWith W P b) (hit : test b d) : Q P d := by
  let s:=((b+12).log2-770)/54
  obtain ⟨hb,hd,yes⟩:=hit
  change b=B (9*s) at hb
  change d=c (9*s) at hd
  rw [hd];rw [hb] at below
  exact (MersenneAdjacentPrice.source inv s below).mpr (AdjacentPhaseTree.closes inv _ s 0 1 s
    AdjacentEighteen.verified (by omega) (by decide) yes)

theorem receipts (F : Menu) : Refines F (menu F) :=
  by
    apply IndependentParentFrontier.filter_paid F test
    intro P inv b below d hit
    exact paid inv below hit

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b →
      ∀ d∈IndependentRootGuard.guarded ExactEvenGateCriterion.accepts (menu SingleBottomPrice.frontier) b,Q P d) :=
  IndependentRootGuard.exact_criterion (IndependentParentFrontier.trans IndependentTypedFrontier.receipts
    (receipts _)) inv

theorem survives (u : ℕ) (late : 20≤u) :
    let j:=7+11*u
    c j∈IndependentTypedFrontier.guarded (B j) := by
  let j:=7+11*u
  dsimp only
  change c j∈IndependentRootGuard.guarded ExactEvenGateCriterion.accepts SingleBottomPrice.frontier (B j)
  have sh:=MixedForwardWall.shape u
  change CommonRankMixedCentre.B u=B j at sh
  have no:=MixedForwardWall.rejected u late
  obtain ⟨bot,_,lim⟩:=MixedForwardWall.bounds u
  rw [sh] at no bot lim
  simp only [IndependentRootGuard.guarded,no,Bool.false_eq_true,ite_false]
  let x:=2^(a j)
  have big : 65536≤x := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16 ≤ a j by unfold a;omega)
  have cb : c j=72*x-854 := rfl
  have bb : B j=x-12 := rfl
  have short : c j<196609*IndependentParentEndpoints.cap (B j) := by omega
  have top:=IndependentParentFrontier.cap_le_top bot
  have phase:=progression j
  have expensive : 5120*W (B j)<W (c j) := by
    rw [MixedPhysicalMember.price,named_price]
    have rate : 5120*81000 < ExactEvenGatePrice.rate := by decide +kernel
    have more:=Nat.mul_lt_mul_of_pos_right rate (show 0<c j by omega)
    omega
  have old : c j∈ScaledResidualRecursion.frontier (B j) := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (by omega),by omega,by omega,not_old j⟩,not_smaller j⟩
  have first : c j∈EightGateOuterPurchase.frontier (B j) := mem_filter.mpr ⟨old,by rintro ⟨_,bad⟩;omega⟩
  have second : c j∈DeepTypedPurchase.frontier (B j) := mem_filter.mpr ⟨first,by
    rintro ⟨_,bad⟩;unfold DeepTypedWords.gain at bad;split at bad <;> omega⟩
  have third : c j∈ThirdTypedPurchase.frontier (B j) := mem_filter.mpr ⟨second,by
    rintro ⟨_,bad⟩;unfold ThirdTypedWords.gain at bad;split at bad <;> omega⟩
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨third,?_⟩,short⟩
  rintro ⟨_,_,bad⟩
  rw [MixedPhysicalMember.price] at bad
  unfold OneBottomTransport.G at bad
  omega

theorem strict (u : ℕ) :
    let s:=112+352*u
    let b:=B (9*s)
    let d:=c (9*s)
    d∈IndependentTypedFrontier.guarded b ∧
      d∉IndependentRootGuard.guarded ExactEvenGateCriterion.accepts (menu SingleBottomPrice.frontier) b := by
  let s:=112+352*u
  change c (9*s)∈IndependentTypedFrontier.guarded (B (9*s)) ∧ _
  have split : 9*s=7+11*(91+288*u) := by unfold s;omega
  constructor
  · rw [split];exact survives _ (by omega)
  intro mem
  have remain:=(IndependentParentFrontier.subset _ _)
    ((IndependentRootGuard.subset _ _ _) mem)
  apply (mem_filter.mp remain).2
  have large:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 4 ≤ a (9*s) by unfold a;omega)
  have eqn : B (9*s)+12=2^(a (9*s)) := by unfold B;omega
  change test (B (9*s)) (c (9*s))
  unfold test
  simp only [eqn,Nat.log2_two_pow,show (a (9*s)-770)/54=s by unfold a;omega]
  refine ⟨True.intro,True.intro,?_⟩
  have small : s%32=16 := by unfold s;omega
  -- This residue is already a hit after five binary decisions.
  unfold AdjacentEighteen.chart
  simp only [AdjacentPhaseTree.passes,
    ite_eq_left (show s%2=0 by omega),ite_eq_left (show s/2%2=0 by omega),
    ite_eq_left (show s/2/2%2=0 by omega),ite_eq_left (show s/2/2/2%2=0 by omega),
    ite_eq_right (show s/2/2/2/2%2≠0 by omega)]
  rfl

#print axioms purchase
#print axioms receipts
#print axioms criterion
#print axioms survives
#print axioms strict
end CollatzConjecture.MersenneNamedReceipt
