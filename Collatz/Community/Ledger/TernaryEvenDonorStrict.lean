import Collatz.Community.Ledger.TernaryPureOriginalUnion
import Collatz.Community.Ledger.TernaryEvenDonorBook
import Collatz.Community.Ledger.TernaryEvenDonorWall
namespace CollatzConjecture.TernaryEvenDonorStrict
open Function Finset TriplingNineStackedThree EvenCoverActualParent IndependentParentFrontier
open TernaryEvenDonorWall (B idx)
open TernaryReversal33Frontier (frontierOf)
open PureOriginalGuard (covered)
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1200

theorem priorPhase {b : ℕ} (h : TernaryReversal36Frontier.covers b=true) : b%81=10 := by
  have read {w : PositiveReversalCells.Cell} (ok : PositiveReversalCells.good w=true)
      (hit : b%w.parent.2=w.parent.1) : b%81=10 := by
    obtain ⟨_,_,base,step,_⟩:=of_decide_eq_true ok
    rw [←hit,Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero step)] at base;exact base
  rcases Bool.or_eq_true_iff.mp h with earlier|new
  · rcases Bool.or_eq_true_iff.mp earlier with left|right
    · obtain ⟨w,mem,addr⟩:=List.any_eq_true.mp left
      exact read (List.all_eq_true.mp TernaryReversal30Book.checked w mem) (beq_iff_eq.mp addr)
    obtain ⟨w,mem,addr⟩:=List.any_eq_true.mp right
    exact read (List.all_eq_true.mp TernaryReversal33Book.checked w mem) (beq_iff_eq.mp addr)
  have phase:=TernaryReversal36Rescue.phase new;omega

theorem bottom (t : ℕ) : Bottom (B t) ∧ W (B t)=81000*B t := by
  have eq:=TernaryEvenDonorWall.address t
  have ph : B t%1152=667 := by omega
  have bot : Bottom (B t) := Or.inr (Or.inl (by omega))
  exact ⟨bot,MersenneAdjacentPrice.exact_fee (by
    right;refine ⟨by omega,?_,by omega⟩;rintro ⟨k,h⟩;norm_num at h;omega)⟩

theorem old_root_off (t : ℕ) (noAnchor : ¬3^171 ∣ 32*B t-5) : HeightTwoLargeFrontier.root (B t)=false := by
  let b:=B t
  have addr : b%5308416=1965979 := TernaryEvenDonorWall.address _
  let z:=b/5308416
  have e:=Nat.mod_add_div b 5308416
  have form : b=1965979+5308416*z := by unfold z;omega
  have phase : b%81=28 := by omega
  have power : b+12≠2^(b+12).log2 := by
    generalize (b+12).log2=k
    cases k with
    | zero=>simp
    | succ k=>rw [pow_succ];omega
  have exactFalse := FundedPopulationLedger.exact_off (bottom t).1 (bottom t).2 (TernaryEvenDonorWall.inside t)
  change ExactEvenGateCriterion.accepts b=false at exactFalse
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
    exact noAnchor (of_decide_eq_true yes)
  have six : TernaryDonorGuard.covered b=false := by
    apply Bool.eq_false_iff.mpr;intro yes
    obtain ⟨w,mem,ok⟩:=List.any_eq_true.mp yes
    have mismatch : TernaryDonorWords.strips.all (fun z=>decide (81∣z.span ∧ z.base%81≠28))=true := by decide +kernel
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

theorem previous_false (u : ℕ) : HeightTwoLargeFrontier.root (B (idx u))=false := by
  apply old_root_off
  intro dvd
  have off:=Nat.mod_eq_zero_of_dvd ((by decide +kernel : (31381059609:ℕ)∣3^171).trans dvd)
  have pilot:=TernaryEvenDonorWall.seed u
  omega


def root (b : ℕ) := TernaryReversal36Frontier.covers b || (covered b || TernaryEvenDonorBook.covers b)
def frontier := frontierOf root
theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0< n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) :=
  TernaryPureOriginalUnion.extend inv TernaryEvenDonorBook.covers (TernaryEvenDonorBook.pay inv)
theorem extend {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (g : ℕ→Bool)
    (extra : ∀ b,Bottom b → TriplingAgreementBelowWith W P b → g b=true → Q P b) :
    (∀ n : ℕ,0< n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b →
      ∀ d∈frontierOf (fun x=>TernaryReversal36Frontier.covers x ||
        (covered x || (TernaryEvenDonorBook.covers x || g x))) b,Q P d) := by
  apply TernaryPureOriginalUnion.extend inv
  intro b bot below h
  rcases Bool.or_eq_true_iff.mp h with bought|later
  · exact TernaryEvenDonorBook.pay inv b bot below bought
  exact extra b bot below later

theorem outer_off (t : ℕ) : TernaryEvenDonorBook.covers (FundedParentGeometry.outer t)=false := by
  apply Bool.eq_false_iff.mpr;intro h
  have off:=TernaryEvenDonorBook.phase h
  obtain ⟨z,eq⟩:=FundedParentGeometry.address t
  rw [eq] at off;omega
theorem original_menus (t : ℕ) : frontier (FundedParentGeometry.outer t)=
    TernaryPureOriginalUnion.frontier (FundedParentGeometry.outer t) := by
  simp [frontier,root,TernaryPureOriginalUnion.frontier,frontierOf,outer_off]
theorem remaining (u : ℕ) : ∃ w∈frontier (FundedParentGeometry.outer (81*u)),
    FundedParentGeometry.outer (81*u)≤ w ∧ w<2*FundedParentGeometry.outer (81*u)+1430 ∧ w%3456=2026 := by
  rw [original_menus];exact TernaryPureOriginalUnion.remaining u

theorem growth (t : ℕ) : 2^780< B t ∧ t< B t := by
  have old:=TernaryReversal33Strict.growth t
  change 2^780<23698162860765431943225*2^300*2^FundedParentGeometry.height t-101 ∧
    t<23698162860765431943225*2^300*2^FundedParentGeometry.height t-101 at old
  change 2^780<23698162860765431943225*2^300*(2^FundedParentGeometry.height t*61)-101 ∧
    t<23698162860765431943225*2^300*(2^FundedParentGeometry.height t*61)-101
  omega

theorem strict (u : ℕ) : let b:=B (idx u)
    (∃ w∈TernaryPureOriginalUnion.frontier b,b≤ w ∧ w<2*b+1430 ∧ w%3456=2026) ∧ frontier b=∅ := by
  dsimp only
  let b:=B (idx u)
  have addr : b%5308416=1965979 := TernaryEvenDonorWall.address _
  have pay : TernaryEvenDonorBook.covers b=true := List.any_eq_true.mpr
    ⟨TernaryEvenDonorBook.seed,TernaryEvenDonorBook.seed_mem,beq_iff_eq.mpr (TernaryEvenDonorWall.seed u)⟩
  have a : TernaryReversal36Frontier.covers b=false := by
    apply Bool.eq_false_iff.mpr;intro h;have bad:=priorPhase h;omega
  have pureOff : covered b=false := by
    apply Bool.eq_false_iff.mpr;intro h;have bad:=PureOriginalGuard.row _ h;omega
  have eq : TernaryPureOriginalUnion.frontier b=FundedFullFrontier.frontier b := by
    simp only [TernaryPureOriginalUnion.frontier,frontierOf,a,pureOff,Bool.false_or,Bool.false_eq_true,ite_false]
  obtain ⟨bot,fee⟩:=bottom (idx u)
  constructor
  · change ∃ w∈TernaryPureOriginalUnion.frontier b,_
    rw [eq]
    exact FundedPopulationResidual.surviving_gate (growth (idx u)).1 bot fee (previous_false u)
      (fun j h=>(TernaryEvenDonorWall.inside (idx u) j h).2.1)
  change frontier b=∅
  simp [frontier,frontierOf,root,pay]

theorem cofinal (N : ℕ) : ∃ b,N< b ∧ (TernaryPureOriginalUnion.frontier b).Nonempty ∧ frontier b=∅ := by
  have large:=(growth (idx N)).2
  have gt : N< B (idx N) := by unfold idx at large ⊢;omega
  obtain ⟨⟨w,keep,_⟩,empty⟩:=strict N
  exact ⟨B (idx N),gt,⟨w,keep⟩,empty⟩
#print axioms criterion
#print axioms previous_false
#print axioms remaining
#print axioms strict
#print axioms cofinal
end CollatzConjecture.TernaryEvenDonorStrict
