import Collatz.Community.Ledger.OriginalZeroPurchase
import Collatz.Community.Ledger.OriginalSingleStrict
namespace CollatzConjecture.OriginalZeroFrontier
open MixedNamedEvenHelper (B a)
open TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def accepts (s : ℕ) : Bool := decide
  (s%129140163=2289060 ∨ s%43046721=18090783 ∨ s%59049=53900)

def covers (b : ℕ) : Bool :=
  let e:=(b+12).log2
  decide (b+12=2^e ∧ 770≤e ∧ e%54=14 ∧ accepts ((e-770)/54)=true)

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ}
    (ok : covers b=true) (below : TriplingAgreementBelowWith W P b) : Q P b := by
  let e:=(b+12).log2
  have h : b+12=2^e ∧ 770≤e ∧ e%54=14 ∧ accepts ((e-770)/54)=true := of_decide_eq_true ok
  let s:=(e-770)/54
  have exp : a (9*s)=e := by dsimp [a,s];omega
  have addr : b=B (9*s) := by unfold B;rw [exp,←h.1];omega
  rw [addr] at below ⊢
  have hit : accepts s=true := h.2.2.2
  rcases of_decide_eq_true hit with h1|h2|h3
  · have eq : s=OriginalZeroDirect.index (s/129140163) := by unfold OriginalZeroDirect.index;omega
    rw [eq] at below ⊢;exact OriginalZeroPurchase.direct inv _ below
  · have eq : s=OriginalZeroChain.index (s/43046721) := by unfold OriginalZeroChain.index;omega
    rw [eq] at below ⊢;exact OriginalZeroPurchase.four inv _ below
  · have eq : s=OriginalUpperPath.index (s/59049) := by unfold OriginalUpperPath.index;omega
    rw [eq] at below ⊢;exact OriginalZeroPurchase.five inv _ below

def root (b : ℕ) := MixedCurrentParentUnion.root b || (OriginalSinglePurchase.covers b || covers b)
def frontier := BoundedRepresentativePurchase.guarded root MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) := by
  apply MixedCurrentParentUnion.extend (IndependentParentFrontier.refl _)
    (fun b _=>ReverseTypedFrontier.short b) ReverseTypedFrontier.supports inv
    (fun n=>OriginalSinglePurchase.covers n || covers n)
  intro b _ below ok
  rcases Bool.or_eq_true_iff.mp ok with a|f
  · exact OriginalSinglePurchase.pay inv a below
  exact pay inv f below

private theorem zero_miss (s : ℕ) (phase : s%81=0) : OriginalSingleBook.accepts s=false := by
  have certified : OriginalSingleBook.rows.all (fun w=>decide (81∣w.period ∧ w.first%81≠0))=true := by decide +kernel
  apply Bool.eq_false_iff.mpr;intro hit
  obtain ⟨w,mem,h⟩:=List.any_eq_true.mp hit
  obtain ⟨dvd,no⟩:=of_decide_eq_true (List.all_eq_true.mp certified w mem)
  have tag:=beq_iff_eq.mp h
  rw [←Nat.mod_mod_of_dvd s dvd,tag] at phase
  exact no phase

def parameter (u : ℕ) := OriginalZeroDirect.index (4170+22528*u)

theorem emptied (u : ℕ) :
    let b:=B (9*parameter u)
    (OriginalSinglePurchase.frontier b).Nonempty ∧ frontier b=∅ := by
  let s:=parameter u
  have rem : s%22528=2 := by unfold s parameter OriginalZeroDirect.index;omega
  have zero : s%81=0 := by unfold s parameter OriginalZeroDirect.index;omega
  let t:=(9*s-7)/11
  have eq : 9*s=7+11*t := by unfold t;omega
  have late : 20≤t := by unfold t s parameter OriginalZeroDirect.index;omega
  have addr : B (9*s)=CommonRankMixedCentre.B t := by rw [eq,MixedForwardWall.shape]
  have exactOff:=MixedForwardWall.rejected t late
  rw [←addr] at exactOff
  obtain ⟨invOff,sixOff⟩:=MixedCurrentStrict.unrelated s
  obtain ⟨oldOff,tableOff⟩:=OriginalSingleStrict.old_false s rem
  have big:=Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show 4≤a (9*s) by unfold a;omega)
  have exp : B (9*s)+12=2^(a (9*s)) := by unfold B;omega
  have idx : (a (9*s)-770)/54=s := by unfold a;omega
  have misses : OriginalSinglePurchase.covers (B (9*s))=false := by
    simp [OriginalSinglePurchase.covers,exp,Nat.log2_two_pow,idx,zero_miss s zero]
  have earlier : OriginalSinglePurchase.root (B (9*s))=false := by
    simp only [OriginalSinglePurchase.root,misses,MixedCurrentParentUnion.root,TernaryDonorGuard.root,
      MixedPredecessorGuard.root,exactOff,invOff,sixOff,oldOff,tableOff,Bool.false_or]
  have hit : accepts s=true := by apply decide_eq_true;left;unfold s parameter OriginalZeroDirect.index;omega
  have fresh : covers (B (9*s))=true := by
    unfold covers;simp only [exp,Nat.log2_two_pow,idx]
    apply decide_eq_true;exact ⟨True.intro,by unfold a;omega,by unfold a;omega,hit⟩
  change (OriginalSinglePurchase.frontier (B (9*s))).Nonempty ∧ frontier (B (9*s))=∅
  constructor
  · simp only [OriginalSinglePurchase.frontier,BoundedRepresentativePurchase.guarded,earlier,Bool.false_eq_true,ite_false]
    rw [eq];exact ⟨_,MixedCurrentStrict.physical t late⟩
  simp [frontier,BoundedRepresentativePurchase.guarded,root,fresh]

#print axioms criterion
#print axioms emptied
end CollatzConjecture.OriginalZeroFrontier
