import Collatz.Community.Ledger.OriginalSingleBook
import Collatz.Community.Ledger.MixedCurrentStrict
namespace CollatzConjecture.OriginalSinglePurchase
open MixedNamedEvenHelper (B a)
open TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open MersenneFiveWords (normal val)
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

theorem direct {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (s : ℕ)
    (hit : OriginalSingleBook.accepts s=true) (below : TriplingAgreementBelowWith W P (B (9*s))) :
    Q P (B (9*s)) := by
  obtain ⟨w,member,phase⟩:=List.any_eq_true.mp hit
  have pass:=List.all_eq_true.mp OriginalSingleBook.valid_rows w member
  obtain ⟨q,hq⟩:=OriginalSingleCells.coordinate pass s (beq_iff_eq.mp phase)
  obtain ⟨positive,small,classes⟩:=OriginalSingleCells.size pass q
  let C:=val q w.gate
  have fee : normal C := by
    right
    change C%1152=91 ∨ C%1152=667 at classes
    refine ⟨by omega,?_,by omega⟩
    rintro ⟨z,e⟩;norm_num at e;omega
  have cash : W C<W (B (9*s)) := by
    rw [MersenneAdjacentPrice.exact_fee fee,MixedPhysicalMember.price,hq]
    exact Nat.mul_lt_mul_of_pos_left small (by decide)
  have pay:=below C positive (by change C%1152=91 ∨ C%1152=667 at classes;omega) cash
  rw [hq]
  exact OriginalSingleCells.pair pass inv q pay

def covers (b : ℕ) : Bool :=
  let e:=(b+12).log2
  decide (b+12=2^e ∧ 770≤e ∧ e%54=14 ∧ OriginalSingleBook.accepts ((e-770)/54)=true)

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ}
    (hit : covers b=true) (below : TriplingAgreementBelowWith W P b) : Q P b := by
  let e:=(b+12).log2
  have ok : b+12=2^e ∧ 770≤e ∧ e%54=14 ∧ OriginalSingleBook.accepts ((e-770)/54)=true :=
    of_decide_eq_true hit
  let s:=(e-770)/54
  have exp : a (9*s)=e := by dsimp [a,s];omega
  have addr : b=B (9*s) := by unfold B;rw [exp,←ok.1];omega
  rw [addr] at below ⊢;exact direct inv s ok.2.2.2 below

theorem recognized (s : ℕ) (ok : OriginalSingleBook.accepts s=true) : covers (B (9*s))=true := by
  have big:=Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show 4≤a (9*s) by unfold a;omega)
  have exp : B (9*s)+12=2^(a (9*s)) := by unfold B;omega
  unfold covers
  simp only [exp,Nat.log2_two_pow]
  apply decide_eq_true
  refine ⟨True.intro,by unfold a;omega,by unfold a;omega,?_⟩
  rwa [show (a (9*s)-770)/54=s by unfold a;omega]

def root (b : ℕ) := MixedCurrentParentUnion.root b || covers b
def frontier := BoundedRepresentativePurchase.guarded root MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) :=
  MixedCurrentParentUnion.extend (IndependentParentFrontier.refl _)
    (fun b _=>ReverseTypedFrontier.short b) ReverseTypedFrontier.supports inv covers
    (fun _ _ below yes=>pay inv yes below)

theorem every {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (r : Fin 22528) (N : ℕ) :
    ∃ s,N<s ∧ s%22528=r.val ∧ (TriplingAgreementBelowWith W P (B (9*s)) → Q P (B (9*s))) := by
  obtain ⟨s,large,addr,ok⟩:=OriginalSingleBook.every r N
  exact ⟨s,large,addr,direct inv s ok⟩

#print axioms criterion
#print axioms direct
#print axioms every
end CollatzConjecture.OriginalSinglePurchase
