import Collatz.Community.Ledger.OriginalTwoRowWords
import Collatz.Community.Ledger.TernaryDonorPurchase
import Collatz.Community.Ledger.HeightThreeNormalForm
namespace CollatzConjecture.OriginalTwoRowDonation
open Function TriplingNineStackedThree EvenCoverActualParent OriginalTwoRowWords
open IndependentParentFrontier (Q)

theorem actual_rows (r : Bool) (i : ℕ) : Bottom (source r i) ∧ 0<donor r i ∧ donor r i%9=1 := by
  cases r with
  | false =>
    refine ⟨Or.inr (Or.inl ?_),?_,?_⟩ <;>
      simp only [source,donor,base,span,child,delta,Bool.false_eq_true,ite_false] <;> omega
  | true =>
    refine ⟨Or.inr (Or.inr ?_),?_,?_⟩ <;>
      simp only [source,donor,base,span,child,delta,ite_true] <;> omega

theorem price (r : Bool) (i : ℕ) : W (donor r i)=81000*donor r i := by
  cases r with
  | false =>
    have shape : donor false i=HeightThreeNormalForm.source (35+162*i) := by
      simp only [donor,child,delta,Bool.false_eq_true,ite_false,HeightThreeNormalForm.source];omega
    rw [shape,HeightThreeNormalForm.price]
  | true =>
    apply TernaryDonorPurchase.price <;> simp only [donor,child,delta,ite_true] <;> omega

theorem pay (r : Bool) (i : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (source r i)) : Q P (source r i) := by
  obtain ⟨bot,pos,row⟩:=actual_rows r i
  have fit:=((price r i).trans_lt (cost r i)).trans_le (ScaledOuterWallet.floor bot)
  have childPaid:=below _ pos row fit
  obtain ⟨lo,hi⟩:=contacts r i
  have a:=BoundedRepresentativePurchase.forward (donor r i) (back r) inv
  have b:=BoundedRepresentativePurchase.forward (source r i) (left r) inv
  have c:=BoundedRepresentativePurchase.forward (9*donor r i-1) (upper r) inv
  have d:=BoundedRepresentativePurchase.forward (9*source r i-1) (right r) inv
  rw [lo] at a;rw [hi] at c
  exact (b.trans a.symm).trans (childPaid.trans (c.trans d.symm))

def covered (b : ℕ) : Bool := decide (b%589824=128971 ∨ b%147456=119602)

theorem of_hit {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ}
    (below : TriplingAgreementBelowWith W P b) (h : covered b=true) : Q P b := by
  rcases of_decide_eq_true h with left|right
  · let i:=b/589824
    have e : b=source false i := by change b=128971+589824*(b/589824);omega
    rw [e] at below ⊢;exact pay false i inv below
  let i:=b/147456
  have e : b=source true i := by change b=119602+147456*(b/147456);omega
  rw [e] at below ⊢;exact pay true i inv below

theorem on_strip (r : Bool) (i : ℕ) : covered (source r i)=true := by
  apply decide_eq_true
  cases r
  · left;change (128971+589824*i)%589824=128971;omega
  right;change (119602+147456*i)%147456=119602;omega

#print axioms price
#print axioms pay
#print axioms of_hit
end CollatzConjecture.OriginalTwoRowDonation
