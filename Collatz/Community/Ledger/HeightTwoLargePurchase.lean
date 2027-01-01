import Collatz.Community.Ledger.HeightTwoLargeBook
import Collatz.Community.Ledger.HeightTwoLiteralPrice
import Collatz.Community.Ledger.OriginalTwoRowDonation
namespace CollatzConjecture.HeightTwoLargePurchase
open Function TriplingNineStackedThree EvenCoverActualParent
open HeightTwoDonorKernel HeightTwoLargeBook HeightTwoLiteralPrice
open IndependentParentFrontier (Q)
set_option maxHeartbeats 1900000

theorem position (s : Strip) (i : ℕ) : s.source.atIndex i=parent (s.phase+s.modulus*i) := by
  unfold Strip.source Ray.atIndex parent;dsimp only;ring

theorem transfer {s : Strip} (ok : valid s=true) (i : ℕ)
    {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    Q P (s.donor.atIndex i) ↔ Q P (s.source.atIndex i) := by
  obtain ⟨left,right⟩:=label ok i
  let C:=s.donor.atIndex i
  let B:=s.source.atIndex i
  have sp : 0<s.source.base := by unfold Strip.source;dsimp only;omega
  have cp : 0<s.donor.base := sp.trans (terms ok).2.2.2.2.1
  have a:=BoundedRepresentativePurchase.forward C s.lowerDonor inv
  have b:=BoundedRepresentativePurchase.forward (9*C-1) s.upperDonor inv
  rw [upper_at _ _ cp] at right
  change shortcutStep^[s.lowerDonor] C=_ at left
  change shortcutStep^[s.upperDonor] (9*C-1)=_ at right
  rw [left] at a;rw [right] at b
  by_cases flip : s.exchange=true
  · simp only [Strip.first,Strip.second,flip,ite_true,upper_at _ _ sp] at a b
    have p:=BoundedRepresentativePurchase.forward (9*B-1) s.lowerSource inv
    have q:=BoundedRepresentativePurchase.forward B s.upperSource inv
    have lo:=a.trans p.symm
    have hi:=b.trans q.symm
    exact ⟨fun h=>hi.symm.trans (h.symm.trans lo),fun h=>lo.trans (h.symm.trans hi.symm)⟩
  simp only [Strip.first,Strip.second,flip,Bool.false_eq_true,ite_false,upper_at _ _ sp] at a b
  have p:=BoundedRepresentativePurchase.forward B s.lowerSource inv
  have q:=BoundedRepresentativePurchase.forward (9*B-1) s.upperSource inv
  have lo:=a.trans p.symm
  have hi:=b.trans q.symm
  exact ⟨fun h=>lo.symm.trans (h.trans hi),fun h=>lo.trans (h.trans hi.symm)⟩

theorem actual_price {s : Strip} (mem : s∈book) (i : ℕ) :
    s.source.atIndex i<s.donor.atIndex i ∧ W (s.donor.atIndex i)<W (s.source.atIndex i) := by
  obtain ⟨large,cheap,rows⟩:=prices (List.all_eq_true.mp book_valid s mem) i
  refine ⟨large,?_⟩
  rw [HeightTwoLiteralPrice.donor rows,position,HeightTwoLiteralPrice.price,←position]
  exact cheap

theorem pay {s : Strip} (mem : s∈book) (i : ℕ) {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith W P (s.source.atIndex i)) :
    Q P (s.source.atIndex i) := by
  have ok:=List.all_eq_true.mp book_valid s mem
  have h:=actual_price mem i
  have row:=(prices ok i).2.2
  have unit : s.donor.atIndex i%9=1 := by rcases row with ⟨r,_⟩|r <;> omega
  apply (transfer ok i inv).mp
  exact below _ (by omega) unit h.2

def covered (b : ℕ) : Bool := decide (b%1152=946) && accepted (b/1152)

theorem covered_parent (q : ℕ) : covered (parent q)=accepted q := by
  have rem : (946+1152*q)%1152=946 := by omega
  have quo : (946+1152*q)/1152=q := by omega
  simp [covered,parent,rem,quo]

theorem of_hit {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ}
    (below : TriplingAgreementBelowWith W P b) (yes : covered b=true) : Q P b := by
  obtain ⟨src,hit⟩:=Bool.and_eq_true_iff.mp yes
  obtain ⟨s,mem,good⟩:=List.any_eq_true.mp hit
  have rem : b%1152=946 := of_decide_eq_true src
  have atQ : (b/1152)%s.modulus=s.phase := of_decide_eq_true good
  let i:=(b/1152)/s.modulus
  have form : b=s.source.atIndex i := by
    rw [position];unfold parent
    have eq:=Nat.mod_add_div (b/1152) s.modulus
    rw [atQ] at eq
    change s.phase+s.modulus*i=b/1152 at eq
    rw [eq];omega
  rw [form] at below ⊢
  exact pay mem i inv below

theorem primary_clocks (i : ℕ) :
    shortcutStep^[7] (144523+147456*i)=9*(10162+10368*i)-1 ∧
    shortcutStep^[14] (9*(144523+147456*i)-1)=shortcutStep^[7] (10162+10368*i) := by
  have h:=label (List.all_eq_true.mp book_valid _ primary_mem) i
  change shortcutStep^[7] (144523+147456*i)=(9*10162-1)+(9*10368)*i ∧
    shortcutStep^[14] ((9*144523-1)+(9*147456)*i)=shortcutStep^[7] (10162+10368*i) at h
  rw [show 9*(10162+10368*i)-1=(9*10162-1)+(9*10368)*i by omega,
    show 9*(144523+147456*i)-1=(9*144523-1)+(9*147456)*i by omega]
  exact h

theorem primary (i : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (10162+10368*i)) : Q P (10162+10368*i) :=
  pay primary_mem i inv below

/-- Among height-two parents the two preceding small-donor strips
together amount to exactly one of the 128 binary indices. -/
theorem old_index (q : ℕ) : OriginalTwoRowDonation.covered (parent q)=decide (q%128=103) := by
  unfold OriginalTwoRowDonation.covered parent
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

def remainingBlocks (r : ℕ) :=
  ((List.range 128).filter fun j=>decide ((r+2187*j)%128≠103)).length

theorem remaining_count (r : ℕ) : remainingBlocks r=127 := by
  have finite : ∀ a : Fin 128,remainingBlocks a.val=127 := by decide +kernel
  have same : remainingBlocks r=remainingBlocks (r%128) := by
    unfold remainingBlocks
    congr 1
    apply List.filter_congr
    intro i _
    have h : (r+2187*i)%128=(r%128+2187*i)%128 := by omega
    rw [h]
  exact same.trans (finite ⟨r%128,Nat.mod_lt _ (by decide)⟩)

private theorem sumSelected (xs : List ℕ) (k : ℕ) :
    (xs.map (fun r=>if accepted r then k else 0)).sum=(xs.filter accepted).length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h:accepted x <;> simp [h,ih,Nat.succ_mul,Nat.add_comm]

/-- In the canonical block q=r+2187j, with r<2187 and j<128, the new
receipts cover 70358 indices left after both previous small-donor strips. -/
theorem absent_from_small_donors :
    ((List.range 2187).map (fun r=>if accepted r then remainingBlocks r else 0)).sum=70358 ∧
    2187*128<4*70358 := by
  simp only [remaining_count,sumSelected,HeightTwoLargeBook.score]
  decide +kernel

#print axioms old_index
#print axioms absent_from_small_donors
#print axioms transfer
#print axioms actual_price
#print axioms primary
#print axioms of_hit
end CollatzConjecture.HeightTwoLargePurchase
