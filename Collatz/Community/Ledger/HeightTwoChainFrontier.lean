import Collatz.Community.Ledger.HeightTwoChainBook
import Collatz.Community.Ledger.HeightTwoChainWall

namespace CollatzConjecture.HeightTwoChainFrontier
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private checked_leaf from Collatz.Community.Ledger.HeightTwoChainBook

set_option maxHeartbeats 1800000

def root (b : ℕ) := HeightTwoChainBook.covered b || HeightTwoLargeFrontier.root b

def frontier := BoundedRepresentativePurchase.guarded root HeightTwoChainWall.callbacks
  ReverseTypedFrontier.size

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) := by
  apply HeightTwoLargeFrontier.extend
    (IndependentParentFrontier.trans MixedCurrentParentUnion.receipts
      (MixedSecondGuardedCriterion.refines _)) inv HeightTwoChainBook.covered
  exact fun _ _ below yes => HeightTwoChainBook.pay inv below yes

theorem subset (b : ℕ) : frontier b ⊆ HeightTwoChainWall.baseline b := by
  change BoundedRepresentativePurchase.guarded root HeightTwoChainWall.callbacks
    ReverseTypedFrontier.size b ⊆ BoundedRepresentativePurchase.guarded
    HeightTwoLargeFrontier.root HeightTwoChainWall.callbacks ReverseTypedFrontier.size b
  by_cases buy : HeightTwoChainBook.covered b=true
  · simp [BoundedRepresentativePurchase.guarded,root,buy]
  · have off : HeightTwoChainBook.covered b=false := Bool.eq_false_iff.mpr buy
    simp [BoundedRepresentativePurchase.guarded,root,off]

theorem support_within {q : ℕ} (mem : q∈HeightTwoChainBook.support) :
    q<HeightTwoChainBook.common := by
  obtain ⟨l,loc,within⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp mem)
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp within
  have seed := (checked_leaf loc).1.2.1
  have div := (checked_leaf loc).2.1
  have lim := List.mem_range.mp hk
  rw [←eq]
  calc
    l.seed+l.period*k < l.period*(k+1) := by rw [Nat.mul_succ]; omega
    _ ≤ l.period*(HeightTwoChainBook.common/l.period) := Nat.mul_le_mul_left _ (by omega)
    _ = HeightTwoChainBook.common := by rw [Nat.mul_comm,Nat.div_mul_cancel div]

theorem empty {q : ℕ} (hit : HeightTwoChainBook.accepts q=true) :
    frontier (HeightTwoLiteralPrice.parent q)=∅ := by
  have paid := (HeightTwoChainBook.covered_parent q).trans hit
  simp [frontier,BoundedRepresentativePurchase.guarded,root,paid]

theorem strict (t : ℕ) : frontier (HeightTwoChainWall.source t)=∅ ∧
    HeightTwoChainWall.witness t ∈ HeightTwoChainWall.baseline (HeightTwoChainWall.source t) := by
  refine ⟨?_,HeightTwoChainWall.witness_remains t⟩
  rw [HeightTwoChainWall.parent_form]
  apply empty
  let q := HeightTwoChainWall.source t/1152
  have phase : q%2187=137 := (HeightTwoChainWall.residues t).2.1
  have found : HeightTwoChainBook.book.any (fun l => decide (l.seed=137 ∧ l.period=2187))=true := by
    decide +kernel
  obtain ⟨l,mem,e⟩ := List.any_eq_true.mp found
  obtain ⟨seed,period⟩ := of_decide_eq_true e
  apply List.any_eq_true.mpr
  exact ⟨l,mem,decide_eq_true (by simpa only [seed,period] using phase)⟩

#print axioms criterion
#print axioms subset
#print axioms support_within
#print axioms strict
end CollatzConjecture.HeightTwoChainFrontier
