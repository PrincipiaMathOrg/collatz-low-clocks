import Collatz.Community.Ledger.TriplingSparseRankedPivots

namespace CollatzConjecture.PivotPathExpansion
open Relation TriplingRankedPivotCore TriplingMersenneSupport TriplingSparseRankedPivots

/-- Ordinary steps and true pivots no later than k. -/
def PivotEdge (k x y : ℕ) : Prop :=
  y = shortcutStep x ∨ ∃ j, j ≤ k ∧ SparsePivot j ∧ x = B j ∧ y = U j

def PivotLinked (k x y : ℕ) := EqvGen (PivotEdge k) x y

theorem lift {j k x y : ℕ} (h : j ≤ k) (p : PivotLinked j x y) :
    PivotLinked k x y := by
  apply EqvGen.mono (r := PivotEdge j) (p := PivotEdge k) ?_ _ _ p
  intro a b e
  rcases e with ord | ⟨i, ij, piv, ha, hb⟩
  · exact Or.inl ord
  · exact Or.inr ⟨i, ij.trans h, piv, ha, hb⟩

/-- Every sparse comparison has a finite path of true pivots of price
at most its own, with ordinary steps between them. -/
theorem expand_sparse (k : ℕ) (sp : S (B k)) :
    PivotLinked k (B k) (U k) := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases prior : SparseJoined k (B k) (U k)
    · have conv {x y : ℕ} (p : SparseJoined k x y) : PivotLinked k x y := by
        change EqvGen (SparseEdge k) x y at p
        induction p with
        | rel x y e =>
          rcases e with ord | ⟨j, jk, sj, rfl, rfl⟩
          · exact .rel _ _ (Or.inl ord)
          · exact lift (Nat.le_of_lt jk) (ih j jk sj)
        | refl x => exact .refl _
        | symm x y p hp => exact .symm _ _ hp
        | trans x y z p q hp hq => exact .trans _ _ _ hp hq
      exact conv prior
    · exact .rel _ _ (Or.inr ⟨k, le_rfl, ⟨sp, prior⟩, rfl, rfl⟩)

end CollatzConjecture.PivotPathExpansion
