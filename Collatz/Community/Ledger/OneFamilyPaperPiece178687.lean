import Collatz.Community.Ledger.OneFamilyPaperCanon

/-! Piece of the concrete paper source rule: the subtree at tree-stream bit address
178687, row (43,72), inside (7,12) at 178724: 1 leaves, 0 comparisons.
`idx`: canonical request indices in walk order; `OFFS`: each leaf's local start
cursor, 15 bits per leaf in DFS order. `row` is `PaperRow P 43 72` unfolded. -/

namespace CollatzConjecture.OneFamilyPaperPiece178687
open OneFamilyReduction OneFamilyPaperCanon

def idx : List ℕ := []

def OFFS : ℕ := 0

theorem walk_piece : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf grammar (tabOf idx) wordStream)
    treeStream 64 (1+4*178687) 43 72 OFFS = some (0, 0) := by
  decide +kernel

theorem atRow {P : ℕ → Prop} (L : Laws P) :
    OneFamilySparseIndexedTree.AtRow P (tabOf idx) 43 72 :=
  OneFamilySparseIndexedTree.checked_row L walk_piece

theorem row {P : ℕ → Prop} (L : Laws P) (j : ℕ)
    (hyp : ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t,
      TriplingOneFamilySparseRequests.source q t = 4*(43+72*j)+3 →
        TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent q t)) :
    Smaller P (4*(43+72*j)+3) :=
  row_of_atRow (atRow L) j hyp

#print axioms row
end CollatzConjecture.OneFamilyPaperPiece178687
