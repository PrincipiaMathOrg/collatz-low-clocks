import Collatz.Community.Ledger.OneFamilyPaperCanon

/-! Piece of the concrete paper source rule: the subtree at tree-stream bit address
110621, row (15,192), inside (15,24) at 138258: 9 leaves, 0 comparisons.
`idx`: canonical request indices in walk order; `OFFS`: each leaf's local start
cursor, 15 bits per leaf in DFS order. `row` is `PaperRow P 15 192` unfolded. -/

namespace CollatzConjecture.OneFamilyPaperPiece110621
open OneFamilyReduction OneFamilyPaperCanon

def idx : List ℕ := []

def OFFS : ℕ := 0

theorem walk_piece : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf grammar (tabOf idx) wordStream)
    treeStream 64 (1+4*110621) 15 192 OFFS = some (0, 0) := by
  decide +kernel

theorem atRow {P : ℕ → Prop} (L : Laws P) :
    OneFamilySparseIndexedTree.AtRow P (tabOf idx) 15 192 :=
  OneFamilySparseIndexedTree.checked_row L walk_piece

theorem row {P : ℕ → Prop} (L : Laws P) (j : ℕ)
    (hyp : ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t,
      TriplingOneFamilySparseRequests.source q t = 4*(15+192*j)+3 →
        TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent q t)) :
    Smaller P (4*(15+192*j)+3) :=
  row_of_atRow (atRow L) j hyp

#print axioms row
end CollatzConjecture.OneFamilyPaperPiece110621
