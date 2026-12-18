/- H2 forest assembly: all 69 leaves checker-valid, hence the
   abstract path on the whole odd-t h=2 chart given helper price
   admissibility.  Payload kelvinleung n-1c7b7ea2eb, audit
   n-05c983c199.  No callback discharged alone; the ledger bridge
   supplies admissibility from Floor receipts + floor_stock/wallet
   and converts PathAbs to Row314FundedBasin.Path. -/
import Collatz.Community.Ledger.H2ForestLeavesK1
import Collatz.Community.Ledger.H2ForestLeavesK4
import Collatz.Community.Ledger.H2ForestLeavesRest

namespace H2Forest

theorem leaves_cover_chunks :
    (leaves.all fun leaf => decide
      (leaf ∈ leavesK1 ∨ leaf ∈ leavesK4 ∨ leaf ∈ leavesRest)) = true := by
  decide +kernel

theorem all_leaves_check : ∀ leaf ∈ leaves, leafCheck leaf = true := by
  intro leaf hleaf
  have h := List.all_eq_true.mp leaves_cover_chunks leaf hleaf
  simp only [decide_eq_true_eq] at h
  rcases h with h | h | h
  · exact leafCheck_of_mem_K1 h
  · exact leafCheck_of_mem_K4 h
  · exact leafCheck_of_mem_Rest h

theorem path_all_chart {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z) (z : Nat) :
    PathAbs V (W z) (B z) (9 * B z - 1) :=
  path_all hadm all_leaves_check z

#print axioms all_leaves_check
#print axioms path_all_chart

end H2Forest
