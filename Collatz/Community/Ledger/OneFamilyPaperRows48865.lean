import Collatz.Community.Ledger.OneFamilyPaperSourceAdapter

/-! Pieces of the paper residue tree for SourceRule paperRequests, replayed by
the landed source-aware checker on the canonical decoded table `paperTable`
(cursor = canonical request index): subtrees at address (row) 48865 (46,144). -/
namespace CollatzConjecture.OneFamilyPaperRows48865
open OneFamilyPaperSourceAdapter
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Subtree at tree address 48865, row (46,144): 168 leaves, 256 comparisons. -/
theorem walk_48865 : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf OneFamilyReduction.grammar paperTable
      OneFamilyReduction.wordStream)
    OneFamilyReduction.treeStream 64 (1+4*48865) 46 144
    0x121a242848388ff11f823e447608e911cc24ad26724cd49940659264a4d149a0933d26324c5498892f925ea4bc497292e0491a4c0497e24a049324bb4974930d26124c111de929d25309064950240847b08f311e09351269a4d2499824a9265a4c8498e065449ca4e912700661271a4e2125e936526ba4b073330b1a162c2c47bbc0002257c4ad0000e65c48d0918122c2475259a4b2115a22a845388da11ae235045b08b31160238c47008dd117e22f045c88a41142227926fa4dd49b624dc49b24e849c2065dcceb99b496a92d048f8000732c92b8000399512282448488000000000000000000000000000000000049ca066449924d649aa24b1273a4e6126a92ad25524a9496e92d8490a4ad4958247046888ce1196232046288c21136226044a8000 = some (0, 0) := by
  decide +kernel

theorem row_48865 {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) : PaperRow P 46 144 :=
  paperRow_of_atRow paperTable_inPaper (OneFamilySparseIndexedTree.checked_row L walk_48865)

#print axioms row_48865

end CollatzConjecture.OneFamilyPaperRows48865
