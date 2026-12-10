import Collatz.Community.Ledger.OneFamilyPaperSourceAdapter

/-! Pieces of the paper residue tree for SourceRule paperRequests, replayed by
the landed source-aware checker on the canonical decoded table `paperTable`
(cursor = canonical request index): subtrees at address (row) 65288 (49,144). -/
namespace CollatzConjecture.OneFamilyPaperRows65288
open OneFamilyPaperSourceAdapter
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Subtree at tree address 65288, row (49,144): 175 leaves, 236 comparisons. -/
theorem walk_65288 : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf OneFamilyReduction.grammar paperTable
      OneFamilyReduction.wordStream)
    OneFamilyReduction.treeStream 64 (1+4*65288) 49 144
    0x13c68c7718ea9e240d78c7118d431a53c28c6f18dc31b0639a78b18e431c13c381ae0000000000000001898312c6250c491890311d3ba27734ee49dc53b80c450000004860a8c12181e30306048c06000000006018c0017fa2fe85fb8bf40000f8e235cc6b8000123024944952930200024b9497d917f133df1bbe367c68000235bc6b6917d25c24bdc9809309260e4c10000000122f645e48bb92fe00024b7497992a3249d3b13e337c60f8b9f163e2b7c5000006148c28184e30986128c24000000006110c20183c307460e0c1b1834306460c27834f0231a13bc0c5e18b8314c0d60c51035a315c62a8c674efc9dec62d277518b231886300c5f189e31340d5a77918ca31900000000000000000000000185c30b061500e3186430c46180c3d187630e53b427674ecc30fd3b527694eda9db06210c37186a30cd3b2a7644ec600000000000 = some (0, 0) := by
  decide +kernel

theorem row_65288 {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) : PaperRow P 49 144 :=
  paperRow_of_atRow paperTable_inPaper (OneFamilySparseIndexedTree.checked_row L walk_65288)

#print axioms row_65288

end CollatzConjecture.OneFamilyPaperRows65288
