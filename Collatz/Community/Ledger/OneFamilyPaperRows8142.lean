import Collatz.Community.Ledger.OneFamilyPaperSourceAdapter

/-! Pieces of the paper residue tree for SourceRule paperRequests, replayed by
the landed source-aware checker on the canonical decoded table `paperTable`
(cursor = canonical request index): subtrees at address (row) 8142 (6,384). -/
namespace CollatzConjecture.OneFamilyPaperRows8142
open OneFamilyPaperSourceAdapter
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Subtree at tree address 8142, row (6,384): 240 leaves, 410 comparisons. -/
theorem walk_8142 : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf OneFamilyReduction.grammar paperTable
      OneFamilyReduction.wordStream)
    OneFamilyReduction.treeStream 64 (1+4*8142) 6 384
    0x8a7514d2299452619fd149228d0cf08a29181a30045fa8bd036622f10da61b4036722e872b90a9400044a77b548b9836306c50d88000225344a50000f6a1caa22db45b01b2436406c70d868b79cac395645c88b85cad39590cf68a3d1472298452e8a51148a2900cfc1b6c36c86d645f68be517ba2ee45d61b290bda178027404e4000447b7a40f475c8f3d1c88f3199e3334841907ef46800044787a32000223b8000000012cc25884af095a12ac25480000000000000021c4438614080a784fe09f48714281b92f84f6f59deb305067adef5b5eb63d6b84faf5a50e405014384870427b014e09e612f009e84ba431086190c2217e096af499e92466b8ff519a223ec47c0000f48de90bd2c84ccf4ade953d2984c6e47de93c26184be86050c504b8027612ddc92448088fcf4cde98bd307a5ef4b5c91000000000000000000000000c0c18102ff05ea0bc8177830c06120c1818a8312061e0bf017c82f805d80ba4173202605a6808900ca01505a0802900302cc7912f221e433c847904f204166a00e4040807416902ce4024803c000000000000000fe49fc63f8a7f10fe09fbe005a0000fde1fbb3f747ee4fdb9fb6 = some (0, 0) := by
  decide +kernel

theorem row_8142 {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) : PaperRow P 6 384 :=
  paperRow_of_atRow paperTable_inPaper (OneFamilySparseIndexedTree.checked_row L walk_8142)

#print axioms row_8142

end CollatzConjecture.OneFamilyPaperRows8142
