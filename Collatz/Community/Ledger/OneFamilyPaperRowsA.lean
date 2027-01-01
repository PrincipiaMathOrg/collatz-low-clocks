import Collatz.Community.Ledger.OneFamilyPaperSourceAdapter
import Collatz.Community.Ledger.OneFamilyPaperPiecesTinyA
import Collatz.Community.Ledger.OneFamilyPaperPiece59868
import Collatz.Community.Ledger.OneFamilyPaperPiece89848
import Collatz.Community.Ledger.OneFamilyPaperRows65288
import Collatz.Community.Ledger.OneFamilyPaperRows48865
import Collatz.Community.Ledger.OneFamilyPaperRows73526
import Collatz.Community.Ledger.OneFamilyPaperRows89806
import Collatz.Community.Ledger.OneFamilyPaperRows8142
import Collatz.Community.Ledger.OneFamilyPaperRows89972
import Collatz.Community.Ledger.OneFamilyPaperRows65308
import Collatz.Community.Ledger.OneFamilyPaperRows16345
import Collatz.Community.Ledger.OneFamilyPaperRows89826
import Collatz.Community.Ledger.OneFamilyPaperRows48885
import Collatz.Community.Ledger.OneFamilyPaperRows73692
import Collatz.Community.Ledger.OneFamilyPaperRows8162
import Collatz.Community.Ledger.OneFamilyPaperRows48907
import Collatz.Community.Ledger.OneFamilyPaperRows59888
import Collatz.Community.Ledger.OneFamilyPaperRows73546
import Collatz.Community.Ledger.OneFamilyPaperRows32596
import Collatz.Community.Ledger.OneFamilyPaperRows24415

/-! The three PaperRow subtrees (0,2), (1,4), (3,24) of the paper residue tree
(part lean-32df987a1f32), assembled from @kapoiosallos's 32 landed pieces with
`paperRow_two` / `paperRow_three`. Split structure generated from `treeStream`
by an independent mirror of `OneFamilySparseTreeWalk.walk`; each piece used once. -/
namespace CollatzConjecture.OneFamilyPaperRowsA
open OneFamilyPaperSourceAdapter

theorem row_0_2 {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) :
    PaperRow P 0 2 :=
  (paperRow_two (r := 0) (h := 2) (OneFamilyPaperPiece49064.row L : PaperRow P 0 4) (paperRow_three (r := 2) (h := 4) (OneFamilyPaperPiece49005.row L : PaperRow P 2 12) (paperRow_two (r := 6) (h := 12) (paperRow_two (r := 6) (h := 24) (paperRow_two (r := 6) (h := 48) (paperRow_two (r := 6) (h := 96) (paperRow_two (r := 6) (h := 192) (OneFamilyPaperRows8142.row_8142 L : PaperRow P 6 384) (OneFamilyPaperRows8162.row_8162 L : PaperRow P 198 384)) (OneFamilyPaperRows16345.row_16345 L : PaperRow P 102 192)) (OneFamilyPaperRows24415.row_24415 L : PaperRow P 54 96)) (paperRow_two (r := 30) (h := 48) (paperRow_two (r := 30) (h := 96) (OneFamilyPaperPiece32501.row L : PaperRow P 30 192) (OneFamilyPaperRows32596.row_32596 L : PaperRow P 126 192)) (OneFamilyPaperPiece32638.row L : PaperRow P 78 96))) (OneFamilyPaperPiece33903.row L : PaperRow P 18 24)) (paperRow_two (r := 10) (h := 12) (OneFamilyPaperPiece48966.row L : PaperRow P 10 24) (paperRow_three (r := 22) (h := 24) (OneFamilyPaperRows48907.row_48907 L : PaperRow P 22 72) (paperRow_two (r := 46) (h := 72) (OneFamilyPaperRows48865.row_48865 L : PaperRow P 46 144) (OneFamilyPaperRows48885.row_48885 L : PaperRow P 118 144)) (OneFamilyPaperPiece48947.row L : PaperRow P 70 72)))))

theorem row_1_4 {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) :
    PaperRow P 1 4 :=
  (paperRow_three (r := 1) (h := 4) (paperRow_two (r := 1) (h := 12) (paperRow_three (r := 1) (h := 24) (paperRow_two (r := 1) (h := 72) (OneFamilyPaperPiece59868.row L : PaperRow P 1 144) (OneFamilyPaperRows59888.row_59888 L : PaperRow P 73 144)) (OneFamilyPaperPiece65350.row L : PaperRow P 25 72) (paperRow_two (r := 49) (h := 72) (OneFamilyPaperRows65288.row_65288 L : PaperRow P 49 144) (OneFamilyPaperRows65308.row_65308 L : PaperRow P 121 144))) (OneFamilyPaperPiece65409.row L : PaperRow P 13 24)) (OneFamilyPaperPiece81780.row L : PaperRow P 5 12) (paperRow_two (r := 9) (h := 12) (paperRow_two (r := 9) (h := 24) (paperRow_three (r := 9) (h := 48) (OneFamilyPaperPiece73509.row L : PaperRow P 9 144) (OneFamilyPaperRows73526.row_73526 L : PaperRow P 57 144) (OneFamilyPaperRows73546.row_73546 L : PaperRow P 105 144)) (OneFamilyPaperRows73692.row_73692 L : PaperRow P 33 48)) (OneFamilyPaperPiece81741.row L : PaperRow P 21 24)))

theorem row_3_24 {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) :
    PaperRow P 3 24 :=
  (paperRow_two (r := 3) (h := 24) (OneFamilyPaperPiece89994.row L : PaperRow P 3 48) (paperRow_two (r := 27) (h := 48) (paperRow_two (r := 27) (h := 96) (OneFamilyPaperPiece89848.row L : PaperRow P 27 192) (paperRow_two (r := 123) (h := 192) (OneFamilyPaperRows89806.row_89806 L : PaperRow P 123 384) (OneFamilyPaperRows89826.row_89826 L : PaperRow P 315 384))) (OneFamilyPaperRows89972.row_89972 L : PaperRow P 75 96)))

#print axioms row_0_2
#print axioms row_1_4
#print axioms row_3_24

end CollatzConjecture.OneFamilyPaperRowsA
