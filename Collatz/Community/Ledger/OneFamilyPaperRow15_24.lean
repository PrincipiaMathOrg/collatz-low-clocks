import Collatz.Community.Ledger.OneFamilyPaperSourceAdapter
import Collatz.Community.Ledger.OneFamilyPaperPiece110621
import Collatz.Community.Ledger.OneFamilyPaperPiece90069
import Collatz.Community.Ledger.OneFamilyPaperPiece90089
import Collatz.Community.Ledger.OneFamilyPaperPiece114614
import Collatz.Community.Ledger.OneFamilyPaperPiece114634
import Collatz.Community.Ledger.OneFamilyPaperPiece136795
import Collatz.Community.Ledger.OneFamilyPaperPiece136815
import Collatz.Community.Ledger.OneFamilyPaperPiece138163
import Collatz.Community.Ledger.OneFamilyPaperPiece138205

/-! The subtree (15,24) at tree address 138258 of the accepted one-family residue
tree, as `OneFamilyPaperSourceAdapter.PaperRow P 15 24`, assembled from its nine
landed pieces `OneFamilyPaperPiece<A>.row` along the tree's own splits
(pointer nodes are transparent). -/

namespace CollatzConjecture.OneFamilyPaperRow15_24
open OneFamilyReduction OneFamilyPaperSourceAdapter

theorem paperRow_15_24 {P : ℕ → Prop} (L : Laws P) : PaperRow P 15 24 :=
  paperRow_two (r := 15) (h := 24)
    (paperRow_two (r := 15) (h := 48)
      (paperRow_two (r := 15) (h := 96)
        (show PaperRow P 15 192 from fun j hyp => OneFamilyPaperPiece110621.row L j hyp)
        (paperRow_two (r := 111) (h := 192)
          (show PaperRow P 111 384 from fun j hyp => OneFamilyPaperPiece90069.row L j hyp)
          (show PaperRow P 303 384 from fun j hyp => OneFamilyPaperPiece90089.row L j hyp)))
      (paperRow_two (r := 63) (h := 96)
        (show PaperRow P 63 192 from fun j hyp => OneFamilyPaperPiece114614.row L j hyp)
        (show PaperRow P 159 192 from fun j hyp => OneFamilyPaperPiece114634.row L j hyp)))
    (paperRow_two (r := 39) (h := 48)
      (paperRow_two (r := 39) (h := 96)
        (paperRow_two (r := 39) (h := 192)
          (show PaperRow P 39 384 from fun j hyp => OneFamilyPaperPiece136795.row L j hyp)
          (show PaperRow P 231 384 from fun j hyp => OneFamilyPaperPiece136815.row L j hyp))
        (show PaperRow P 135 192 from fun j hyp => OneFamilyPaperPiece138163.row L j hyp))
      (show PaperRow P 87 96 from fun j hyp => OneFamilyPaperPiece138205.row L j hyp))

#print axioms paperRow_15_24
end CollatzConjecture.OneFamilyPaperRow15_24
