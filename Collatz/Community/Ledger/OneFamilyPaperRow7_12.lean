import Collatz.Community.Ledger.OneFamilyPaperSourceAdapter
import Collatz.Community.Ledger.OneFamilyPaperPiece163487
import Collatz.Community.Ledger.OneFamilyPaperPiece139050
import Collatz.Community.Ledger.OneFamilyPaperPiece139070
import Collatz.Community.Ledger.OneFamilyPaperPiece139238
import Collatz.Community.Ledger.OneFamilyPaperPiece163445
import Collatz.Community.Ledger.OneFamilyPaperPiece163403
import Collatz.Community.Ledger.OneFamilyPaperPiece163423
import Collatz.Community.Ledger.OneFamilyPaperPiece178667
import Collatz.Community.Ledger.OneFamilyPaperPiece178687
import Collatz.Community.Ledger.OneFamilyPaperPiece178704

/-! The subtree (7,12) at tree address 178724 of the accepted one-family residue
tree, as `OneFamilyPaperSourceAdapter.PaperRow P 7 12`, assembled from its ten
landed pieces `OneFamilyPaperPiece<A>.row` along the tree's own splits
(pointer nodes are transparent). -/

namespace CollatzConjecture.OneFamilyPaperRow7_12
open OneFamilyReduction OneFamilyPaperSourceAdapter

theorem paperRow_7_12 {P : ℕ → Prop} (L : Laws P) : PaperRow P 7 12 :=
  paperRow_two (r := 7) (h := 12)
    (paperRow_three (r := 7) (h := 24)
      (show PaperRow P 7 72 from fun j hyp => OneFamilyPaperPiece163487.row L j hyp)
      (paperRow_two (r := 31) (h := 72)
        (paperRow_two (r := 31) (h := 144)
          (show PaperRow P 31 288 from fun j hyp => OneFamilyPaperPiece139050.row L j hyp)
          (show PaperRow P 175 288 from fun j hyp => OneFamilyPaperPiece139070.row L j hyp))
        (show PaperRow P 103 144 from fun j hyp => OneFamilyPaperPiece139238.row L j hyp))
      (paperRow_two (r := 55) (h := 72)
        (show PaperRow P 55 144 from fun j hyp => OneFamilyPaperPiece163445.row L j hyp)
        (paperRow_two (r := 127) (h := 144)
          (show PaperRow P 127 288 from fun j hyp => OneFamilyPaperPiece163403.row L j hyp)
          (show PaperRow P 271 288 from fun j hyp => OneFamilyPaperPiece163423.row L j hyp))))
    (paperRow_three (r := 19) (h := 24)
      (show PaperRow P 19 72 from fun j hyp => OneFamilyPaperPiece178667.row L j hyp)
      (show PaperRow P 43 72 from fun j hyp => OneFamilyPaperPiece178687.row L j hyp)
      (show PaperRow P 67 72 from fun j hyp => OneFamilyPaperPiece178704.row L j hyp))

#print axioms paperRow_7_12
end CollatzConjecture.OneFamilyPaperRow7_12
