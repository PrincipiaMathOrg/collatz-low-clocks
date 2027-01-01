import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0120
import Collatz.Community.Ledger.Row314Shared32DirectPage0155
import Collatz.Community.Ledger.Row314Shared32DirectPage0197
import Collatz.Community.Ledger.Row314Shared32DirectPage0318
import Collatz.Community.Ledger.Row314Shared32DirectPage0358
import Collatz.Community.Ledger.Row314Shared32DirectPage0422
import Collatz.Community.Ledger.Row314Shared32DirectPage0444
import Collatz.Community.Ledger.Row314Shared32DirectPage0531
import Collatz.Community.Ledger.Row314Shared32DirectPage0590
import Collatz.Community.Ledger.Row314Shared32DirectPage0619
import Collatz.Community.Ledger.Row314Shared32DirectPage0670
import Collatz.Community.Ledger.Row314Shared32DirectPage0680
import Collatz.Community.Ledger.Row314Shared32DirectPage0717
import Collatz.Community.Ledger.Row314Shared32DirectPage0765
import Collatz.Community.Ledger.Row314Shared32DirectPage0775
import Collatz.Community.Ledger.Row314Shared32DirectPage0800
import Collatz.Community.Ledger.Row314Shared32DirectPage0808
import Collatz.Community.Ledger.Row314Shared32DirectPage0847
import Collatz.Community.Ledger.Row314Shared32DirectPage0886
import Collatz.Community.Ledger.Row314Shared32DirectPage0960
import Collatz.Community.Ledger.Row314Shared32DirectPage1029
import Collatz.Community.Ledger.Row314Shared32DirectPage1037
import Collatz.Community.Ledger.Row314Shared32DirectPage1057

namespace CollatzConjecture.Row314Shared32DirectJoin03
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector3_729 : Span 3 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 3 729
    Row314Shared32DirectPage0717.sector3_2187 Row314Shared32DirectPage0531.sector732_2187 Row314Shared32DirectPage0318.sector1461_2187
private theorem sector246_729 : Span 246 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 246 729
    Row314Shared32DirectPage0680.sector246_2187 Row314Shared32DirectPage0847.sector975_2187 Row314Shared32DirectPage1037.sector1704_2187
private theorem sector3_243 : Span 3 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 3 243
    sector3_729 sector246_729 Row314Shared32DirectPage0765.sector489_729
private theorem sector84_729 : Span 84 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 84 729
    Row314Shared32DirectPage0808.sector84_2187 Row314Shared32DirectPage0960.sector813_2187 Row314Shared32DirectPage0800.sector1542_2187
private theorem sector570_729 : Span 570 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 570 729
    Row314Shared32DirectPage0358.sector570_2187 Row314Shared32DirectPage0775.sector1299_2187 Row314Shared32DirectPage1057.sector2028_2187
private theorem sector84_243 : Span 84 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 84 243
    sector84_729 Row314Shared32DirectPage0155.sector327_729 sector570_729
private theorem sector165_729 : Span 165 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 165 729
    Row314Shared32DirectPage0590.sector165_2187 Row314Shared32DirectPage0619.sector894_2187 Row314Shared32DirectPage0886.sector1623_2187
private theorem sector651_2187 : Span 651 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 651 2187
    Row314Shared32DirectPage0422.sector651_6561 Row314Shared32DirectPage0670.sector2838_6561 Row314Shared32DirectPage1029.sector5025_6561
private theorem sector651_729 : Span 651 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 651 729
    sector651_2187 Row314Shared32DirectPage0444.sector1380_2187 Row314Shared32DirectPage0120.sector2109_2187
private theorem sector165_243 : Span 165 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 165 243
    sector165_729 Row314Shared32DirectPage0197.sector408_729 sector651_729
theorem sector3_81 : Span 3 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 3 81
    sector3_243 sector84_243 sector165_243
#print axioms sector3_81
end CollatzConjecture.Row314Shared32DirectJoin03
