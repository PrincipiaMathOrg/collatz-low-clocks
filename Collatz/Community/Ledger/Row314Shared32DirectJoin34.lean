import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0126
import Collatz.Community.Ledger.Row314Shared32DirectPage0250
import Collatz.Community.Ledger.Row314Shared32DirectPage0256
import Collatz.Community.Ledger.Row314Shared32DirectPage0294
import Collatz.Community.Ledger.Row314Shared32DirectPage0388
import Collatz.Community.Ledger.Row314Shared32DirectPage0448
import Collatz.Community.Ledger.Row314Shared32DirectPage0456
import Collatz.Community.Ledger.Row314Shared32DirectPage0507
import Collatz.Community.Ledger.Row314Shared32DirectPage0513
import Collatz.Community.Ledger.Row314Shared32DirectPage0526
import Collatz.Community.Ledger.Row314Shared32DirectPage0535
import Collatz.Community.Ledger.Row314Shared32DirectPage0545
import Collatz.Community.Ledger.Row314Shared32DirectPage0565
import Collatz.Community.Ledger.Row314Shared32DirectPage0573
import Collatz.Community.Ledger.Row314Shared32DirectPage0702
import Collatz.Community.Ledger.Row314Shared32DirectPage0815
import Collatz.Community.Ledger.Row314Shared32DirectPage0818
import Collatz.Community.Ledger.Row314Shared32DirectPage0896
import Collatz.Community.Ledger.Row314Shared32DirectPage0929
import Collatz.Community.Ledger.Row314Shared32DirectPage0984
import Collatz.Community.Ledger.Row314Shared32DirectPage0991
import Collatz.Community.Ledger.Row314Shared32DirectPage0998
import Collatz.Community.Ledger.Row314Shared32DirectPage1002
import Collatz.Community.Ledger.Row314Shared32DirectPage1015
import Collatz.Community.Ledger.Row314Shared32DirectPage1045
import Collatz.Community.Ledger.Row314Shared32DirectPage1049
import Collatz.Community.Ledger.Row314Shared32DirectPage1065

namespace CollatzConjecture.Row314Shared32DirectJoin34
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector277_729 : Span 277 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 277 729
    Row314Shared32DirectPage0896.sector277_2187 Row314Shared32DirectPage1065.sector1006_2187 Row314Shared32DirectPage0984.sector1735_2187
private theorem sector520_2187 : Span 520 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 520 2187
    Row314Shared32DirectPage0507.sector520_6561 Row314Shared32DirectPage0573.sector2707_6561 Row314Shared32DirectPage0815.sector4894_6561
private theorem sector520_729 : Span 520 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 520 729
    sector520_2187 Row314Shared32DirectPage0456.sector1249_2187 Row314Shared32DirectPage0448.sector1978_2187
private theorem sector34_243 : Span 34 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 34 243
    Row314Shared32DirectPage1049.sector34_729 sector277_729 sector520_729
private theorem sector844_2187 : Span 844 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 844 2187
    Row314Shared32DirectPage1015.sector844_6561 Row314Shared32DirectPage0535.sector3031_6561 Row314Shared32DirectPage0256.sector5218_6561
private theorem sector115_729 : Span 115 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 115 729
    Row314Shared32DirectPage0991.sector115_2187 sector844_2187 Row314Shared32DirectPage0929.sector1573_2187
private theorem sector358_729 : Span 358 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 358 729
    Row314Shared32DirectPage0998.sector358_2187 Row314Shared32DirectPage1045.sector1087_2187 Row314Shared32DirectPage0294.sector1816_2187
private theorem sector115_243 : Span 115 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 115 243
    sector115_729 sector358_729 Row314Shared32DirectPage0565.sector601_729
private theorem sector196_729 : Span 196 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 196 729
    Row314Shared32DirectPage0250.sector196_2187 Row314Shared32DirectPage0818.sector925_2187 Row314Shared32DirectPage1002.sector1654_2187
private theorem sector439_729 : Span 439 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 439 729
    Row314Shared32DirectPage0126.sector439_2187 Row314Shared32DirectPage0526.sector1168_2187 Row314Shared32DirectPage0388.sector1897_2187
private theorem sector682_729 : Span 682 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 682 729
    Row314Shared32DirectPage0513.sector682_2187 Row314Shared32DirectPage0702.sector1411_2187 Row314Shared32DirectPage0545.sector2140_2187
private theorem sector196_243 : Span 196 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 196 243
    sector196_729 sector439_729 sector682_729
theorem sector34_81 : Span 34 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 34 81
    sector34_243 sector115_243 sector196_243
#print axioms sector34_81
end CollatzConjecture.Row314Shared32DirectJoin34
