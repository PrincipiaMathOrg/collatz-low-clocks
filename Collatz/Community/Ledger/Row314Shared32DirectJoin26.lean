import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0150
import Collatz.Community.Ledger.Row314Shared32DirectPage0230
import Collatz.Community.Ledger.Row314Shared32DirectPage0386
import Collatz.Community.Ledger.Row314Shared32DirectPage0462
import Collatz.Community.Ledger.Row314Shared32DirectPage0464
import Collatz.Community.Ledger.Row314Shared32DirectPage0484
import Collatz.Community.Ledger.Row314Shared32DirectPage0496
import Collatz.Community.Ledger.Row314Shared32DirectPage0577
import Collatz.Community.Ledger.Row314Shared32DirectPage0584
import Collatz.Community.Ledger.Row314Shared32DirectPage0631
import Collatz.Community.Ledger.Row314Shared32DirectPage0654
import Collatz.Community.Ledger.Row314Shared32DirectPage0758
import Collatz.Community.Ledger.Row314Shared32DirectPage0791
import Collatz.Community.Ledger.Row314Shared32DirectPage0873
import Collatz.Community.Ledger.Row314Shared32DirectPage0895
import Collatz.Community.Ledger.Row314Shared32DirectPage0916
import Collatz.Community.Ledger.Row314Shared32DirectPage0958
import Collatz.Community.Ledger.Row314Shared32DirectPage1007
import Collatz.Community.Ledger.Row314Shared32DirectPage1067

namespace CollatzConjecture.Row314Shared32DirectJoin26
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector26_729 : Span 26 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 26 729
    Row314Shared32DirectPage0386.sector26_2187 Row314Shared32DirectPage0150.sector755_2187 Row314Shared32DirectPage0916.sector1484_2187
private theorem sector269_2187 : Span 269 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 269 2187
    Row314Shared32DirectPage0654.sector269_6561 Row314Shared32DirectPage0758.sector2456_6561 Row314Shared32DirectPage0462.sector4643_6561
private theorem sector998_2187 : Span 998 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 998 2187
    Row314Shared32DirectPage0873.sector998_6561 Row314Shared32DirectPage0496.sector3185_6561 Row314Shared32DirectPage0230.sector5372_6561
private theorem sector269_729 : Span 269 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 269 729
    sector269_2187 sector998_2187 Row314Shared32DirectPage1067.sector1727_2187
private theorem sector26_243 : Span 26 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 26 243
    sector26_729 sector269_729 Row314Shared32DirectPage0791.sector512_729
private theorem sector107_729 : Span 107 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 107 729
    Row314Shared32DirectPage0631.sector107_2187 Row314Shared32DirectPage0958.sector836_2187 Row314Shared32DirectPage0584.sector1565_2187
private theorem sector593_729 : Span 593 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 593 729
    Row314Shared32DirectPage0577.sector593_2187 Row314Shared32DirectPage1007.sector1322_2187 Row314Shared32DirectPage0484.sector2051_2187
private theorem sector107_243 : Span 107 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 107 243
    sector107_729 Row314Shared32DirectPage0895.sector350_729 sector593_729
theorem sector26_81 : Span 26 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 26 81
    sector26_243 sector107_243 Row314Shared32DirectPage0464.sector188_243
#print axioms sector26_81
end CollatzConjecture.Row314Shared32DirectJoin26
