import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0024
import Collatz.Community.Ledger.Row314Shared32DirectPage0073
import Collatz.Community.Ledger.Row314Shared32DirectPage0093
import Collatz.Community.Ledger.Row314Shared32DirectPage0191
import Collatz.Community.Ledger.Row314Shared32DirectPage0247
import Collatz.Community.Ledger.Row314Shared32DirectPage0254
import Collatz.Community.Ledger.Row314Shared32DirectPage0284
import Collatz.Community.Ledger.Row314Shared32DirectPage0315
import Collatz.Community.Ledger.Row314Shared32DirectPage0355
import Collatz.Community.Ledger.Row314Shared32DirectPage0359
import Collatz.Community.Ledger.Row314Shared32DirectPage0383
import Collatz.Community.Ledger.Row314Shared32DirectPage0424
import Collatz.Community.Ledger.Row314Shared32DirectPage0425
import Collatz.Community.Ledger.Row314Shared32DirectPage0441
import Collatz.Community.Ledger.Row314Shared32DirectPage0450
import Collatz.Community.Ledger.Row314Shared32DirectPage0510
import Collatz.Community.Ledger.Row314Shared32DirectPage0518
import Collatz.Community.Ledger.Row314Shared32DirectPage0542
import Collatz.Community.Ledger.Row314Shared32DirectPage0639
import Collatz.Community.Ledger.Row314Shared32DirectPage0692
import Collatz.Community.Ledger.Row314Shared32DirectPage0753
import Collatz.Community.Ledger.Row314Shared32DirectPage0795
import Collatz.Community.Ledger.Row314Shared32DirectPage0799
import Collatz.Community.Ledger.Row314Shared32DirectPage0810
import Collatz.Community.Ledger.Row314Shared32DirectPage0867
import Collatz.Community.Ledger.Row314Shared32DirectPage0884
import Collatz.Community.Ledger.Row314Shared32DirectPage0906
import Collatz.Community.Ledger.Row314Shared32DirectPage0910
import Collatz.Community.Ledger.Row314Shared32DirectPage0937
import Collatz.Community.Ledger.Row314Shared32DirectPage0964
import Collatz.Community.Ledger.Row314Shared32DirectPage1001
import Collatz.Community.Ledger.Row314Shared32DirectPage1010
import Collatz.Community.Ledger.Row314Shared32DirectPage1038

namespace CollatzConjecture.Row314Shared32DirectJoin30
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector30_729 : Span 30 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 30 729
    Row314Shared32DirectPage0284.sector30_2187 Row314Shared32DirectPage0639.sector759_2187 Row314Shared32DirectPage0425.sector1488_2187
private theorem sector273_729 : Span 273 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 273 729
    Row314Shared32DirectPage0359.sector273_2187 Row314Shared32DirectPage0355.sector1002_2187 Row314Shared32DirectPage1010.sector1731_2187
private theorem sector516_729 : Span 516 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 516 729
    Row314Shared32DirectPage0254.sector516_2187 Row314Shared32DirectPage0542.sector1245_2187 Row314Shared32DirectPage0424.sector1974_2187
private theorem sector30_243 : Span 30 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 30 243
    sector30_729 sector273_729 sector516_729
private theorem sector840_2187 : Span 840 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 840 2187
    Row314Shared32DirectPage0910.sector840_6561 Row314Shared32DirectPage0937.sector3027_6561 Row314Shared32DirectPage0191.sector5214_6561
private theorem sector111_729 : Span 111 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 111 729
    Row314Shared32DirectPage0024.sector111_2187 sector840_2187 Row314Shared32DirectPage0795.sector1569_2187
private theorem sector354_729 : Span 354 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 354 729
    Row314Shared32DirectPage0867.sector354_2187 Row314Shared32DirectPage0441.sector1083_2187 Row314Shared32DirectPage0884.sector1812_2187
private theorem sector597_2187 : Span 597 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 597 2187
    Row314Shared32DirectPage0964.sector597_6561 Row314Shared32DirectPage0518.sector2784_6561 Row314Shared32DirectPage0810.sector4971_6561
private theorem sector597_729 : Span 597 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 597 729
    sector597_2187 Row314Shared32DirectPage0906.sector1326_2187 Row314Shared32DirectPage0753.sector2055_2187
private theorem sector111_243 : Span 111 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 111 243
    sector111_729 sector354_729 sector597_729
private theorem sector192_2187 : Span 192 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 192 2187
    Row314Shared32DirectPage1038.sector192_6561 Row314Shared32DirectPage0383.sector2379_6561 Row314Shared32DirectPage0450.sector4566_6561
private theorem sector192_729 : Span 192 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 192 729
    sector192_2187 Row314Shared32DirectPage0093.sector921_2187 Row314Shared32DirectPage0510.sector1650_2187
private theorem sector435_729 : Span 435 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 435 729
    Row314Shared32DirectPage1001.sector435_2187 Row314Shared32DirectPage0799.sector1164_2187 Row314Shared32DirectPage0247.sector1893_2187
private theorem sector678_729 : Span 678 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 678 729
    Row314Shared32DirectPage0692.sector678_2187 Row314Shared32DirectPage0315.sector1407_2187 Row314Shared32DirectPage0073.sector2136_2187
private theorem sector192_243 : Span 192 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 192 243
    sector192_729 sector435_729 sector678_729
theorem sector30_81 : Span 30 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 30 81
    sector30_243 sector111_243 sector192_243
#print axioms sector30_81
end CollatzConjecture.Row314Shared32DirectJoin30
