import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0085
import Collatz.Community.Ledger.Row314Shared32DirectPage0092
import Collatz.Community.Ledger.Row314Shared32DirectPage0173
import Collatz.Community.Ledger.Row314Shared32DirectPage0183
import Collatz.Community.Ledger.Row314Shared32DirectPage0207
import Collatz.Community.Ledger.Row314Shared32DirectPage0230
import Collatz.Community.Ledger.Row314Shared32DirectPage0298
import Collatz.Community.Ledger.Row314Shared32DirectPage0336
import Collatz.Community.Ledger.Row314Shared32DirectPage0346
import Collatz.Community.Ledger.Row314Shared32DirectPage0377
import Collatz.Community.Ledger.Row314Shared32DirectPage0388
import Collatz.Community.Ledger.Row314Shared32DirectPage0501
import Collatz.Community.Ledger.Row314Shared32DirectPage0516
import Collatz.Community.Ledger.Row314Shared32DirectPage0609
import Collatz.Community.Ledger.Row314Shared32DirectPage0632
import Collatz.Community.Ledger.Row314Shared32DirectPage0635
import Collatz.Community.Ledger.Row314Shared32DirectPage0759
import Collatz.Community.Ledger.Row314Shared32DirectPage0803
import Collatz.Community.Ledger.Row314Shared32DirectPage0846
import Collatz.Community.Ledger.Row314Shared32DirectPage0887
import Collatz.Community.Ledger.Row314Shared32DirectPage0891
import Collatz.Community.Ledger.Row314Shared32DirectPage0970
import Collatz.Community.Ledger.Row314Shared32DirectPage0979
import Collatz.Community.Ledger.Row314Shared32DirectPage0991
import Collatz.Community.Ledger.Row314Shared32DirectPage1025

namespace CollatzConjecture.Row314Shared32DirectJoin76
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector76_243 : Span 76 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 76 243
    Row314Shared32DirectPage0230.sector76_729 Row314Shared32DirectPage0970.sector319_729 Row314Shared32DirectPage0632.sector562_729
private theorem sector157_729 : Span 157 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 157 729
    Row314Shared32DirectPage0759.sector157_2187 Row314Shared32DirectPage0336.sector886_2187 Row314Shared32DirectPage0887.sector1615_2187
private theorem sector1858_2187 : Span 1858 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1858 2187
    Row314Shared32DirectPage0635.sector1858_6561 Row314Shared32DirectPage0991.sector4045_6561 Row314Shared32DirectPage0173.sector6232_6561
private theorem sector400_729 : Span 400 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 400 729
    Row314Shared32DirectPage0501.sector400_2187 Row314Shared32DirectPage0377.sector1129_2187 sector1858_2187
private theorem sector643_729 : Span 643 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 643 729
    Row314Shared32DirectPage0085.sector643_2187 Row314Shared32DirectPage0979.sector1372_2187 Row314Shared32DirectPage0803.sector2101_2187
private theorem sector157_243 : Span 157 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 157 243
    sector157_729 sector400_729 sector643_729
private theorem sector1696_2187 : Span 1696 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1696 2187
    Row314Shared32DirectPage0891.sector1696_6561 Row314Shared32DirectPage0207.sector3883_6561 Row314Shared32DirectPage0516.sector6070_6561
private theorem sector238_729 : Span 238 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 238 729
    Row314Shared32DirectPage0183.sector238_2187 Row314Shared32DirectPage0846.sector967_2187 sector1696_2187
private theorem sector481_729 : Span 481 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 481 729
    Row314Shared32DirectPage1025.sector481_2187 Row314Shared32DirectPage0092.sector1210_2187 Row314Shared32DirectPage0298.sector1939_2187
private theorem sector724_729 : Span 724 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 724 729
    Row314Shared32DirectPage0388.sector724_2187 Row314Shared32DirectPage0346.sector1453_2187 Row314Shared32DirectPage0609.sector2182_2187
private theorem sector238_243 : Span 238 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 238 243
    sector238_729 sector481_729 sector724_729
theorem sector76_81 : Span 76 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 76 81
    sector76_243 sector157_243 sector238_243
#print axioms sector76_81
end CollatzConjecture.Row314Shared32DirectJoin76
