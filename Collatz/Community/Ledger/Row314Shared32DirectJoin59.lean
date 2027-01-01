import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0033
import Collatz.Community.Ledger.Row314Shared32DirectPage0044
import Collatz.Community.Ledger.Row314Shared32DirectPage0238
import Collatz.Community.Ledger.Row314Shared32DirectPage0285
import Collatz.Community.Ledger.Row314Shared32DirectPage0312
import Collatz.Community.Ledger.Row314Shared32DirectPage0348
import Collatz.Community.Ledger.Row314Shared32DirectPage0435
import Collatz.Community.Ledger.Row314Shared32DirectPage0455
import Collatz.Community.Ledger.Row314Shared32DirectPage0465
import Collatz.Community.Ledger.Row314Shared32DirectPage0476
import Collatz.Community.Ledger.Row314Shared32DirectPage0514
import Collatz.Community.Ledger.Row314Shared32DirectPage0520
import Collatz.Community.Ledger.Row314Shared32DirectPage0611
import Collatz.Community.Ledger.Row314Shared32DirectPage0626
import Collatz.Community.Ledger.Row314Shared32DirectPage0691
import Collatz.Community.Ledger.Row314Shared32DirectPage0746
import Collatz.Community.Ledger.Row314Shared32DirectPage0756
import Collatz.Community.Ledger.Row314Shared32DirectPage0760
import Collatz.Community.Ledger.Row314Shared32DirectPage0809
import Collatz.Community.Ledger.Row314Shared32DirectPage0953
import Collatz.Community.Ledger.Row314Shared32DirectPage0955
import Collatz.Community.Ledger.Row314Shared32DirectPage0963
import Collatz.Community.Ledger.Row314Shared32DirectPage1003
import Collatz.Community.Ledger.Row314Shared32DirectPage1029
import Collatz.Community.Ledger.Row314Shared32DirectPage1037
import Collatz.Community.Ledger.Row314Shared32DirectPage1042

namespace CollatzConjecture.Row314Shared32DirectJoin59
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector59_729 : Span 59 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 59 729
    Row314Shared32DirectPage0611.sector59_2187 Row314Shared32DirectPage0033.sector788_2187 Row314Shared32DirectPage1003.sector1517_2187
private theorem sector302_729 : Span 302 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 302 729
    Row314Shared32DirectPage0514.sector302_2187 Row314Shared32DirectPage0955.sector1031_2187 Row314Shared32DirectPage0044.sector1760_2187
private theorem sector59_243 : Span 59 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 59 243
    sector59_729 sector302_729 Row314Shared32DirectPage0760.sector545_729
private theorem sector140_729 : Span 140 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 140 729
    Row314Shared32DirectPage0809.sector140_2187 Row314Shared32DirectPage0312.sector869_2187 Row314Shared32DirectPage0746.sector1598_2187
private theorem sector383_729 : Span 383 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 383 729
    Row314Shared32DirectPage0756.sector383_2187 Row314Shared32DirectPage1029.sector1112_2187 Row314Shared32DirectPage0465.sector1841_2187
private theorem sector626_729 : Span 626 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 626 729
    Row314Shared32DirectPage0691.sector626_2187 Row314Shared32DirectPage1042.sector1355_2187 Row314Shared32DirectPage0348.sector2084_2187
private theorem sector140_243 : Span 140 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 140 243
    sector140_729 sector383_729 sector626_729
private theorem sector221_729 : Span 221 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 221 729
    Row314Shared32DirectPage0520.sector221_2187 Row314Shared32DirectPage0953.sector950_2187 Row314Shared32DirectPage0455.sector1679_2187
private theorem sector464_729 : Span 464 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 464 729
    Row314Shared32DirectPage0963.sector464_2187 Row314Shared32DirectPage0238.sector1193_2187 Row314Shared32DirectPage1037.sector1922_2187
private theorem sector1436_2187 : Span 1436 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1436 2187
    Row314Shared32DirectPage0285.sector1436_6561 Row314Shared32DirectPage0809.sector3623_6561 Row314Shared32DirectPage0435.sector5810_6561
private theorem sector707_729 : Span 707 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 707 729
    Row314Shared32DirectPage0476.sector707_2187 sector1436_2187 Row314Shared32DirectPage0626.sector2165_2187
private theorem sector221_243 : Span 221 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 221 243
    sector221_729 sector464_729 sector707_729
theorem sector59_81 : Span 59 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 59 81
    sector59_243 sector140_243 sector221_243
#print axioms sector59_81
end CollatzConjecture.Row314Shared32DirectJoin59
