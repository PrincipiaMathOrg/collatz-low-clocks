import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0108
import Collatz.Community.Ledger.Row314Shared32DirectPage0127
import Collatz.Community.Ledger.Row314Shared32DirectPage0248
import Collatz.Community.Ledger.Row314Shared32DirectPage0257
import Collatz.Community.Ledger.Row314Shared32DirectPage0297
import Collatz.Community.Ledger.Row314Shared32DirectPage0420
import Collatz.Community.Ledger.Row314Shared32DirectPage0463
import Collatz.Community.Ledger.Row314Shared32DirectPage0498
import Collatz.Community.Ledger.Row314Shared32DirectPage0518
import Collatz.Community.Ledger.Row314Shared32DirectPage0605
import Collatz.Community.Ledger.Row314Shared32DirectPage0614
import Collatz.Community.Ledger.Row314Shared32DirectPage0634
import Collatz.Community.Ledger.Row314Shared32DirectPage0637
import Collatz.Community.Ledger.Row314Shared32DirectPage0683
import Collatz.Community.Ledger.Row314Shared32DirectPage0729
import Collatz.Community.Ledger.Row314Shared32DirectPage0730
import Collatz.Community.Ledger.Row314Shared32DirectPage0825
import Collatz.Community.Ledger.Row314Shared32DirectPage0941
import Collatz.Community.Ledger.Row314Shared32DirectPage1023
import Collatz.Community.Ledger.Row314Shared32DirectPage1025
import Collatz.Community.Ledger.Row314Shared32DirectPage1053

namespace CollatzConjecture.Row314Shared32DirectJoin61
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector61_729 : Span 61 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 61 729
    Row314Shared32DirectPage0498.sector61_2187 Row314Shared32DirectPage0420.sector790_2187 Row314Shared32DirectPage0605.sector1519_2187
private theorem sector304_729 : Span 304 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 304 729
    Row314Shared32DirectPage0637.sector304_2187 Row314Shared32DirectPage0729.sector1033_2187 Row314Shared32DirectPage0463.sector1762_2187
private theorem sector2005_2187 : Span 2005 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 2005 2187
    Row314Shared32DirectPage1053.sector2005_6561 Row314Shared32DirectPage0257.sector4192_6561 Row314Shared32DirectPage1023.sector6379_6561
private theorem sector547_729 : Span 547 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 547 729
    Row314Shared32DirectPage0127.sector547_2187 Row314Shared32DirectPage0248.sector1276_2187 sector2005_2187
private theorem sector61_243 : Span 61 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 61 243
    sector61_729 sector304_729 sector547_729
private theorem sector1357_2187 : Span 1357 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1357 2187
    Row314Shared32DirectPage0825.sector1357_6561 Row314Shared32DirectPage0634.sector3544_6561 Row314Shared32DirectPage1025.sector5731_6561
private theorem sector628_729 : Span 628 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 628 729
    Row314Shared32DirectPage0614.sector628_2187 sector1357_2187 Row314Shared32DirectPage0730.sector2086_2187
private theorem sector142_243 : Span 142 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 142 243
    Row314Shared32DirectPage0683.sector142_729 Row314Shared32DirectPage0108.sector385_729 sector628_729
private theorem sector223_243 : Span 223 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 223 243
    Row314Shared32DirectPage0297.sector223_729 Row314Shared32DirectPage0941.sector466_729 Row314Shared32DirectPage0518.sector709_729
theorem sector61_81 : Span 61 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 61 81
    sector61_243 sector142_243 sector223_243
#print axioms sector61_81
end CollatzConjecture.Row314Shared32DirectJoin61
