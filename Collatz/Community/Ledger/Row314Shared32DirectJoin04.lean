import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0006
import Collatz.Community.Ledger.Row314Shared32DirectPage0087
import Collatz.Community.Ledger.Row314Shared32DirectPage0111
import Collatz.Community.Ledger.Row314Shared32DirectPage0116
import Collatz.Community.Ledger.Row314Shared32DirectPage0123
import Collatz.Community.Ledger.Row314Shared32DirectPage0274
import Collatz.Community.Ledger.Row314Shared32DirectPage0277
import Collatz.Community.Ledger.Row314Shared32DirectPage0327
import Collatz.Community.Ledger.Row314Shared32DirectPage0358
import Collatz.Community.Ledger.Row314Shared32DirectPage0360
import Collatz.Community.Ledger.Row314Shared32DirectPage0402
import Collatz.Community.Ledger.Row314Shared32DirectPage0451
import Collatz.Community.Ledger.Row314Shared32DirectPage0452
import Collatz.Community.Ledger.Row314Shared32DirectPage0530
import Collatz.Community.Ledger.Row314Shared32DirectPage0550
import Collatz.Community.Ledger.Row314Shared32DirectPage0595
import Collatz.Community.Ledger.Row314Shared32DirectPage0620
import Collatz.Community.Ledger.Row314Shared32DirectPage0645
import Collatz.Community.Ledger.Row314Shared32DirectPage0743
import Collatz.Community.Ledger.Row314Shared32DirectPage0783
import Collatz.Community.Ledger.Row314Shared32DirectPage0891
import Collatz.Community.Ledger.Row314Shared32DirectPage0961
import Collatz.Community.Ledger.Row314Shared32DirectPage1070

namespace CollatzConjecture.Row314Shared32DirectJoin04
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector4_729 : Span 4 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 4 729
    Row314Shared32DirectPage0327.sector4_2187 Row314Shared32DirectPage0111.sector733_2187 Row314Shared32DirectPage0274.sector1462_2187
private theorem sector247_729 : Span 247 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 247 729
    Row314Shared32DirectPage0595.sector247_2187 Row314Shared32DirectPage0620.sector976_2187 Row314Shared32DirectPage0116.sector1705_2187
private theorem sector490_729 : Span 490 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 490 729
    Row314Shared32DirectPage0550.sector490_2187 Row314Shared32DirectPage0530.sector1219_2187 Row314Shared32DirectPage0277.sector1948_2187
private theorem sector4_243 : Span 4 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 4 243
    sector4_729 sector247_729 sector490_729
private theorem sector85_729 : Span 85 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 85 729
    Row314Shared32DirectPage0451.sector85_2187 Row314Shared32DirectPage0743.sector814_2187 Row314Shared32DirectPage0358.sector1543_2187
private theorem sector571_729 : Span 571 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 571 729
    Row314Shared32DirectPage0891.sector571_2187 Row314Shared32DirectPage0006.sector1300_2187 Row314Shared32DirectPage0783.sector2029_2187
private theorem sector85_243 : Span 85 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 85 243
    sector85_729 Row314Shared32DirectPage0123.sector328_729 sector571_729
private theorem sector166_729 : Span 166 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 166 729
    Row314Shared32DirectPage0360.sector166_2187 Row314Shared32DirectPage0402.sector895_2187 Row314Shared32DirectPage0961.sector1624_2187
private theorem sector652_729 : Span 652 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 652 729
    Row314Shared32DirectPage0452.sector652_2187 Row314Shared32DirectPage0645.sector1381_2187 Row314Shared32DirectPage1070.sector2110_2187
private theorem sector166_243 : Span 166 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 166 243
    sector166_729 Row314Shared32DirectPage0087.sector409_729 sector652_729
theorem sector4_81 : Span 4 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 4 81
    sector4_243 sector85_243 sector166_243
#print axioms sector4_81
end CollatzConjecture.Row314Shared32DirectJoin04
