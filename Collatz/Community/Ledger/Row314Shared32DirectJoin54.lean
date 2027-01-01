import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0164
import Collatz.Community.Ledger.Row314Shared32DirectPage0226
import Collatz.Community.Ledger.Row314Shared32DirectPage0280
import Collatz.Community.Ledger.Row314Shared32DirectPage0296
import Collatz.Community.Ledger.Row314Shared32DirectPage0389
import Collatz.Community.Ledger.Row314Shared32DirectPage0392
import Collatz.Community.Ledger.Row314Shared32DirectPage0438
import Collatz.Community.Ledger.Row314Shared32DirectPage0497
import Collatz.Community.Ledger.Row314Shared32DirectPage0560
import Collatz.Community.Ledger.Row314Shared32DirectPage0593
import Collatz.Community.Ledger.Row314Shared32DirectPage0607
import Collatz.Community.Ledger.Row314Shared32DirectPage0705
import Collatz.Community.Ledger.Row314Shared32DirectPage0735
import Collatz.Community.Ledger.Row314Shared32DirectPage0737
import Collatz.Community.Ledger.Row314Shared32DirectPage0752
import Collatz.Community.Ledger.Row314Shared32DirectPage0762
import Collatz.Community.Ledger.Row314Shared32DirectPage0835
import Collatz.Community.Ledger.Row314Shared32DirectPage0838
import Collatz.Community.Ledger.Row314Shared32DirectPage0913
import Collatz.Community.Ledger.Row314Shared32DirectPage0915
import Collatz.Community.Ledger.Row314Shared32DirectPage0928

namespace CollatzConjecture.Row314Shared32DirectJoin54
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector1512_2187 : Span 1512 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1512 2187
    Row314Shared32DirectPage0762.sector1512_6561 Row314Shared32DirectPage0497.sector3699_6561 Row314Shared32DirectPage0915.sector5886_6561
private theorem sector54_729 : Span 54 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 54 729
    Row314Shared32DirectPage0280.sector54_2187 Row314Shared32DirectPage0607.sector783_2187 sector1512_2187
private theorem sector297_729 : Span 297 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 297 729
    Row314Shared32DirectPage0735.sector297_2187 Row314Shared32DirectPage0752.sector1026_2187 Row314Shared32DirectPage0705.sector1755_2187
private theorem sector54_243 : Span 54 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 54 243
    sector54_729 sector297_729 Row314Shared32DirectPage0438.sector540_729
private theorem sector621_729 : Span 621 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 621 729
    Row314Shared32DirectPage0164.sector621_2187 Row314Shared32DirectPage0226.sector1350_2187 Row314Shared32DirectPage0560.sector2079_2187
private theorem sector135_243 : Span 135 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 135 243
    Row314Shared32DirectPage0593.sector135_729 Row314Shared32DirectPage0835.sector378_729 sector621_729
private theorem sector216_729 : Span 216 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 216 729
    Row314Shared32DirectPage0838.sector216_2187 Row314Shared32DirectPage0392.sector945_2187 Row314Shared32DirectPage0389.sector1674_2187
private theorem sector459_729 : Span 459 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 459 729
    Row314Shared32DirectPage0913.sector459_2187 Row314Shared32DirectPage0928.sector1188_2187 Row314Shared32DirectPage0296.sector1917_2187
private theorem sector216_243 : Span 216 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 216 243
    sector216_729 sector459_729 Row314Shared32DirectPage0737.sector702_729
theorem sector54_81 : Span 54 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 54 81
    sector54_243 sector135_243 sector216_243
#print axioms sector54_81
end CollatzConjecture.Row314Shared32DirectJoin54
