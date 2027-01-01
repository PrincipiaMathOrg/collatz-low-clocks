import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0005
import Collatz.Community.Ledger.Row314Shared32DirectPage0053
import Collatz.Community.Ledger.Row314Shared32DirectPage0210
import Collatz.Community.Ledger.Row314Shared32DirectPage0246
import Collatz.Community.Ledger.Row314Shared32DirectPage0310
import Collatz.Community.Ledger.Row314Shared32DirectPage0382
import Collatz.Community.Ledger.Row314Shared32DirectPage0437
import Collatz.Community.Ledger.Row314Shared32DirectPage0442
import Collatz.Community.Ledger.Row314Shared32DirectPage0616
import Collatz.Community.Ledger.Row314Shared32DirectPage0780
import Collatz.Community.Ledger.Row314Shared32DirectPage0812
import Collatz.Community.Ledger.Row314Shared32DirectPage0836
import Collatz.Community.Ledger.Row314Shared32DirectPage0869
import Collatz.Community.Ledger.Row314Shared32DirectPage0985
import Collatz.Community.Ledger.Row314Shared32DirectPage1006

namespace CollatzConjecture.Row314Shared32DirectJoin43
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector529_729 : Span 529 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 529 729
    Row314Shared32DirectPage0812.sector529_2187 Row314Shared32DirectPage1006.sector1258_2187 Row314Shared32DirectPage0246.sector1987_2187
private theorem sector43_243 : Span 43 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 43 243
    Row314Shared32DirectPage0869.sector43_729 Row314Shared32DirectPage0310.sector286_729 sector529_729
private theorem sector124_729 : Span 124 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 124 729
    Row314Shared32DirectPage0836.sector124_2187 Row314Shared32DirectPage0210.sector853_2187 Row314Shared32DirectPage0780.sector1582_2187
private theorem sector367_729 : Span 367 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 367 729
    Row314Shared32DirectPage0616.sector367_2187 Row314Shared32DirectPage0442.sector1096_2187 Row314Shared32DirectPage0985.sector1825_2187
private theorem sector124_243 : Span 124 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 124 243
    sector124_729 sector367_729 Row314Shared32DirectPage0053.sector610_729
private theorem sector205_243 : Span 205 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 205 243
    Row314Shared32DirectPage0005.sector205_729 Row314Shared32DirectPage0437.sector448_729 Row314Shared32DirectPage0382.sector691_729
theorem sector43_81 : Span 43 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 43 81
    sector43_243 sector124_243 sector205_243
#print axioms sector43_81
end CollatzConjecture.Row314Shared32DirectJoin43
