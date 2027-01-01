import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0000
import Collatz.Community.Ledger.Row314Shared32DirectPage0025
import Collatz.Community.Ledger.Row314Shared32DirectPage0054
import Collatz.Community.Ledger.Row314Shared32DirectPage0061
import Collatz.Community.Ledger.Row314Shared32DirectPage0106
import Collatz.Community.Ledger.Row314Shared32DirectPage0133
import Collatz.Community.Ledger.Row314Shared32DirectPage0241
import Collatz.Community.Ledger.Row314Shared32DirectPage0401
import Collatz.Community.Ledger.Row314Shared32DirectPage0446
import Collatz.Community.Ledger.Row314Shared32DirectPage0744
import Collatz.Community.Ledger.Row314Shared32DirectPage0747
import Collatz.Community.Ledger.Row314Shared32DirectPage0821
import Collatz.Community.Ledger.Row314Shared32DirectPage1010

namespace CollatzConjecture.Row314Shared32DirectJoin56
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector137_729 : Span 137 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 137 729
    Row314Shared32DirectPage0446.sector137_2187 Row314Shared32DirectPage0744.sector866_2187 Row314Shared32DirectPage0747.sector1595_2187
private theorem sector380_729 : Span 380 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 380 729
    Row314Shared32DirectPage0106.sector380_2187 Row314Shared32DirectPage0401.sector1109_2187 Row314Shared32DirectPage0061.sector1838_2187
private theorem sector137_243 : Span 137 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 137 243
    sector137_729 sector380_729 Row314Shared32DirectPage0054.sector623_729
private theorem sector704_729 : Span 704 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 704 729
    Row314Shared32DirectPage1010.sector704_2187 Row314Shared32DirectPage0821.sector1433_2187 Row314Shared32DirectPage0241.sector2162_2187
private theorem sector218_243 : Span 218 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 218 243
    Row314Shared32DirectPage0000.sector218_729 Row314Shared32DirectPage0133.sector461_729 sector704_729
theorem sector56_81 : Span 56 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 56 81
    Row314Shared32DirectPage0025.sector56_243 sector137_243 sector218_243
#print axioms sector56_81
end CollatzConjecture.Row314Shared32DirectJoin56
