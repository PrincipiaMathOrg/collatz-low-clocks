import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0094
import Collatz.Community.Ledger.Row314Shared32DirectPage0100
import Collatz.Community.Ledger.Row314Shared32DirectPage0263
import Collatz.Community.Ledger.Row314Shared32DirectPage0287
import Collatz.Community.Ledger.Row314Shared32DirectPage0294
import Collatz.Community.Ledger.Row314Shared32DirectPage0436
import Collatz.Community.Ledger.Row314Shared32DirectPage0447
import Collatz.Community.Ledger.Row314Shared32DirectPage0477
import Collatz.Community.Ledger.Row314Shared32DirectPage0480
import Collatz.Community.Ledger.Row314Shared32DirectPage0512
import Collatz.Community.Ledger.Row314Shared32DirectPage0587
import Collatz.Community.Ledger.Row314Shared32DirectPage0606
import Collatz.Community.Ledger.Row314Shared32DirectPage0665
import Collatz.Community.Ledger.Row314Shared32DirectPage0693
import Collatz.Community.Ledger.Row314Shared32DirectPage0825
import Collatz.Community.Ledger.Row314Shared32DirectPage0856
import Collatz.Community.Ledger.Row314Shared32DirectPage0870
import Collatz.Community.Ledger.Row314Shared32DirectPage0993
import Collatz.Community.Ledger.Row314Shared32DirectPage1005
import Collatz.Community.Ledger.Row314Shared32DirectPage1006
import Collatz.Community.Ledger.Row314Shared32DirectPage1023
import Collatz.Community.Ledger.Row314Shared32DirectPage1028
import Collatz.Community.Ledger.Row314Shared32DirectPage1041

namespace CollatzConjecture.Row314Shared32DirectJoin21
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector1479_2187 : Span 1479 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1479 2187
    Row314Shared32DirectPage1041.sector1479_6561 Row314Shared32DirectPage0870.sector3666_6561 Row314Shared32DirectPage0693.sector5853_6561
private theorem sector21_729 : Span 21 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 21 729
    Row314Shared32DirectPage0447.sector21_2187 Row314Shared32DirectPage0263.sector750_2187 sector1479_2187
private theorem sector507_729 : Span 507 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 507 729
    Row314Shared32DirectPage0477.sector507_2187 Row314Shared32DirectPage1006.sector1236_2187 Row314Shared32DirectPage0512.sector1965_2187
private theorem sector21_243 : Span 21 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 21 243
    sector21_729 Row314Shared32DirectPage0436.sector264_729 sector507_729
private theorem sector102_729 : Span 102 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 102 729
    Row314Shared32DirectPage0100.sector102_2187 Row314Shared32DirectPage0665.sector831_2187 Row314Shared32DirectPage0606.sector1560_2187
private theorem sector102_243 : Span 102 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 102 243
    sector102_729 Row314Shared32DirectPage0993.sector345_729 Row314Shared32DirectPage0480.sector588_729
private theorem sector183_729 : Span 183 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 183 729
    Row314Shared32DirectPage1023.sector183_2187 Row314Shared32DirectPage1028.sector912_2187 Row314Shared32DirectPage0094.sector1641_2187
private theorem sector426_729 : Span 426 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 426 729
    Row314Shared32DirectPage0294.sector426_2187 Row314Shared32DirectPage1005.sector1155_2187 Row314Shared32DirectPage0825.sector1884_2187
private theorem sector669_729 : Span 669 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 669 729
    Row314Shared32DirectPage0287.sector669_2187 Row314Shared32DirectPage0856.sector1398_2187 Row314Shared32DirectPage0587.sector2127_2187
private theorem sector183_243 : Span 183 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 183 243
    sector183_729 sector426_729 sector669_729
theorem sector21_81 : Span 21 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 21 81
    sector21_243 sector102_243 sector183_243
#print axioms sector21_81
end CollatzConjecture.Row314Shared32DirectJoin21
