import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0006
import Collatz.Community.Ledger.Row314Shared32DirectPage0009
import Collatz.Community.Ledger.Row314Shared32DirectPage0037
import Collatz.Community.Ledger.Row314Shared32DirectPage0120
import Collatz.Community.Ledger.Row314Shared32DirectPage0149
import Collatz.Community.Ledger.Row314Shared32DirectPage0166
import Collatz.Community.Ledger.Row314Shared32DirectPage0177
import Collatz.Community.Ledger.Row314Shared32DirectPage0184
import Collatz.Community.Ledger.Row314Shared32DirectPage0185
import Collatz.Community.Ledger.Row314Shared32DirectPage0212
import Collatz.Community.Ledger.Row314Shared32DirectPage0239
import Collatz.Community.Ledger.Row314Shared32DirectPage0347
import Collatz.Community.Ledger.Row314Shared32DirectPage0356
import Collatz.Community.Ledger.Row314Shared32DirectPage0366
import Collatz.Community.Ledger.Row314Shared32DirectPage0385
import Collatz.Community.Ledger.Row314Shared32DirectPage0430
import Collatz.Community.Ledger.Row314Shared32DirectPage0433
import Collatz.Community.Ledger.Row314Shared32DirectPage0442
import Collatz.Community.Ledger.Row314Shared32DirectPage0451
import Collatz.Community.Ledger.Row314Shared32DirectPage0479
import Collatz.Community.Ledger.Row314Shared32DirectPage0664
import Collatz.Community.Ledger.Row314Shared32DirectPage0778
import Collatz.Community.Ledger.Row314Shared32DirectPage0783
import Collatz.Community.Ledger.Row314Shared32DirectPage0841
import Collatz.Community.Ledger.Row314Shared32DirectPage0862
import Collatz.Community.Ledger.Row314Shared32DirectPage0879
import Collatz.Community.Ledger.Row314Shared32DirectPage0955
import Collatz.Community.Ledger.Row314Shared32DirectPage0997
import Collatz.Community.Ledger.Row314Shared32DirectPage1025

namespace CollatzConjecture.Row314Shared32DirectJoin23
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector23_729 : Span 23 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 23 729
    Row314Shared32DirectPage0385.sector23_2187 Row314Shared32DirectPage0442.sector752_2187 Row314Shared32DirectPage0177.sector1481_2187
private theorem sector1724_2187 : Span 1724 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1724 2187
    Row314Shared32DirectPage0997.sector1724_6561 Row314Shared32DirectPage0451.sector3911_6561 Row314Shared32DirectPage0841.sector6098_6561
private theorem sector266_729 : Span 266 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 266 729
    Row314Shared32DirectPage0120.sector266_2187 Row314Shared32DirectPage0664.sector995_2187 sector1724_2187
private theorem sector509_729 : Span 509 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 509 729
    Row314Shared32DirectPage0184.sector509_2187 Row314Shared32DirectPage0955.sector1238_2187 Row314Shared32DirectPage0430.sector1967_2187
private theorem sector23_243 : Span 23 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 23 243
    sector23_729 sector266_729 sector509_729
private theorem sector347_729 : Span 347 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 347 729
    Row314Shared32DirectPage0783.sector347_2187 Row314Shared32DirectPage0356.sector1076_2187 Row314Shared32DirectPage1025.sector1805_2187
private theorem sector590_729 : Span 590 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 590 729
    Row314Shared32DirectPage0149.sector590_2187 Row314Shared32DirectPage0212.sector1319_2187 Row314Shared32DirectPage0009.sector2048_2187
private theorem sector104_243 : Span 104 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 104 243
    Row314Shared32DirectPage0166.sector104_729 sector347_729 sector590_729
private theorem sector1886_2187 : Span 1886 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1886 2187
    Row314Shared32DirectPage0862.sector1886_6561 Row314Shared32DirectPage0185.sector4073_6561 Row314Shared32DirectPage0879.sector6260_6561
private theorem sector428_729 : Span 428 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 428 729
    Row314Shared32DirectPage0347.sector428_2187 Row314Shared32DirectPage0239.sector1157_2187 sector1886_2187
private theorem sector2129_2187 : Span 2129 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 2129 2187
    Row314Shared32DirectPage0479.sector2129_6561 Row314Shared32DirectPage0433.sector4316_6561 Row314Shared32DirectPage0366.sector6503_6561
private theorem sector671_729 : Span 671 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 671 729
    Row314Shared32DirectPage0037.sector671_2187 Row314Shared32DirectPage0778.sector1400_2187 sector2129_2187
private theorem sector185_243 : Span 185 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 185 243
    Row314Shared32DirectPage0006.sector185_729 sector428_729 sector671_729
theorem sector23_81 : Span 23 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 23 81
    sector23_243 sector104_243 sector185_243
#print axioms sector23_81
end CollatzConjecture.Row314Shared32DirectJoin23
