import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0037
import Collatz.Community.Ledger.Row314Shared32DirectPage0094
import Collatz.Community.Ledger.Row314Shared32DirectPage0130
import Collatz.Community.Ledger.Row314Shared32DirectPage0251
import Collatz.Community.Ledger.Row314Shared32DirectPage0271
import Collatz.Community.Ledger.Row314Shared32DirectPage0289
import Collatz.Community.Ledger.Row314Shared32DirectPage0308
import Collatz.Community.Ledger.Row314Shared32DirectPage0314
import Collatz.Community.Ledger.Row314Shared32DirectPage0317
import Collatz.Community.Ledger.Row314Shared32DirectPage0352
import Collatz.Community.Ledger.Row314Shared32DirectPage0410
import Collatz.Community.Ledger.Row314Shared32DirectPage0474
import Collatz.Community.Ledger.Row314Shared32DirectPage0495
import Collatz.Community.Ledger.Row314Shared32DirectPage0496
import Collatz.Community.Ledger.Row314Shared32DirectPage0560
import Collatz.Community.Ledger.Row314Shared32DirectPage0589
import Collatz.Community.Ledger.Row314Shared32DirectPage0602
import Collatz.Community.Ledger.Row314Shared32DirectPage0627
import Collatz.Community.Ledger.Row314Shared32DirectPage0661
import Collatz.Community.Ledger.Row314Shared32DirectPage0730
import Collatz.Community.Ledger.Row314Shared32DirectPage0777
import Collatz.Community.Ledger.Row314Shared32DirectPage0789
import Collatz.Community.Ledger.Row314Shared32DirectPage0893
import Collatz.Community.Ledger.Row314Shared32DirectPage0983
import Collatz.Community.Ledger.Row314Shared32DirectPage1024

namespace CollatzConjecture.Row314Shared32DirectJoin22
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector22_729 : Span 22 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 22 729
    Row314Shared32DirectPage0496.sector22_2187 Row314Shared32DirectPage0289.sector751_2187 Row314Shared32DirectPage0317.sector1480_2187
private theorem sector265_729 : Span 265 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 265 729
    Row314Shared32DirectPage0271.sector265_2187 Row314Shared32DirectPage0730.sector994_2187 Row314Shared32DirectPage0037.sector1723_2187
private theorem sector508_729 : Span 508 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 508 729
    Row314Shared32DirectPage0410.sector508_2187 Row314Shared32DirectPage0627.sector1237_2187 Row314Shared32DirectPage0495.sector1966_2187
private theorem sector22_243 : Span 22 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 22 243
    sector22_729 sector265_729 sector508_729
private theorem sector346_729 : Span 346 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 346 729
    Row314Shared32DirectPage0130.sector346_2187 Row314Shared32DirectPage0602.sector1075_2187 Row314Shared32DirectPage0474.sector1804_2187
private theorem sector589_2187 : Span 589 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 589 2187
    Row314Shared32DirectPage0589.sector589_6561 Row314Shared32DirectPage0661.sector2776_6561 Row314Shared32DirectPage0893.sector4963_6561
private theorem sector589_729 : Span 589 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 589 729
    sector589_2187 Row314Shared32DirectPage0314.sector1318_2187 Row314Shared32DirectPage0352.sector2047_2187
private theorem sector103_243 : Span 103 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 103 243
    Row314Shared32DirectPage0789.sector103_729 sector346_729 sector589_729
private theorem sector184_729 : Span 184 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 184 729
    Row314Shared32DirectPage0094.sector184_2187 Row314Shared32DirectPage0777.sector913_2187 Row314Shared32DirectPage0308.sector1642_2187
private theorem sector427_729 : Span 427 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 427 729
    Row314Shared32DirectPage1024.sector427_2187 Row314Shared32DirectPage0560.sector1156_2187 Row314Shared32DirectPage0983.sector1885_2187
private theorem sector184_243 : Span 184 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 184 243
    sector184_729 sector427_729 Row314Shared32DirectPage0251.sector670_729
theorem sector22_81 : Span 22 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 22 81
    sector22_243 sector103_243 sector184_243
#print axioms sector22_81
end CollatzConjecture.Row314Shared32DirectJoin22
