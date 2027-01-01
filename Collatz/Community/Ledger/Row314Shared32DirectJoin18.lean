import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0011
import Collatz.Community.Ledger.Row314Shared32DirectPage0105
import Collatz.Community.Ledger.Row314Shared32DirectPage0180
import Collatz.Community.Ledger.Row314Shared32DirectPage0207
import Collatz.Community.Ledger.Row314Shared32DirectPage0217
import Collatz.Community.Ledger.Row314Shared32DirectPage0300
import Collatz.Community.Ledger.Row314Shared32DirectPage0305
import Collatz.Community.Ledger.Row314Shared32DirectPage0322
import Collatz.Community.Ledger.Row314Shared32DirectPage0356
import Collatz.Community.Ledger.Row314Shared32DirectPage0398
import Collatz.Community.Ledger.Row314Shared32DirectPage0429
import Collatz.Community.Ledger.Row314Shared32DirectPage0466
import Collatz.Community.Ledger.Row314Shared32DirectPage0475
import Collatz.Community.Ledger.Row314Shared32DirectPage0531
import Collatz.Community.Ledger.Row314Shared32DirectPage0537
import Collatz.Community.Ledger.Row314Shared32DirectPage0640
import Collatz.Community.Ledger.Row314Shared32DirectPage0662
import Collatz.Community.Ledger.Row314Shared32DirectPage0710
import Collatz.Community.Ledger.Row314Shared32DirectPage0745
import Collatz.Community.Ledger.Row314Shared32DirectPage0774
import Collatz.Community.Ledger.Row314Shared32DirectPage0850
import Collatz.Community.Ledger.Row314Shared32DirectPage0862
import Collatz.Community.Ledger.Row314Shared32DirectPage1034
import Collatz.Community.Ledger.Row314Shared32DirectPage1050
import Collatz.Community.Ledger.Row314Shared32DirectPage1064

namespace CollatzConjecture.Row314Shared32DirectJoin18
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector18_729 : Span 18 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 18 729
    Row314Shared32DirectPage0322.sector18_2187 Row314Shared32DirectPage0475.sector747_2187 Row314Shared32DirectPage1064.sector1476_2187
private theorem sector261_729 : Span 261 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 261 729
    Row314Shared32DirectPage0537.sector261_2187 Row314Shared32DirectPage0011.sector990_2187 Row314Shared32DirectPage1034.sector1719_2187
private theorem sector18_243 : Span 18 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 18 243
    sector18_729 sector261_729 Row314Shared32DirectPage0466.sector504_729
private theorem sector99_729 : Span 99 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 99 729
    Row314Shared32DirectPage0207.sector99_2187 Row314Shared32DirectPage0640.sector828_2187 Row314Shared32DirectPage0774.sector1557_2187
private theorem sector342_729 : Span 342 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 342 729
    Row314Shared32DirectPage0217.sector342_2187 Row314Shared32DirectPage0429.sector1071_2187 Row314Shared32DirectPage0531.sector1800_2187
private theorem sector99_243 : Span 99 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 99 243
    sector99_729 sector342_729 Row314Shared32DirectPage0398.sector585_729
private theorem sector180_2187 : Span 180 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 180 2187
    Row314Shared32DirectPage0850.sector180_6561 Row314Shared32DirectPage0662.sector2367_6561 Row314Shared32DirectPage1050.sector4554_6561
private theorem sector180_729 : Span 180 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 180 729
    sector180_2187 Row314Shared32DirectPage0356.sector909_2187 Row314Shared32DirectPage0745.sector1638_2187
private theorem sector423_729 : Span 423 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 423 729
    Row314Shared32DirectPage0300.sector423_2187 Row314Shared32DirectPage0710.sector1152_2187 Row314Shared32DirectPage0105.sector1881_2187
private theorem sector666_729 : Span 666 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 666 729
    Row314Shared32DirectPage0862.sector666_2187 Row314Shared32DirectPage0305.sector1395_2187 Row314Shared32DirectPage0180.sector2124_2187
private theorem sector180_243 : Span 180 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 180 243
    sector180_729 sector423_729 sector666_729
theorem sector18_81 : Span 18 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 18 81
    sector18_243 sector99_243 sector180_243
#print axioms sector18_81
end CollatzConjecture.Row314Shared32DirectJoin18
