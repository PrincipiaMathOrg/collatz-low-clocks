import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0026
import Collatz.Community.Ledger.Row314Shared32DirectPage0119
import Collatz.Community.Ledger.Row314Shared32DirectPage0144
import Collatz.Community.Ledger.Row314Shared32DirectPage0148
import Collatz.Community.Ledger.Row314Shared32DirectPage0194
import Collatz.Community.Ledger.Row314Shared32DirectPage0239
import Collatz.Community.Ledger.Row314Shared32DirectPage0337
import Collatz.Community.Ledger.Row314Shared32DirectPage0354
import Collatz.Community.Ledger.Row314Shared32DirectPage0400
import Collatz.Community.Ledger.Row314Shared32DirectPage0432
import Collatz.Community.Ledger.Row314Shared32DirectPage0448
import Collatz.Community.Ledger.Row314Shared32DirectPage0475
import Collatz.Community.Ledger.Row314Shared32DirectPage0500
import Collatz.Community.Ledger.Row314Shared32DirectPage0555
import Collatz.Community.Ledger.Row314Shared32DirectPage0586
import Collatz.Community.Ledger.Row314Shared32DirectPage0623
import Collatz.Community.Ledger.Row314Shared32DirectPage0772
import Collatz.Community.Ledger.Row314Shared32DirectPage0811
import Collatz.Community.Ledger.Row314Shared32DirectPage0814
import Collatz.Community.Ledger.Row314Shared32DirectPage0829
import Collatz.Community.Ledger.Row314Shared32DirectPage1012
import Collatz.Community.Ledger.Row314Shared32DirectPage1059

namespace CollatzConjecture.Row314Shared32DirectJoin47
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector290_729 : Span 290 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 290 729
    Row314Shared32DirectPage0811.sector290_2187 Row314Shared32DirectPage0555.sector1019_2187 Row314Shared32DirectPage0772.sector1748_2187
private theorem sector533_729 : Span 533 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 533 729
    Row314Shared32DirectPage0586.sector533_2187 Row314Shared32DirectPage0144.sector1262_2187 Row314Shared32DirectPage0239.sector1991_2187
private theorem sector47_243 : Span 47 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 47 243
    Row314Shared32DirectPage0448.sector47_729 sector290_729 sector533_729
private theorem sector371_729 : Span 371 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 371 729
    Row314Shared32DirectPage1012.sector371_2187 Row314Shared32DirectPage1059.sector1100_2187 Row314Shared32DirectPage0475.sector1829_2187
private theorem sector614_729 : Span 614 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 614 729
    Row314Shared32DirectPage0400.sector614_2187 Row314Shared32DirectPage0623.sector1343_2187 Row314Shared32DirectPage0119.sector2072_2187
private theorem sector128_243 : Span 128 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 128 243
    Row314Shared32DirectPage0194.sector128_729 sector371_729 sector614_729
private theorem sector452_729 : Span 452 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 452 729
    Row314Shared32DirectPage0148.sector452_2187 Row314Shared32DirectPage0354.sector1181_2187 Row314Shared32DirectPage0144.sector1910_2187
private theorem sector1424_2187 : Span 1424 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1424 2187
    Row314Shared32DirectPage0500.sector1424_6561 Row314Shared32DirectPage0432.sector3611_6561 Row314Shared32DirectPage0814.sector5798_6561
private theorem sector695_729 : Span 695 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 695 729
    Row314Shared32DirectPage0337.sector695_2187 sector1424_2187 Row314Shared32DirectPage0829.sector2153_2187
private theorem sector209_243 : Span 209 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 209 243
    Row314Shared32DirectPage0026.sector209_729 sector452_729 sector695_729
theorem sector47_81 : Span 47 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 47 81
    sector47_243 sector128_243 sector209_243
#print axioms sector47_81
end CollatzConjecture.Row314Shared32DirectJoin47
