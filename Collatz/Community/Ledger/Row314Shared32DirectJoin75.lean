import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0074
import Collatz.Community.Ledger.Row314Shared32DirectPage0086
import Collatz.Community.Ledger.Row314Shared32DirectPage0241
import Collatz.Community.Ledger.Row314Shared32DirectPage0244
import Collatz.Community.Ledger.Row314Shared32DirectPage0289
import Collatz.Community.Ledger.Row314Shared32DirectPage0394
import Collatz.Community.Ledger.Row314Shared32DirectPage0406
import Collatz.Community.Ledger.Row314Shared32DirectPage0422
import Collatz.Community.Ledger.Row314Shared32DirectPage0454
import Collatz.Community.Ledger.Row314Shared32DirectPage0594
import Collatz.Community.Ledger.Row314Shared32DirectPage0615
import Collatz.Community.Ledger.Row314Shared32DirectPage0648
import Collatz.Community.Ledger.Row314Shared32DirectPage0701
import Collatz.Community.Ledger.Row314Shared32DirectPage0762
import Collatz.Community.Ledger.Row314Shared32DirectPage0771
import Collatz.Community.Ledger.Row314Shared32DirectPage0781
import Collatz.Community.Ledger.Row314Shared32DirectPage0859
import Collatz.Community.Ledger.Row314Shared32DirectPage0965
import Collatz.Community.Ledger.Row314Shared32DirectPage0987
import Collatz.Community.Ledger.Row314Shared32DirectPage1004
import Collatz.Community.Ledger.Row314Shared32DirectPage1060

namespace CollatzConjecture.Row314Shared32DirectJoin75
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector318_729 : Span 318 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 318 729
    Row314Shared32DirectPage0615.sector318_2187 Row314Shared32DirectPage0859.sector1047_2187 Row314Shared32DirectPage1060.sector1776_2187
private theorem sector561_729 : Span 561 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 561 729
    Row314Shared32DirectPage0394.sector561_2187 Row314Shared32DirectPage0987.sector1290_2187 Row314Shared32DirectPage0648.sector2019_2187
private theorem sector75_243 : Span 75 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 75 243
    Row314Shared32DirectPage0086.sector75_729 sector318_729 sector561_729
private theorem sector399_729 : Span 399 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 399 729
    Row314Shared32DirectPage0965.sector399_2187 Row314Shared32DirectPage1004.sector1128_2187 Row314Shared32DirectPage0771.sector1857_2187
private theorem sector642_729 : Span 642 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 642 729
    Row314Shared32DirectPage0781.sector642_2187 Row314Shared32DirectPage0701.sector1371_2187 Row314Shared32DirectPage0244.sector2100_2187
private theorem sector156_243 : Span 156 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 156 243
    Row314Shared32DirectPage0762.sector156_729 sector399_729 sector642_729
private theorem sector480_729 : Span 480 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 480 729
    Row314Shared32DirectPage0241.sector480_2187 Row314Shared32DirectPage0422.sector1209_2187 Row314Shared32DirectPage0454.sector1938_2187
private theorem sector723_729 : Span 723 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 723 729
    Row314Shared32DirectPage0406.sector723_2187 Row314Shared32DirectPage0289.sector1452_2187 Row314Shared32DirectPage0074.sector2181_2187
private theorem sector237_243 : Span 237 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 237 243
    Row314Shared32DirectPage0594.sector237_729 sector480_729 sector723_729
theorem sector75_81 : Span 75 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 75 81
    sector75_243 sector156_243 sector237_243
#print axioms sector75_81
end CollatzConjecture.Row314Shared32DirectJoin75
