import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0014
import Collatz.Community.Ledger.Row314Shared32DirectPage0039
import Collatz.Community.Ledger.Row314Shared32DirectPage0085
import Collatz.Community.Ledger.Row314Shared32DirectPage0099
import Collatz.Community.Ledger.Row314Shared32DirectPage0113
import Collatz.Community.Ledger.Row314Shared32DirectPage0117
import Collatz.Community.Ledger.Row314Shared32DirectPage0154
import Collatz.Community.Ledger.Row314Shared32DirectPage0159
import Collatz.Community.Ledger.Row314Shared32DirectPage0177
import Collatz.Community.Ledger.Row314Shared32DirectPage0199
import Collatz.Community.Ledger.Row314Shared32DirectPage0213
import Collatz.Community.Ledger.Row314Shared32DirectPage0227
import Collatz.Community.Ledger.Row314Shared32DirectPage0244
import Collatz.Community.Ledger.Row314Shared32DirectPage0319
import Collatz.Community.Ledger.Row314Shared32DirectPage0373
import Collatz.Community.Ledger.Row314Shared32DirectPage0493
import Collatz.Community.Ledger.Row314Shared32DirectPage0612
import Collatz.Community.Ledger.Row314Shared32DirectPage0725
import Collatz.Community.Ledger.Row314Shared32DirectPage0782
import Collatz.Community.Ledger.Row314Shared32DirectPage0801
import Collatz.Community.Ledger.Row314Shared32DirectPage0816
import Collatz.Community.Ledger.Row314Shared32DirectPage0819
import Collatz.Community.Ledger.Row314Shared32DirectPage0905
import Collatz.Community.Ledger.Row314Shared32DirectPage0959
import Collatz.Community.Ledger.Row314Shared32DirectPage1026

namespace CollatzConjecture.Row314Shared32DirectJoin06
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector6_729 : Span 6 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 6 729
    Row314Shared32DirectPage0039.sector6_2187 Row314Shared32DirectPage0319.sector735_2187 Row314Shared32DirectPage0227.sector1464_2187
private theorem sector249_729 : Span 249 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 249 729
    Row314Shared32DirectPage0493.sector249_2187 Row314Shared32DirectPage0819.sector978_2187 Row314Shared32DirectPage0801.sector1707_2187
private theorem sector492_729 : Span 492 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 492 729
    Row314Shared32DirectPage0612.sector492_2187 Row314Shared32DirectPage0213.sector1221_2187 Row314Shared32DirectPage0177.sector1950_2187
private theorem sector6_243 : Span 6 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 6 243
    sector6_729 sector249_729 sector492_729
private theorem sector87_729 : Span 87 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 87 729
    Row314Shared32DirectPage0099.sector87_2187 Row314Shared32DirectPage0959.sector816_2187 Row314Shared32DirectPage0725.sector1545_2187
private theorem sector330_729 : Span 330 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 330 729
    Row314Shared32DirectPage0014.sector330_2187 Row314Shared32DirectPage0373.sector1059_2187 Row314Shared32DirectPage0905.sector1788_2187
private theorem sector87_243 : Span 87 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 87 243
    sector87_729 sector330_729 Row314Shared32DirectPage0199.sector573_729
private theorem sector168_729 : Span 168 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 168 729
    Row314Shared32DirectPage0244.sector168_2187 Row314Shared32DirectPage0113.sector897_2187 Row314Shared32DirectPage0117.sector1626_2187
private theorem sector411_729 : Span 411 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 411 729
    Row314Shared32DirectPage0782.sector411_2187 Row314Shared32DirectPage0159.sector1140_2187 Row314Shared32DirectPage1026.sector1869_2187
private theorem sector654_729 : Span 654 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 654 729
    Row314Shared32DirectPage0816.sector654_2187 Row314Shared32DirectPage0154.sector1383_2187 Row314Shared32DirectPage0085.sector2112_2187
private theorem sector168_243 : Span 168 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 168 243
    sector168_729 sector411_729 sector654_729
theorem sector6_81 : Span 6 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 6 81
    sector6_243 sector87_243 sector168_243
#print axioms sector6_81
end CollatzConjecture.Row314Shared32DirectJoin06
