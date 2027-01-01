import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0013
import Collatz.Community.Ledger.Row314Shared32DirectPage0029
import Collatz.Community.Ledger.Row314Shared32DirectPage0070
import Collatz.Community.Ledger.Row314Shared32DirectPage0095
import Collatz.Community.Ledger.Row314Shared32DirectPage0157
import Collatz.Community.Ledger.Row314Shared32DirectPage0185
import Collatz.Community.Ledger.Row314Shared32DirectPage0233
import Collatz.Community.Ledger.Row314Shared32DirectPage0249
import Collatz.Community.Ledger.Row314Shared32DirectPage0276
import Collatz.Community.Ledger.Row314Shared32DirectPage0284
import Collatz.Community.Ledger.Row314Shared32DirectPage0340
import Collatz.Community.Ledger.Row314Shared32DirectPage0403
import Collatz.Community.Ledger.Row314Shared32DirectPage0482
import Collatz.Community.Ledger.Row314Shared32DirectPage0505
import Collatz.Community.Ledger.Row314Shared32DirectPage0548
import Collatz.Community.Ledger.Row314Shared32DirectPage0610
import Collatz.Community.Ledger.Row314Shared32DirectPage0620
import Collatz.Community.Ledger.Row314Shared32DirectPage0625
import Collatz.Community.Ledger.Row314Shared32DirectPage0633
import Collatz.Community.Ledger.Row314Shared32DirectPage0638
import Collatz.Community.Ledger.Row314Shared32DirectPage0660
import Collatz.Community.Ledger.Row314Shared32DirectPage0697
import Collatz.Community.Ledger.Row314Shared32DirectPage0701
import Collatz.Community.Ledger.Row314Shared32DirectPage0741
import Collatz.Community.Ledger.Row314Shared32DirectPage0768
import Collatz.Community.Ledger.Row314Shared32DirectPage0799
import Collatz.Community.Ledger.Row314Shared32DirectPage0802
import Collatz.Community.Ledger.Row314Shared32DirectPage0817
import Collatz.Community.Ledger.Row314Shared32DirectPage0818
import Collatz.Community.Ledger.Row314Shared32DirectPage0830
import Collatz.Community.Ledger.Row314Shared32DirectPage0840
import Collatz.Community.Ledger.Row314Shared32DirectPage0872
import Collatz.Community.Ledger.Row314Shared32DirectPage0927
import Collatz.Community.Ledger.Row314Shared32DirectPage0946
import Collatz.Community.Ledger.Row314Shared32DirectPage0962
import Collatz.Community.Ledger.Row314Shared32DirectPage0969
import Collatz.Community.Ledger.Row314Shared32DirectPage0970
import Collatz.Community.Ledger.Row314Shared32DirectPage0978
import Collatz.Community.Ledger.Row314Shared32DirectPage1051

namespace CollatzConjecture.Row314Shared32DirectJoin78
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector78_729 : Span 78 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 78 729
    Row314Shared32DirectPage0610.sector78_2187 Row314Shared32DirectPage0505.sector807_2187 Row314Shared32DirectPage0625.sector1536_2187
private theorem sector321_2187 : Span 321 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 321 2187
    Row314Shared32DirectPage0701.sector321_6561 Row314Shared32DirectPage0620.sector2508_6561 Row314Shared32DirectPage0095.sector4695_6561
private theorem sector321_729 : Span 321 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 321 729
    sector321_2187 Row314Shared32DirectPage0697.sector1050_2187 Row314Shared32DirectPage0276.sector1779_2187
private theorem sector564_729 : Span 564 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 564 729
    Row314Shared32DirectPage0185.sector564_2187 Row314Shared32DirectPage0817.sector1293_2187 Row314Shared32DirectPage0768.sector2022_2187
private theorem sector78_243 : Span 78 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 78 243
    sector78_729 sector321_729 sector564_729
private theorem sector1617_2187 : Span 1617 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1617 2187
    Row314Shared32DirectPage0233.sector1617_6561 Row314Shared32DirectPage0978.sector3804_6561 Row314Shared32DirectPage0970.sector5991_6561
private theorem sector159_729 : Span 159 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 159 729
    Row314Shared32DirectPage0029.sector159_2187 Row314Shared32DirectPage0157.sector888_2187 sector1617_2187
private theorem sector1860_2187 : Span 1860 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1860 2187
    Row314Shared32DirectPage0872.sector1860_6561 Row314Shared32DirectPage0660.sector4047_6561 Row314Shared32DirectPage0840.sector6234_6561
private theorem sector402_729 : Span 402 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 402 729
    Row314Shared32DirectPage0070.sector402_2187 Row314Shared32DirectPage0927.sector1131_2187 sector1860_2187
private theorem sector645_729 : Span 645 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 645 729
    Row314Shared32DirectPage0013.sector645_2187 Row314Shared32DirectPage0249.sector1374_2187 Row314Shared32DirectPage0638.sector2103_2187
private theorem sector159_243 : Span 159 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 159 243
    sector159_729 sector402_729 sector645_729
private theorem sector240_2187 : Span 240 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 240 2187
    Row314Shared32DirectPage0830.sector240_6561 Row314Shared32DirectPage0284.sector2427_6561 Row314Shared32DirectPage0633.sector4614_6561
private theorem sector240_729 : Span 240 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 240 729
    sector240_2187 Row314Shared32DirectPage0403.sector969_2187 Row314Shared32DirectPage0962.sector1698_2187
private theorem sector1212_2187 : Span 1212 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1212 2187
    Row314Shared32DirectPage0818.sector1212_6561 Row314Shared32DirectPage0340.sector3399_6561 Row314Shared32DirectPage0969.sector5586_6561
private theorem sector1941_2187 : Span 1941 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1941 2187
    Row314Shared32DirectPage0548.sector1941_6561 Row314Shared32DirectPage1051.sector4128_6561 Row314Shared32DirectPage0946.sector6315_6561
private theorem sector483_729 : Span 483 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 483 729
    Row314Shared32DirectPage0482.sector483_2187 sector1212_2187 sector1941_2187
private theorem sector726_729 : Span 726 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 726 729
    Row314Shared32DirectPage0802.sector726_2187 Row314Shared32DirectPage0799.sector1455_2187 Row314Shared32DirectPage0741.sector2184_2187
private theorem sector240_243 : Span 240 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 240 243
    sector240_729 sector483_729 sector726_729
theorem sector78_81 : Span 78 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 78 81
    sector78_243 sector159_243 sector240_243
#print axioms sector78_81
end CollatzConjecture.Row314Shared32DirectJoin78
