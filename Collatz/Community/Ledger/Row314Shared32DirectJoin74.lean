import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0018
import Collatz.Community.Ledger.Row314Shared32DirectPage0028
import Collatz.Community.Ledger.Row314Shared32DirectPage0090
import Collatz.Community.Ledger.Row314Shared32DirectPage0110
import Collatz.Community.Ledger.Row314Shared32DirectPage0151
import Collatz.Community.Ledger.Row314Shared32DirectPage0171
import Collatz.Community.Ledger.Row314Shared32DirectPage0287
import Collatz.Community.Ledger.Row314Shared32DirectPage0293
import Collatz.Community.Ledger.Row314Shared32DirectPage0345
import Collatz.Community.Ledger.Row314Shared32DirectPage0375
import Collatz.Community.Ledger.Row314Shared32DirectPage0414
import Collatz.Community.Ledger.Row314Shared32DirectPage0431
import Collatz.Community.Ledger.Row314Shared32DirectPage0470
import Collatz.Community.Ledger.Row314Shared32DirectPage0502
import Collatz.Community.Ledger.Row314Shared32DirectPage0515
import Collatz.Community.Ledger.Row314Shared32DirectPage0521
import Collatz.Community.Ledger.Row314Shared32DirectPage0534
import Collatz.Community.Ledger.Row314Shared32DirectPage0549
import Collatz.Community.Ledger.Row314Shared32DirectPage0638
import Collatz.Community.Ledger.Row314Shared32DirectPage0653
import Collatz.Community.Ledger.Row314Shared32DirectPage0694
import Collatz.Community.Ledger.Row314Shared32DirectPage0696
import Collatz.Community.Ledger.Row314Shared32DirectPage0751
import Collatz.Community.Ledger.Row314Shared32DirectPage0814
import Collatz.Community.Ledger.Row314Shared32DirectPage0817
import Collatz.Community.Ledger.Row314Shared32DirectPage0820
import Collatz.Community.Ledger.Row314Shared32DirectPage0823
import Collatz.Community.Ledger.Row314Shared32DirectPage0844
import Collatz.Community.Ledger.Row314Shared32DirectPage0847
import Collatz.Community.Ledger.Row314Shared32DirectPage0904
import Collatz.Community.Ledger.Row314Shared32DirectPage0908
import Collatz.Community.Ledger.Row314Shared32DirectPage0909
import Collatz.Community.Ledger.Row314Shared32DirectPage0947
import Collatz.Community.Ledger.Row314Shared32DirectPage0980
import Collatz.Community.Ledger.Row314Shared32DirectPage1005

namespace CollatzConjecture.Row314Shared32DirectJoin74
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector74_729 : Span 74 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 74 729
    Row314Shared32DirectPage0515.sector74_2187 Row314Shared32DirectPage0090.sector803_2187 Row314Shared32DirectPage0823.sector1532_2187
private theorem sector317_2187 : Span 317 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 317 2187
    Row314Shared32DirectPage0287.sector317_6561 Row314Shared32DirectPage0151.sector2504_6561 Row314Shared32DirectPage0534.sector4691_6561
private theorem sector1046_2187 : Span 1046 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1046 2187
    Row314Shared32DirectPage0521.sector1046_6561 Row314Shared32DirectPage0694.sector3233_6561 Row314Shared32DirectPage0414.sector5420_6561
private theorem sector317_729 : Span 317 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 317 729
    sector317_2187 sector1046_2187 Row314Shared32DirectPage0293.sector1775_2187
private theorem sector2018_2187 : Span 2018 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 2018 2187
    Row314Shared32DirectPage0817.sector2018_6561 Row314Shared32DirectPage0814.sector4205_6561 Row314Shared32DirectPage0549.sector6392_6561
private theorem sector560_729 : Span 560 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 560 729
    Row314Shared32DirectPage0171.sector560_2187 Row314Shared32DirectPage1005.sector1289_2187 sector2018_2187
private theorem sector74_243 : Span 74 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 74 243
    sector74_729 sector317_729 sector560_729
private theorem sector1613_2187 : Span 1613 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1613 2187
    Row314Shared32DirectPage0653.sector1613_6561 Row314Shared32DirectPage0502.sector3800_6561 Row314Shared32DirectPage0947.sector5987_6561
private theorem sector155_729 : Span 155 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 155 729
    Row314Shared32DirectPage0028.sector155_2187 Row314Shared32DirectPage0844.sector884_2187 sector1613_2187
private theorem sector398_729 : Span 398 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 398 729
    Row314Shared32DirectPage0638.sector398_2187 Row314Shared32DirectPage0909.sector1127_2187 Row314Shared32DirectPage0751.sector1856_2187
private theorem sector2099_2187 : Span 2099 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 2099 2187
    Row314Shared32DirectPage0847.sector2099_6561 Row314Shared32DirectPage0820.sector4286_6561 Row314Shared32DirectPage0696.sector6473_6561
private theorem sector641_729 : Span 641 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 641 729
    Row314Shared32DirectPage0345.sector641_2187 Row314Shared32DirectPage0375.sector1370_2187 sector2099_2187
private theorem sector155_243 : Span 155 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 155 243
    sector155_729 sector398_729 sector641_729
private theorem sector479_729 : Span 479 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 479 729
    Row314Shared32DirectPage0110.sector479_2187 Row314Shared32DirectPage0908.sector1208_2187 Row314Shared32DirectPage0904.sector1937_2187
private theorem sector722_729 : Span 722 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 722 729
    Row314Shared32DirectPage0431.sector722_2187 Row314Shared32DirectPage0470.sector1451_2187 Row314Shared32DirectPage0980.sector2180_2187
private theorem sector236_243 : Span 236 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 236 243
    Row314Shared32DirectPage0018.sector236_729 sector479_729 sector722_729
theorem sector74_81 : Span 74 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 74 81
    sector74_243 sector155_243 sector236_243
#print axioms sector74_81
end CollatzConjecture.Row314Shared32DirectJoin74
