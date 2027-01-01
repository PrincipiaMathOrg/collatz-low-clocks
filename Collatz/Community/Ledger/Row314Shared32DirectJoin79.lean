import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0021
import Collatz.Community.Ledger.Row314Shared32DirectPage0093
import Collatz.Community.Ledger.Row314Shared32DirectPage0125
import Collatz.Community.Ledger.Row314Shared32DirectPage0245
import Collatz.Community.Ledger.Row314Shared32DirectPage0250
import Collatz.Community.Ledger.Row314Shared32DirectPage0328
import Collatz.Community.Ledger.Row314Shared32DirectPage0366
import Collatz.Community.Ledger.Row314Shared32DirectPage0396
import Collatz.Community.Ledger.Row314Shared32DirectPage0404
import Collatz.Community.Ledger.Row314Shared32DirectPage0454
import Collatz.Community.Ledger.Row314Shared32DirectPage0469
import Collatz.Community.Ledger.Row314Shared32DirectPage0523
import Collatz.Community.Ledger.Row314Shared32DirectPage0526
import Collatz.Community.Ledger.Row314Shared32DirectPage0545
import Collatz.Community.Ledger.Row314Shared32DirectPage0546
import Collatz.Community.Ledger.Row314Shared32DirectPage0561
import Collatz.Community.Ledger.Row314Shared32DirectPage0576
import Collatz.Community.Ledger.Row314Shared32DirectPage0599
import Collatz.Community.Ledger.Row314Shared32DirectPage0613
import Collatz.Community.Ledger.Row314Shared32DirectPage0617
import Collatz.Community.Ledger.Row314Shared32DirectPage0729
import Collatz.Community.Ledger.Row314Shared32DirectPage0857
import Collatz.Community.Ledger.Row314Shared32DirectPage0872
import Collatz.Community.Ledger.Row314Shared32DirectPage0879
import Collatz.Community.Ledger.Row314Shared32DirectPage0925
import Collatz.Community.Ledger.Row314Shared32DirectPage0934
import Collatz.Community.Ledger.Row314Shared32DirectPage0940
import Collatz.Community.Ledger.Row314Shared32DirectPage1062
import Collatz.Community.Ledger.Row314Shared32DirectPage1069

namespace CollatzConjecture.Row314Shared32DirectJoin79
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector79_729 : Span 79 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 79 729
    Row314Shared32DirectPage0125.sector79_2187 Row314Shared32DirectPage0404.sector808_2187 Row314Shared32DirectPage1062.sector1537_2187
private theorem sector1780_2187 : Span 1780 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1780 2187
    Row314Shared32DirectPage0872.sector1780_6561 Row314Shared32DirectPage0940.sector3967_6561 Row314Shared32DirectPage0617.sector6154_6561
private theorem sector322_729 : Span 322 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 322 729
    Row314Shared32DirectPage0328.sector322_2187 Row314Shared32DirectPage0925.sector1051_2187 sector1780_2187
private theorem sector565_729 : Span 565 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 565 729
    Row314Shared32DirectPage0613.sector565_2187 Row314Shared32DirectPage0093.sector1294_2187 Row314Shared32DirectPage0245.sector2023_2187
private theorem sector79_243 : Span 79 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 79 243
    sector79_729 sector322_729 sector565_729
private theorem sector160_729 : Span 160 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 160 729
    Row314Shared32DirectPage0396.sector160_2187 Row314Shared32DirectPage0454.sector889_2187 Row314Shared32DirectPage0599.sector1618_2187
private theorem sector403_729 : Span 403 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 403 729
    Row314Shared32DirectPage0021.sector403_2187 Row314Shared32DirectPage0879.sector1132_2187 Row314Shared32DirectPage0729.sector1861_2187
private theorem sector646_729 : Span 646 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 646 729
    Row314Shared32DirectPage0523.sector646_2187 Row314Shared32DirectPage0526.sector1375_2187 Row314Shared32DirectPage0934.sector2104_2187
private theorem sector160_243 : Span 160 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 160 243
    sector160_729 sector403_729 sector646_729
private theorem sector241_729 : Span 241 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 241 729
    Row314Shared32DirectPage0366.sector241_2187 Row314Shared32DirectPage0561.sector970_2187 Row314Shared32DirectPage0250.sector1699_2187
private theorem sector484_729 : Span 484 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 484 729
    Row314Shared32DirectPage1069.sector484_2187 Row314Shared32DirectPage0857.sector1213_2187 Row314Shared32DirectPage0576.sector1942_2187
private theorem sector727_729 : Span 727 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 727 729
    Row314Shared32DirectPage0545.sector727_2187 Row314Shared32DirectPage0469.sector1456_2187 Row314Shared32DirectPage0546.sector2185_2187
private theorem sector241_243 : Span 241 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 241 243
    sector241_729 sector484_729 sector727_729
theorem sector79_81 : Span 79 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 79 81
    sector79_243 sector160_243 sector241_243
#print axioms sector79_81
end CollatzConjecture.Row314Shared32DirectJoin79
