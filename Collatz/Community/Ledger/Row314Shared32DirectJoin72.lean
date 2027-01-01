import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0008
import Collatz.Community.Ledger.Row314Shared32DirectPage0025
import Collatz.Community.Ledger.Row314Shared32DirectPage0061
import Collatz.Community.Ledger.Row314Shared32DirectPage0103
import Collatz.Community.Ledger.Row314Shared32DirectPage0188
import Collatz.Community.Ledger.Row314Shared32DirectPage0205
import Collatz.Community.Ledger.Row314Shared32DirectPage0240
import Collatz.Community.Ledger.Row314Shared32DirectPage0306
import Collatz.Community.Ledger.Row314Shared32DirectPage0382
import Collatz.Community.Ledger.Row314Shared32DirectPage0412
import Collatz.Community.Ledger.Row314Shared32DirectPage0426
import Collatz.Community.Ledger.Row314Shared32DirectPage0449
import Collatz.Community.Ledger.Row314Shared32DirectPage0472
import Collatz.Community.Ledger.Row314Shared32DirectPage0478
import Collatz.Community.Ledger.Row314Shared32DirectPage0511
import Collatz.Community.Ledger.Row314Shared32DirectPage0554
import Collatz.Community.Ledger.Row314Shared32DirectPage0559
import Collatz.Community.Ledger.Row314Shared32DirectPage0572
import Collatz.Community.Ledger.Row314Shared32DirectPage0575
import Collatz.Community.Ledger.Row314Shared32DirectPage0668
import Collatz.Community.Ledger.Row314Shared32DirectPage0680
import Collatz.Community.Ledger.Row314Shared32DirectPage0712
import Collatz.Community.Ledger.Row314Shared32DirectPage0740
import Collatz.Community.Ledger.Row314Shared32DirectPage0747
import Collatz.Community.Ledger.Row314Shared32DirectPage0785
import Collatz.Community.Ledger.Row314Shared32DirectPage0894
import Collatz.Community.Ledger.Row314Shared32DirectPage0972
import Collatz.Community.Ledger.Row314Shared32DirectPage1011
import Collatz.Community.Ledger.Row314Shared32DirectPage1039

namespace CollatzConjecture.Row314Shared32DirectJoin72
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector801_2187 : Span 801 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 801 2187
    Row314Shared32DirectPage0205.sector801_6561 Row314Shared32DirectPage0680.sector2988_6561 Row314Shared32DirectPage0449.sector5175_6561
private theorem sector72_729 : Span 72 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 72 729
    Row314Shared32DirectPage0061.sector72_2187 sector801_2187 Row314Shared32DirectPage0306.sector1530_2187
private theorem sector315_729 : Span 315 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 315 729
    Row314Shared32DirectPage0572.sector315_2187 Row314Shared32DirectPage0747.sector1044_2187 Row314Shared32DirectPage1011.sector1773_2187
private theorem sector558_2187 : Span 558 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 558 2187
    Row314Shared32DirectPage0740.sector558_6561 Row314Shared32DirectPage0382.sector2745_6561 Row314Shared32DirectPage0894.sector4932_6561
private theorem sector558_729 : Span 558 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 558 729
    sector558_2187 Row314Shared32DirectPage0668.sector1287_2187 Row314Shared32DirectPage0412.sector2016_2187
private theorem sector72_243 : Span 72 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 72 243
    sector72_729 sector315_729 sector558_729
private theorem sector396_729 : Span 396 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 396 729
    Row314Shared32DirectPage0478.sector396_2187 Row314Shared32DirectPage0188.sector1125_2187 Row314Shared32DirectPage0511.sector1854_2187
private theorem sector639_2187 : Span 639 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 639 2187
    Row314Shared32DirectPage1039.sector639_6561 Row314Shared32DirectPage0712.sector2826_6561 Row314Shared32DirectPage0103.sector5013_6561
private theorem sector639_729 : Span 639 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 639 729
    sector639_2187 Row314Shared32DirectPage0025.sector1368_2187 Row314Shared32DirectPage0240.sector2097_2187
private theorem sector153_243 : Span 153 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 153 243
    Row314Shared32DirectPage0008.sector153_729 sector396_729 sector639_729
private theorem sector234_729 : Span 234 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 234 729
    Row314Shared32DirectPage0785.sector234_2187 Row314Shared32DirectPage0554.sector963_2187 Row314Shared32DirectPage0426.sector1692_2187
private theorem sector477_729 : Span 477 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 477 729
    Row314Shared32DirectPage0575.sector477_2187 Row314Shared32DirectPage0472.sector1206_2187 Row314Shared32DirectPage0559.sector1935_2187
private theorem sector234_243 : Span 234 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 234 243
    sector234_729 sector477_729 Row314Shared32DirectPage0972.sector720_729
theorem sector72_81 : Span 72 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 72 81
    sector72_243 sector153_243 sector234_243
#print axioms sector72_81
end CollatzConjecture.Row314Shared32DirectJoin72
