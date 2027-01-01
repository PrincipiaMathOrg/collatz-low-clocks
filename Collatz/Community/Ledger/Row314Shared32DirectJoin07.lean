import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0156
import Collatz.Community.Ledger.Row314Shared32DirectPage0303
import Collatz.Community.Ledger.Row314Shared32DirectPage0316
import Collatz.Community.Ledger.Row314Shared32DirectPage0371
import Collatz.Community.Ledger.Row314Shared32DirectPage0397
import Collatz.Community.Ledger.Row314Shared32DirectPage0435
import Collatz.Community.Ledger.Row314Shared32DirectPage0506
import Collatz.Community.Ledger.Row314Shared32DirectPage0529
import Collatz.Community.Ledger.Row314Shared32DirectPage0557
import Collatz.Community.Ledger.Row314Shared32DirectPage0600
import Collatz.Community.Ledger.Row314Shared32DirectPage0612
import Collatz.Community.Ledger.Row314Shared32DirectPage0673
import Collatz.Community.Ledger.Row314Shared32DirectPage0698
import Collatz.Community.Ledger.Row314Shared32DirectPage0704
import Collatz.Community.Ledger.Row314Shared32DirectPage0735
import Collatz.Community.Ledger.Row314Shared32DirectPage0736
import Collatz.Community.Ledger.Row314Shared32DirectPage0743
import Collatz.Community.Ledger.Row314Shared32DirectPage0808
import Collatz.Community.Ledger.Row314Shared32DirectPage0820
import Collatz.Community.Ledger.Row314Shared32DirectPage0824
import Collatz.Community.Ledger.Row314Shared32DirectPage0836
import Collatz.Community.Ledger.Row314Shared32DirectPage0894
import Collatz.Community.Ledger.Row314Shared32DirectPage0917
import Collatz.Community.Ledger.Row314Shared32DirectPage0949
import Collatz.Community.Ledger.Row314Shared32DirectPage0964
import Collatz.Community.Ledger.Row314Shared32DirectPage0969
import Collatz.Community.Ledger.Row314Shared32DirectPage0988
import Collatz.Community.Ledger.Row314Shared32DirectPage1028
import Collatz.Community.Ledger.Row314Shared32DirectPage1056

namespace CollatzConjecture.Row314Shared32DirectJoin07
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector7_729 : Span 7 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 7 729
    Row314Shared32DirectPage0969.sector7_2187 Row314Shared32DirectPage0156.sector736_2187 Row314Shared32DirectPage0600.sector1465_2187
private theorem sector250_729 : Span 250 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 250 729
    Row314Shared32DirectPage0949.sector250_2187 Row314Shared32DirectPage0506.sector979_2187 Row314Shared32DirectPage0529.sector1708_2187
private theorem sector1222_2187 : Span 1222 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1222 2187
    Row314Shared32DirectPage0316.sector1222_6561 Row314Shared32DirectPage0735.sector3409_6561 Row314Shared32DirectPage0808.sector5596_6561
private theorem sector493_729 : Span 493 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 493 729
    Row314Shared32DirectPage0612.sector493_2187 sector1222_2187 Row314Shared32DirectPage0673.sector1951_2187
private theorem sector7_243 : Span 7 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 7 243
    sector7_729 sector250_729 sector493_729
private theorem sector817_2187 : Span 817 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 817 2187
    Row314Shared32DirectPage0988.sector817_6561 Row314Shared32DirectPage0836.sector3004_6561 Row314Shared32DirectPage0736.sector5191_6561
private theorem sector88_729 : Span 88 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 88 729
    Row314Shared32DirectPage0397.sector88_2187 sector817_2187 Row314Shared32DirectPage0557.sector1546_2187
private theorem sector331_729 : Span 331 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 331 729
    Row314Shared32DirectPage0435.sector331_2187 Row314Shared32DirectPage0698.sector1060_2187 Row314Shared32DirectPage0704.sector1789_2187
private theorem sector88_243 : Span 88 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 88 243
    sector88_729 sector331_729 Row314Shared32DirectPage0917.sector574_729
private theorem sector412_729 : Span 412 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 412 729
    Row314Shared32DirectPage0964.sector412_2187 Row314Shared32DirectPage0303.sector1141_2187 Row314Shared32DirectPage0824.sector1870_2187
private theorem sector655_2187 : Span 655 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 655 2187
    Row314Shared32DirectPage1056.sector655_6561 Row314Shared32DirectPage0371.sector2842_6561 Row314Shared32DirectPage1028.sector5029_6561
private theorem sector655_729 : Span 655 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 655 729
    sector655_2187 Row314Shared32DirectPage0820.sector1384_2187 Row314Shared32DirectPage0743.sector2113_2187
private theorem sector169_243 : Span 169 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 169 243
    Row314Shared32DirectPage0894.sector169_729 sector412_729 sector655_729
theorem sector7_81 : Span 7 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 7 81
    sector7_243 sector88_243 sector169_243
#print axioms sector7_81
end CollatzConjecture.Row314Shared32DirectJoin07
