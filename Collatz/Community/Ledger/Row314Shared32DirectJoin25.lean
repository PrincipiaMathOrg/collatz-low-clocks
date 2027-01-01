import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0109
import Collatz.Community.Ledger.Row314Shared32DirectPage0128
import Collatz.Community.Ledger.Row314Shared32DirectPage0129
import Collatz.Community.Ledger.Row314Shared32DirectPage0172
import Collatz.Community.Ledger.Row314Shared32DirectPage0187
import Collatz.Community.Ledger.Row314Shared32DirectPage0201
import Collatz.Community.Ledger.Row314Shared32DirectPage0203
import Collatz.Community.Ledger.Row314Shared32DirectPage0253
import Collatz.Community.Ledger.Row314Shared32DirectPage0324
import Collatz.Community.Ledger.Row314Shared32DirectPage0413
import Collatz.Community.Ledger.Row314Shared32DirectPage0525
import Collatz.Community.Ledger.Row314Shared32DirectPage0530
import Collatz.Community.Ledger.Row314Shared32DirectPage0553
import Collatz.Community.Ledger.Row314Shared32DirectPage0562
import Collatz.Community.Ledger.Row314Shared32DirectPage0582
import Collatz.Community.Ledger.Row314Shared32DirectPage0618
import Collatz.Community.Ledger.Row314Shared32DirectPage0650
import Collatz.Community.Ledger.Row314Shared32DirectPage0656
import Collatz.Community.Ledger.Row314Shared32DirectPage0678
import Collatz.Community.Ledger.Row314Shared32DirectPage0686
import Collatz.Community.Ledger.Row314Shared32DirectPage0789
import Collatz.Community.Ledger.Row314Shared32DirectPage0796
import Collatz.Community.Ledger.Row314Shared32DirectPage0896
import Collatz.Community.Ledger.Row314Shared32DirectPage0915
import Collatz.Community.Ledger.Row314Shared32DirectPage0942
import Collatz.Community.Ledger.Row314Shared32DirectPage0946
import Collatz.Community.Ledger.Row314Shared32DirectPage0984
import Collatz.Community.Ledger.Row314Shared32DirectPage1007
import Collatz.Community.Ledger.Row314Shared32DirectPage1031
import Collatz.Community.Ledger.Row314Shared32DirectPage1032

namespace CollatzConjecture.Row314Shared32DirectJoin25
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector25_729 : Span 25 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 25 729
    Row314Shared32DirectPage0915.sector25_2187 Row314Shared32DirectPage0618.sector754_2187 Row314Shared32DirectPage0253.sector1483_2187
private theorem sector268_2187 : Span 268 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 268 2187
    Row314Shared32DirectPage0187.sector268_6561 Row314Shared32DirectPage0650.sector2455_6561 Row314Shared32DirectPage0896.sector4642_6561
private theorem sector268_729 : Span 268 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 268 729
    sector268_2187 Row314Shared32DirectPage0525.sector997_2187 Row314Shared32DirectPage0530.sector1726_2187
private theorem sector511_729 : Span 511 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 511 729
    Row314Shared32DirectPage0562.sector511_2187 Row314Shared32DirectPage0582.sector1240_2187 Row314Shared32DirectPage0789.sector1969_2187
private theorem sector25_243 : Span 25 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 25 243
    sector25_729 sector268_729 sector511_729
private theorem sector349_729 : Span 349 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 349 729
    Row314Shared32DirectPage0656.sector349_2187 Row314Shared32DirectPage1007.sector1078_2187 Row314Shared32DirectPage0984.sector1807_2187
private theorem sector592_729 : Span 592 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 592 729
    Row314Shared32DirectPage0129.sector592_2187 Row314Shared32DirectPage0796.sector1321_2187 Row314Shared32DirectPage0413.sector2050_2187
private theorem sector106_243 : Span 106 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 106 243
    Row314Shared32DirectPage0324.sector106_729 sector349_729 sector592_729
private theorem sector187_729 : Span 187 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 187 729
    Row314Shared32DirectPage0946.sector187_2187 Row314Shared32DirectPage0203.sector916_2187 Row314Shared32DirectPage1032.sector1645_2187
private theorem sector1159_2187 : Span 1159 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1159 2187
    Row314Shared32DirectPage0201.sector1159_6561 Row314Shared32DirectPage0553.sector3346_6561 Row314Shared32DirectPage0942.sector5533_6561
private theorem sector1888_2187 : Span 1888 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1888 2187
    Row314Shared32DirectPage0678.sector1888_6561 Row314Shared32DirectPage0686.sector4075_6561 Row314Shared32DirectPage0172.sector6262_6561
private theorem sector430_729 : Span 430 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 430 729
    Row314Shared32DirectPage0109.sector430_2187 sector1159_2187 sector1888_2187
private theorem sector673_729 : Span 673 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 673 729
    Row314Shared32DirectPage0128.sector673_2187 Row314Shared32DirectPage1031.sector1402_2187 Row314Shared32DirectPage1032.sector2131_2187
private theorem sector187_243 : Span 187 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 187 243
    sector187_729 sector430_729 sector673_729
theorem sector25_81 : Span 25 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 25 81
    sector25_243 sector106_243 sector187_243
#print axioms sector25_81
end CollatzConjecture.Row314Shared32DirectJoin25
