import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0117
import Collatz.Community.Ledger.Row314Shared32DirectPage0121
import Collatz.Community.Ledger.Row314Shared32DirectPage0226
import Collatz.Community.Ledger.Row314Shared32DirectPage0232
import Collatz.Community.Ledger.Row314Shared32DirectPage0256
import Collatz.Community.Ledger.Row314Shared32DirectPage0259
import Collatz.Community.Ledger.Row314Shared32DirectPage0265
import Collatz.Community.Ledger.Row314Shared32DirectPage0292
import Collatz.Community.Ledger.Row314Shared32DirectPage0395
import Collatz.Community.Ledger.Row314Shared32DirectPage0415
import Collatz.Community.Ledger.Row314Shared32DirectPage0436
import Collatz.Community.Ledger.Row314Shared32DirectPage0482
import Collatz.Community.Ledger.Row314Shared32DirectPage0497
import Collatz.Community.Ledger.Row314Shared32DirectPage0528
import Collatz.Community.Ledger.Row314Shared32DirectPage0550
import Collatz.Community.Ledger.Row314Shared32DirectPage0652
import Collatz.Community.Ledger.Row314Shared32DirectPage0667
import Collatz.Community.Ledger.Row314Shared32DirectPage0712
import Collatz.Community.Ledger.Row314Shared32DirectPage0749
import Collatz.Community.Ledger.Row314Shared32DirectPage0755
import Collatz.Community.Ledger.Row314Shared32DirectPage0770
import Collatz.Community.Ledger.Row314Shared32DirectPage0794
import Collatz.Community.Ledger.Row314Shared32DirectPage0813
import Collatz.Community.Ledger.Row314Shared32DirectPage0834
import Collatz.Community.Ledger.Row314Shared32DirectPage0899
import Collatz.Community.Ledger.Row314Shared32DirectPage0951
import Collatz.Community.Ledger.Row314Shared32DirectPage0973
import Collatz.Community.Ledger.Row314Shared32DirectPage0980
import Collatz.Community.Ledger.Row314Shared32DirectPage0994
import Collatz.Community.Ledger.Row314Shared32DirectPage0996
import Collatz.Community.Ledger.Row314Shared32DirectPage1030
import Collatz.Community.Ledger.Row314Shared32DirectPage1058

namespace CollatzConjecture.Row314Shared32DirectJoin05
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector5_729 : Span 5 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 5 729
    Row314Shared32DirectPage0497.sector5_2187 Row314Shared32DirectPage0256.sector734_2187 Row314Shared32DirectPage0980.sector1463_2187
private theorem sector248_729 : Span 248 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 248 729
    Row314Shared32DirectPage0996.sector248_2187 Row314Shared32DirectPage0899.sector977_2187 Row314Shared32DirectPage0292.sector1706_2187
private theorem sector1949_2187 : Span 1949 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1949 2187
    Row314Shared32DirectPage0232.sector1949_6561 Row314Shared32DirectPage0226.sector4136_6561 Row314Shared32DirectPage0436.sector6323_6561
private theorem sector491_729 : Span 491 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 491 729
    Row314Shared32DirectPage0973.sector491_2187 Row314Shared32DirectPage0117.sector1220_2187 sector1949_2187
private theorem sector5_243 : Span 5 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 5 243
    sector5_729 sector248_729 sector491_729
private theorem sector86_2187 : Span 86 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 86 2187
    Row314Shared32DirectPage0259.sector86_6561 Row314Shared32DirectPage1030.sector2273_6561 Row314Shared32DirectPage0834.sector4460_6561
private theorem sector86_729 : Span 86 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 86 729
    sector86_2187 Row314Shared32DirectPage1058.sector815_2187 Row314Shared32DirectPage0749.sector1544_2187
private theorem sector572_729 : Span 572 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 572 729
    Row314Shared32DirectPage0813.sector572_2187 Row314Shared32DirectPage0528.sector1301_2187 Row314Shared32DirectPage0265.sector2030_2187
private theorem sector86_243 : Span 86 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 86 243
    sector86_729 Row314Shared32DirectPage0994.sector329_729 sector572_729
private theorem sector167_729 : Span 167 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 167 729
    Row314Shared32DirectPage0395.sector167_2187 Row314Shared32DirectPage0712.sector896_2187 Row314Shared32DirectPage0794.sector1625_2187
private theorem sector410_729 : Span 410 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 410 729
    Row314Shared32DirectPage0550.sector410_2187 Row314Shared32DirectPage0667.sector1139_2187 Row314Shared32DirectPage0770.sector1868_2187
private theorem sector653_2187 : Span 653 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 653 2187
    Row314Shared32DirectPage0482.sector653_6561 Row314Shared32DirectPage0951.sector2840_6561 Row314Shared32DirectPage0415.sector5027_6561
private theorem sector1382_2187 : Span 1382 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1382 2187
    Row314Shared32DirectPage0755.sector1382_6561 Row314Shared32DirectPage0994.sector3569_6561 Row314Shared32DirectPage0652.sector5756_6561
private theorem sector653_729 : Span 653 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 653 729
    sector653_2187 sector1382_2187 Row314Shared32DirectPage0121.sector2111_2187
private theorem sector167_243 : Span 167 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 167 243
    sector167_729 sector410_729 sector653_729
theorem sector5_81 : Span 5 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 5 81
    sector5_243 sector86_243 sector167_243
#print axioms sector5_81
end CollatzConjecture.Row314Shared32DirectJoin05
