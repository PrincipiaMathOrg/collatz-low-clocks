import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0041
import Collatz.Community.Ledger.Row314Shared32DirectPage0151
import Collatz.Community.Ledger.Row314Shared32DirectPage0208
import Collatz.Community.Ledger.Row314Shared32DirectPage0236
import Collatz.Community.Ledger.Row314Shared32DirectPage0281
import Collatz.Community.Ledger.Row314Shared32DirectPage0323
import Collatz.Community.Ledger.Row314Shared32DirectPage0331
import Collatz.Community.Ledger.Row314Shared32DirectPage0334
import Collatz.Community.Ledger.Row314Shared32DirectPage0351
import Collatz.Community.Ledger.Row314Shared32DirectPage0363
import Collatz.Community.Ledger.Row314Shared32DirectPage0379
import Collatz.Community.Ledger.Row314Shared32DirectPage0410
import Collatz.Community.Ledger.Row314Shared32DirectPage0412
import Collatz.Community.Ledger.Row314Shared32DirectPage0417
import Collatz.Community.Ledger.Row314Shared32DirectPage0533
import Collatz.Community.Ledger.Row314Shared32DirectPage0537
import Collatz.Community.Ledger.Row314Shared32DirectPage0542
import Collatz.Community.Ledger.Row314Shared32DirectPage0566
import Collatz.Community.Ledger.Row314Shared32DirectPage0581
import Collatz.Community.Ledger.Row314Shared32DirectPage0596
import Collatz.Community.Ledger.Row314Shared32DirectPage0663
import Collatz.Community.Ledger.Row314Shared32DirectPage0669
import Collatz.Community.Ledger.Row314Shared32DirectPage0699
import Collatz.Community.Ledger.Row314Shared32DirectPage0718
import Collatz.Community.Ledger.Row314Shared32DirectPage0812
import Collatz.Community.Ledger.Row314Shared32DirectPage0813
import Collatz.Community.Ledger.Row314Shared32DirectPage0858
import Collatz.Community.Ledger.Row314Shared32DirectPage0918
import Collatz.Community.Ledger.Row314Shared32DirectPage0936
import Collatz.Community.Ledger.Row314Shared32DirectPage0966
import Collatz.Community.Ledger.Row314Shared32DirectPage1024
import Collatz.Community.Ledger.Row314Shared32DirectPage1031
import Collatz.Community.Ledger.Row314Shared32DirectPage1043
import Collatz.Community.Ledger.Row314Shared32DirectPage1066
import Collatz.Community.Ledger.Row314Shared32DirectPage1074

namespace CollatzConjecture.Row314Shared32DirectJoin19
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector262_729 : Span 262 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 262 729
    Row314Shared32DirectPage0412.sector262_2187 Row314Shared32DirectPage1066.sector991_2187 Row314Shared32DirectPage0537.sector1720_2187
private theorem sector19_243 : Span 19 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 19 243
    Row314Shared32DirectPage0281.sector19_729 sector262_729 Row314Shared32DirectPage0363.sector505_729
private theorem sector100_2187 : Span 100 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 100 2187
    Row314Shared32DirectPage0858.sector100_6561 Row314Shared32DirectPage0208.sector2287_6561 Row314Shared32DirectPage0669.sector4474_6561
private theorem sector100_729 : Span 100 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 100 729
    sector100_2187 Row314Shared32DirectPage0331.sector829_2187 Row314Shared32DirectPage0334.sector1558_2187
private theorem sector1801_2187 : Span 1801 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1801 2187
    Row314Shared32DirectPage0813.sector1801_6561 Row314Shared32DirectPage0323.sector3988_6561 Row314Shared32DirectPage1024.sector6175_6561
private theorem sector343_729 : Span 343 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 343 729
    Row314Shared32DirectPage0596.sector343_2187 Row314Shared32DirectPage0581.sector1072_2187 sector1801_2187
private theorem sector586_2187 : Span 586 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 586 2187
    Row314Shared32DirectPage0718.sector586_6561 Row314Shared32DirectPage1043.sector2773_6561 Row314Shared32DirectPage1074.sector4960_6561
private theorem sector1315_2187 : Span 1315 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1315 2187
    Row314Shared32DirectPage0663.sector1315_6561 Row314Shared32DirectPage0417.sector3502_6561 Row314Shared32DirectPage0918.sector5689_6561
private theorem sector2044_2187 : Span 2044 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 2044 2187
    Row314Shared32DirectPage0966.sector2044_6561 Row314Shared32DirectPage0379.sector4231_6561 Row314Shared32DirectPage0041.sector6418_6561
private theorem sector586_729 : Span 586 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 586 729
    sector586_2187 sector1315_2187 sector2044_2187
private theorem sector100_243 : Span 100 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 100 243
    sector100_729 sector343_729 sector586_729
private theorem sector181_729 : Span 181 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 181 729
    Row314Shared32DirectPage0351.sector181_2187 Row314Shared32DirectPage0151.sector910_2187 Row314Shared32DirectPage0236.sector1639_2187
private theorem sector424_729 : Span 424 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 424 729
    Row314Shared32DirectPage0533.sector424_2187 Row314Shared32DirectPage0699.sector1153_2187 Row314Shared32DirectPage0410.sector1882_2187
private theorem sector667_2187 : Span 667 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 667 2187
    Row314Shared32DirectPage1031.sector667_6561 Row314Shared32DirectPage0936.sector2854_6561 Row314Shared32DirectPage0566.sector5041_6561
private theorem sector667_729 : Span 667 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 667 729
    sector667_2187 Row314Shared32DirectPage0542.sector1396_2187 Row314Shared32DirectPage0812.sector2125_2187
private theorem sector181_243 : Span 181 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 181 243
    sector181_729 sector424_729 sector667_729
theorem sector19_81 : Span 19 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 19 81
    sector19_243 sector100_243 sector181_243
#print axioms sector19_81
end CollatzConjecture.Row314Shared32DirectJoin19
