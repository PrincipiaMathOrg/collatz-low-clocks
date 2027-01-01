import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0044
import Collatz.Community.Ledger.Row314Shared32DirectPage0050
import Collatz.Community.Ledger.Row314Shared32DirectPage0051
import Collatz.Community.Ledger.Row314Shared32DirectPage0072
import Collatz.Community.Ledger.Row314Shared32DirectPage0253
import Collatz.Community.Ledger.Row314Shared32DirectPage0266
import Collatz.Community.Ledger.Row314Shared32DirectPage0267
import Collatz.Community.Ledger.Row314Shared32DirectPage0321
import Collatz.Community.Ledger.Row314Shared32DirectPage0349
import Collatz.Community.Ledger.Row314Shared32DirectPage0370
import Collatz.Community.Ledger.Row314Shared32DirectPage0438
import Collatz.Community.Ledger.Row314Shared32DirectPage0453
import Collatz.Community.Ledger.Row314Shared32DirectPage0478
import Collatz.Community.Ledger.Row314Shared32DirectPage0536
import Collatz.Community.Ledger.Row314Shared32DirectPage0558
import Collatz.Community.Ledger.Row314Shared32DirectPage0568
import Collatz.Community.Ledger.Row314Shared32DirectPage0607
import Collatz.Community.Ledger.Row314Shared32DirectPage0641
import Collatz.Community.Ledger.Row314Shared32DirectPage0658
import Collatz.Community.Ledger.Row314Shared32DirectPage0667
import Collatz.Community.Ledger.Row314Shared32DirectPage0669
import Collatz.Community.Ledger.Row314Shared32DirectPage0700
import Collatz.Community.Ledger.Row314Shared32DirectPage0726
import Collatz.Community.Ledger.Row314Shared32DirectPage0741
import Collatz.Community.Ledger.Row314Shared32DirectPage0844
import Collatz.Community.Ledger.Row314Shared32DirectPage0864
import Collatz.Community.Ledger.Row314Shared32DirectPage0899
import Collatz.Community.Ledger.Row314Shared32DirectPage0905
import Collatz.Community.Ledger.Row314Shared32DirectPage0911
import Collatz.Community.Ledger.Row314Shared32DirectPage0922
import Collatz.Community.Ledger.Row314Shared32DirectPage0923
import Collatz.Community.Ledger.Row314Shared32DirectPage0945
import Collatz.Community.Ledger.Row314Shared32DirectPage1040
import Collatz.Community.Ledger.Row314Shared32DirectPage1042
import Collatz.Community.Ledger.Row314Shared32DirectPage1048
import Collatz.Community.Ledger.Row314Shared32DirectPage1064

namespace CollatzConjecture.Row314Shared32DirectJoin68
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector68_729 : Span 68 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 68 729
    Row314Shared32DirectPage0568.sector68_2187 Row314Shared32DirectPage0911.sector797_2187 Row314Shared32DirectPage0438.sector1526_2187
private theorem sector4685_6561 : Span 4685 6561 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 4685 6561
    Row314Shared32DirectPage0945.sector4685_19683 Row314Shared32DirectPage0253.sector11246_19683 Row314Shared32DirectPage0667.sector17807_19683
private theorem sector311_2187 : Span 311 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 311 2187
    Row314Shared32DirectPage0922.sector311_6561 Row314Shared32DirectPage1042.sector2498_6561 sector4685_6561
private theorem sector1040_2187 : Span 1040 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1040 2187
    Row314Shared32DirectPage1040.sector1040_6561 Row314Shared32DirectPage0370.sector3227_6561 Row314Shared32DirectPage0349.sector5414_6561
private theorem sector311_729 : Span 311 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 311 729
    sector311_2187 sector1040_2187 Row314Shared32DirectPage0905.sector1769_2187
private theorem sector554_729 : Span 554 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 554 729
    Row314Shared32DirectPage0658.sector554_2187 Row314Shared32DirectPage0726.sector1283_2187 Row314Shared32DirectPage0321.sector2012_2187
private theorem sector68_243 : Span 68 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 68 243
    sector68_729 sector311_729 sector554_729
private theorem sector149_729 : Span 149 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 149 729
    Row314Shared32DirectPage0536.sector149_2187 Row314Shared32DirectPage0641.sector878_2187 Row314Shared32DirectPage1064.sector1607_2187
private theorem sector1121_2187 : Span 1121 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1121 2187
    Row314Shared32DirectPage0051.sector1121_6561 Row314Shared32DirectPage0899.sector3308_6561 Row314Shared32DirectPage1048.sector5495_6561
private theorem sector392_729 : Span 392 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 392 729
    Row314Shared32DirectPage0741.sector392_2187 sector1121_2187 Row314Shared32DirectPage0558.sector1850_2187
private theorem sector635_729 : Span 635 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 635 729
    Row314Shared32DirectPage0864.sector635_2187 Row314Shared32DirectPage0072.sector1364_2187 Row314Shared32DirectPage0266.sector2093_2187
private theorem sector149_243 : Span 149 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 149 243
    sector149_729 sector392_729 sector635_729
private theorem sector959_2187 : Span 959 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 959 2187
    Row314Shared32DirectPage0478.sector959_6561 Row314Shared32DirectPage0050.sector3146_6561 Row314Shared32DirectPage0844.sector5333_6561
private theorem sector230_729 : Span 230 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 230 729
    Row314Shared32DirectPage0044.sector230_2187 sector959_2187 Row314Shared32DirectPage0607.sector1688_2187
private theorem sector473_729 : Span 473 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 473 729
    Row314Shared32DirectPage0370.sector473_2187 Row314Shared32DirectPage0700.sector1202_2187 Row314Shared32DirectPage0923.sector1931_2187
private theorem sector716_729 : Span 716 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 716 729
    Row314Shared32DirectPage0453.sector716_2187 Row314Shared32DirectPage0669.sector1445_2187 Row314Shared32DirectPage0267.sector2174_2187
private theorem sector230_243 : Span 230 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 230 243
    sector230_729 sector473_729 sector716_729
theorem sector68_81 : Span 68 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 68 81
    sector68_243 sector149_243 sector230_243
#print axioms sector68_81
end CollatzConjecture.Row314Shared32DirectJoin68
