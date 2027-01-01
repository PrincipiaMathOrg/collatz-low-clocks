import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0022
import Collatz.Community.Ledger.Row314Shared32DirectPage0081
import Collatz.Community.Ledger.Row314Shared32DirectPage0115
import Collatz.Community.Ledger.Row314Shared32DirectPage0137
import Collatz.Community.Ledger.Row314Shared32DirectPage0152
import Collatz.Community.Ledger.Row314Shared32DirectPage0160
import Collatz.Community.Ledger.Row314Shared32DirectPage0162
import Collatz.Community.Ledger.Row314Shared32DirectPage0221
import Collatz.Community.Ledger.Row314Shared32DirectPage0321
import Collatz.Community.Ledger.Row314Shared32DirectPage0325
import Collatz.Community.Ledger.Row314Shared32DirectPage0392
import Collatz.Community.Ledger.Row314Shared32DirectPage0497
import Collatz.Community.Ledger.Row314Shared32DirectPage0532
import Collatz.Community.Ledger.Row314Shared32DirectPage0556
import Collatz.Community.Ledger.Row314Shared32DirectPage0563
import Collatz.Community.Ledger.Row314Shared32DirectPage0568
import Collatz.Community.Ledger.Row314Shared32DirectPage0614
import Collatz.Community.Ledger.Row314Shared32DirectPage0623
import Collatz.Community.Ledger.Row314Shared32DirectPage0633
import Collatz.Community.Ledger.Row314Shared32DirectPage0677
import Collatz.Community.Ledger.Row314Shared32DirectPage0679
import Collatz.Community.Ledger.Row314Shared32DirectPage0688
import Collatz.Community.Ledger.Row314Shared32DirectPage0738
import Collatz.Community.Ledger.Row314Shared32DirectPage0757
import Collatz.Community.Ledger.Row314Shared32DirectPage0759
import Collatz.Community.Ledger.Row314Shared32DirectPage0765
import Collatz.Community.Ledger.Row314Shared32DirectPage0807
import Collatz.Community.Ledger.Row314Shared32DirectPage0845
import Collatz.Community.Ledger.Row314Shared32DirectPage0877
import Collatz.Community.Ledger.Row314Shared32DirectPage0911
import Collatz.Community.Ledger.Row314Shared32DirectPage0912
import Collatz.Community.Ledger.Row314Shared32DirectPage0939
import Collatz.Community.Ledger.Row314Shared32DirectPage0945
import Collatz.Community.Ledger.Row314Shared32DirectPage0948
import Collatz.Community.Ledger.Row314Shared32DirectPage0976
import Collatz.Community.Ledger.Row314Shared32DirectPage0990
import Collatz.Community.Ledger.Row314Shared32DirectPage1052

namespace CollatzConjecture.Row314Shared32DirectJoin46
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector46_729 : Span 46 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 46 729
    Row314Shared32DirectPage0633.sector46_2187 Row314Shared32DirectPage0152.sector775_2187 Row314Shared32DirectPage0392.sector1504_2187
private theorem sector1747_2187 : Span 1747 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1747 2187
    Row314Shared32DirectPage0688.sector1747_6561 Row314Shared32DirectPage0939.sector3934_6561 Row314Shared32DirectPage0877.sector6121_6561
private theorem sector289_729 : Span 289 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 289 729
    Row314Shared32DirectPage0990.sector289_2187 Row314Shared32DirectPage0976.sector1018_2187 sector1747_2187
private theorem sector1261_2187 : Span 1261 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1261 2187
    Row314Shared32DirectPage0911.sector1261_6561 Row314Shared32DirectPage0738.sector3448_6561 Row314Shared32DirectPage0807.sector5635_6561
private theorem sector1990_2187 : Span 1990 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1990 2187
    Row314Shared32DirectPage0757.sector1990_6561 Row314Shared32DirectPage0759.sector4177_6561 Row314Shared32DirectPage0945.sector6364_6561
private theorem sector532_729 : Span 532 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 532 729
    Row314Shared32DirectPage0321.sector532_2187 sector1261_2187 sector1990_2187
private theorem sector46_243 : Span 46 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 46 243
    sector46_729 sector289_729 sector532_729
private theorem sector370_2187 : Span 370 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 370 2187
    Row314Shared32DirectPage0677.sector370_6561 Row314Shared32DirectPage0679.sector2557_6561 Row314Shared32DirectPage0022.sector4744_6561
private theorem sector1099_2187 : Span 1099 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1099 2187
    Row314Shared32DirectPage0765.sector1099_6561 Row314Shared32DirectPage1052.sector3286_6561 Row314Shared32DirectPage0948.sector5473_6561
private theorem sector1828_2187 : Span 1828 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1828 2187
    Row314Shared32DirectPage0623.sector1828_6561 Row314Shared32DirectPage0912.sector4015_6561 Row314Shared32DirectPage0568.sector6202_6561
private theorem sector370_729 : Span 370 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 370 729
    sector370_2187 sector1099_2187 sector1828_2187
private theorem sector613_729 : Span 613 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 613 729
    Row314Shared32DirectPage0532.sector613_2187 Row314Shared32DirectPage0162.sector1342_2187 Row314Shared32DirectPage0556.sector2071_2187
private theorem sector127_243 : Span 127 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 127 243
    Row314Shared32DirectPage0497.sector127_729 sector370_729 sector613_729
private theorem sector1909_2187 : Span 1909 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1909 2187
    Row314Shared32DirectPage0563.sector1909_6561 Row314Shared32DirectPage0845.sector4096_6561 Row314Shared32DirectPage0160.sector6283_6561
private theorem sector451_729 : Span 451 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 451 729
    Row314Shared32DirectPage0137.sector451_2187 Row314Shared32DirectPage0081.sector1180_2187 sector1909_2187
private theorem sector694_729 : Span 694 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 694 729
    Row314Shared32DirectPage0221.sector694_2187 Row314Shared32DirectPage0115.sector1423_2187 Row314Shared32DirectPage0614.sector2152_2187
private theorem sector208_243 : Span 208 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 208 243
    Row314Shared32DirectPage0325.sector208_729 sector451_729 sector694_729
theorem sector46_81 : Span 46 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 46 81
    sector46_243 sector127_243 sector208_243
#print axioms sector46_81
end CollatzConjecture.Row314Shared32DirectJoin46
