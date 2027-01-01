import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0036
import Collatz.Community.Ledger.Row314Shared32DirectPage0049
import Collatz.Community.Ledger.Row314Shared32DirectPage0079
import Collatz.Community.Ledger.Row314Shared32DirectPage0082
import Collatz.Community.Ledger.Row314Shared32DirectPage0193
import Collatz.Community.Ledger.Row314Shared32DirectPage0240
import Collatz.Community.Ledger.Row314Shared32DirectPage0295
import Collatz.Community.Ledger.Row314Shared32DirectPage0333
import Collatz.Community.Ledger.Row314Shared32DirectPage0456
import Collatz.Community.Ledger.Row314Shared32DirectPage0489
import Collatz.Community.Ledger.Row314Shared32DirectPage0597
import Collatz.Community.Ledger.Row314Shared32DirectPage0598
import Collatz.Community.Ledger.Row314Shared32DirectPage0646
import Collatz.Community.Ledger.Row314Shared32DirectPage0675
import Collatz.Community.Ledger.Row314Shared32DirectPage0690
import Collatz.Community.Ledger.Row314Shared32DirectPage0711
import Collatz.Community.Ledger.Row314Shared32DirectPage0881
import Collatz.Community.Ledger.Row314Shared32DirectPage0945
import Collatz.Community.Ledger.Row314Shared32DirectPage0953
import Collatz.Community.Ledger.Row314Shared32DirectPage0971
import Collatz.Community.Ledger.Row314Shared32DirectPage1015
import Collatz.Community.Ledger.Row314Shared32DirectPage1035
import Collatz.Community.Ledger.Row314Shared32DirectPage1058

namespace CollatzConjecture.Row314Shared32DirectJoin67
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector310_729 : Span 310 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 310 729
    Row314Shared32DirectPage1015.sector310_2187 Row314Shared32DirectPage0711.sector1039_2187 Row314Shared32DirectPage1035.sector1768_2187
private theorem sector553_729 : Span 553 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 553 729
    Row314Shared32DirectPage0597.sector553_2187 Row314Shared32DirectPage0333.sector1282_2187 Row314Shared32DirectPage1058.sector2011_2187
private theorem sector67_243 : Span 67 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 67 243
    Row314Shared32DirectPage0193.sector67_729 sector310_729 sector553_729
private theorem sector148_729 : Span 148 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 148 729
    Row314Shared32DirectPage0945.sector148_2187 Row314Shared32DirectPage0240.sector877_2187 Row314Shared32DirectPage0036.sector1606_2187
private theorem sector634_729 : Span 634 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 634 729
    Row314Shared32DirectPage0079.sector634_2187 Row314Shared32DirectPage0082.sector1363_2187 Row314Shared32DirectPage0675.sector2092_2187
private theorem sector148_243 : Span 148 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 148 243
    sector148_729 Row314Shared32DirectPage0971.sector391_729 sector634_729
private theorem sector229_729 : Span 229 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 229 729
    Row314Shared32DirectPage0295.sector229_2187 Row314Shared32DirectPage0049.sector958_2187 Row314Shared32DirectPage0598.sector1687_2187
private theorem sector472_729 : Span 472 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 472 729
    Row314Shared32DirectPage0690.sector472_2187 Row314Shared32DirectPage0646.sector1201_2187 Row314Shared32DirectPage0881.sector1930_2187
private theorem sector715_729 : Span 715 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 715 729
    Row314Shared32DirectPage0489.sector715_2187 Row314Shared32DirectPage0456.sector1444_2187 Row314Shared32DirectPage0953.sector2173_2187
private theorem sector229_243 : Span 229 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 229 243
    sector229_729 sector472_729 sector715_729
theorem sector67_81 : Span 67 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 67 81
    sector67_243 sector148_243 sector229_243
#print axioms sector67_81
end CollatzConjecture.Row314Shared32DirectJoin67
