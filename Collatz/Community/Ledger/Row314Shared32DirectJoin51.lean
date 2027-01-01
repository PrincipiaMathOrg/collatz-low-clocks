import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0056
import Collatz.Community.Ledger.Row314Shared32DirectPage0204
import Collatz.Community.Ledger.Row314Shared32DirectPage0209
import Collatz.Community.Ledger.Row314Shared32DirectPage0278
import Collatz.Community.Ledger.Row314Shared32DirectPage0347
import Collatz.Community.Ledger.Row314Shared32DirectPage0376
import Collatz.Community.Ledger.Row314Shared32DirectPage0390
import Collatz.Community.Ledger.Row314Shared32DirectPage0393
import Collatz.Community.Ledger.Row314Shared32DirectPage0419
import Collatz.Community.Ledger.Row314Shared32DirectPage0481
import Collatz.Community.Ledger.Row314Shared32DirectPage0491
import Collatz.Community.Ledger.Row314Shared32DirectPage0498
import Collatz.Community.Ledger.Row314Shared32DirectPage0522
import Collatz.Community.Ledger.Row314Shared32DirectPage0558
import Collatz.Community.Ledger.Row314Shared32DirectPage0564
import Collatz.Community.Ledger.Row314Shared32DirectPage0566
import Collatz.Community.Ledger.Row314Shared32DirectPage0588
import Collatz.Community.Ledger.Row314Shared32DirectPage0608
import Collatz.Community.Ledger.Row314Shared32DirectPage0649
import Collatz.Community.Ledger.Row314Shared32DirectPage0653
import Collatz.Community.Ledger.Row314Shared32DirectPage0696
import Collatz.Community.Ledger.Row314Shared32DirectPage0746
import Collatz.Community.Ledger.Row314Shared32DirectPage0751
import Collatz.Community.Ledger.Row314Shared32DirectPage0772
import Collatz.Community.Ledger.Row314Shared32DirectPage0806
import Collatz.Community.Ledger.Row314Shared32DirectPage0840
import Collatz.Community.Ledger.Row314Shared32DirectPage0917
import Collatz.Community.Ledger.Row314Shared32DirectPage0985
import Collatz.Community.Ledger.Row314Shared32DirectPage1048

namespace CollatzConjecture.Row314Shared32DirectJoin51
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector780_2187 : Span 780 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 780 2187
    Row314Shared32DirectPage0481.sector780_6561 Row314Shared32DirectPage0419.sector2967_6561 Row314Shared32DirectPage0806.sector5154_6561
private theorem sector51_729 : Span 51 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 51 729
    Row314Shared32DirectPage0566.sector51_2187 sector780_2187 Row314Shared32DirectPage0278.sector1509_2187
private theorem sector294_729 : Span 294 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 294 729
    Row314Shared32DirectPage0840.sector294_2187 Row314Shared32DirectPage0696.sector1023_2187 Row314Shared32DirectPage0985.sector1752_2187
private theorem sector51_243 : Span 51 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 51 243
    sector51_729 sector294_729 Row314Shared32DirectPage0653.sector537_729
private theorem sector861_2187 : Span 861 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 861 2187
    Row314Shared32DirectPage0522.sector861_6561 Row314Shared32DirectPage0498.sector3048_6561 Row314Shared32DirectPage0917.sector5235_6561
private theorem sector132_729 : Span 132 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 132 729
    Row314Shared32DirectPage0564.sector132_2187 sector861_2187 Row314Shared32DirectPage0204.sector1590_2187
private theorem sector375_729 : Span 375 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 375 729
    Row314Shared32DirectPage0209.sector375_2187 Row314Shared32DirectPage0390.sector1104_2187 Row314Shared32DirectPage0558.sector1833_2187
private theorem sector618_729 : Span 618 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 618 729
    Row314Shared32DirectPage0772.sector618_2187 Row314Shared32DirectPage0751.sector1347_2187 Row314Shared32DirectPage0608.sector2076_2187
private theorem sector132_243 : Span 132 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 132 243
    sector132_729 sector375_729 sector618_729
private theorem sector213_729 : Span 213 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 213 729
    Row314Shared32DirectPage1048.sector213_2187 Row314Shared32DirectPage0746.sector942_2187 Row314Shared32DirectPage0393.sector1671_2187
private theorem sector456_729 : Span 456 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 456 729
    Row314Shared32DirectPage0649.sector456_2187 Row314Shared32DirectPage0376.sector1185_2187 Row314Shared32DirectPage0347.sector1914_2187
private theorem sector699_729 : Span 699 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 699 729
    Row314Shared32DirectPage0056.sector699_2187 Row314Shared32DirectPage0491.sector1428_2187 Row314Shared32DirectPage0588.sector2157_2187
private theorem sector213_243 : Span 213 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 213 243
    sector213_729 sector456_729 sector699_729
theorem sector51_81 : Span 51 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 51 81
    sector51_243 sector132_243 sector213_243
#print axioms sector51_81
end CollatzConjecture.Row314Shared32DirectJoin51
