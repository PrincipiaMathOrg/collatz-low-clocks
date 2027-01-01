import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0080
import Collatz.Community.Ledger.Row314Shared32DirectPage0088
import Collatz.Community.Ledger.Row314Shared32DirectPage0136
import Collatz.Community.Ledger.Row314Shared32DirectPage0231
import Collatz.Community.Ledger.Row314Shared32DirectPage0264
import Collatz.Community.Ledger.Row314Shared32DirectPage0301
import Collatz.Community.Ledger.Row314Shared32DirectPage0314
import Collatz.Community.Ledger.Row314Shared32DirectPage0338
import Collatz.Community.Ledger.Row314Shared32DirectPage0372
import Collatz.Community.Ledger.Row314Shared32DirectPage0374
import Collatz.Community.Ledger.Row314Shared32DirectPage0409
import Collatz.Community.Ledger.Row314Shared32DirectPage0443
import Collatz.Community.Ledger.Row314Shared32DirectPage0511
import Collatz.Community.Ledger.Row314Shared32DirectPage0548
import Collatz.Community.Ledger.Row314Shared32DirectPage0616
import Collatz.Community.Ledger.Row314Shared32DirectPage0629
import Collatz.Community.Ledger.Row314Shared32DirectPage0642
import Collatz.Community.Ledger.Row314Shared32DirectPage0682
import Collatz.Community.Ledger.Row314Shared32DirectPage0688
import Collatz.Community.Ledger.Row314Shared32DirectPage0761
import Collatz.Community.Ledger.Row314Shared32DirectPage0786
import Collatz.Community.Ledger.Row314Shared32DirectPage0813
import Collatz.Community.Ledger.Row314Shared32DirectPage0815
import Collatz.Community.Ledger.Row314Shared32DirectPage0821
import Collatz.Community.Ledger.Row314Shared32DirectPage0839
import Collatz.Community.Ledger.Row314Shared32DirectPage0856
import Collatz.Community.Ledger.Row314Shared32DirectPage0871
import Collatz.Community.Ledger.Row314Shared32DirectPage0889
import Collatz.Community.Ledger.Row314Shared32DirectPage0898
import Collatz.Community.Ledger.Row314Shared32DirectPage0900
import Collatz.Community.Ledger.Row314Shared32DirectPage0901
import Collatz.Community.Ledger.Row314Shared32DirectPage0903
import Collatz.Community.Ledger.Row314Shared32DirectPage0931
import Collatz.Community.Ledger.Row314Shared32DirectPage1022
import Collatz.Community.Ledger.Row314Shared32DirectPage1065

namespace CollatzConjecture.Row314Shared32DirectJoin14
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector1472_2187 : Span 1472 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1472 2187
    Row314Shared32DirectPage0901.sector1472_6561 Row314Shared32DirectPage0898.sector3659_6561 Row314Shared32DirectPage0338.sector5846_6561
private theorem sector14_729 : Span 14 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 14 729
    Row314Shared32DirectPage0548.sector14_2187 Row314Shared32DirectPage0301.sector743_2187 sector1472_2187
private theorem sector1715_2187 : Span 1715 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1715 2187
    Row314Shared32DirectPage0374.sector1715_6561 Row314Shared32DirectPage0231.sector3902_6561 Row314Shared32DirectPage0761.sector6089_6561
private theorem sector257_729 : Span 257 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 257 729
    Row314Shared32DirectPage0088.sector257_2187 Row314Shared32DirectPage0900.sector986_2187 sector1715_2187
private theorem sector1229_2187 : Span 1229 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1229 2187
    Row314Shared32DirectPage0786.sector1229_6561 Row314Shared32DirectPage0821.sector3416_6561 Row314Shared32DirectPage0682.sector5603_6561
private theorem sector500_729 : Span 500 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 500 729
    Row314Shared32DirectPage0629.sector500_2187 sector1229_2187 Row314Shared32DirectPage0931.sector1958_2187
private theorem sector14_243 : Span 14 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 14 243
    sector14_729 sector257_729 sector500_729
private theorem sector95_729 : Span 95 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 95 729
    Row314Shared32DirectPage0871.sector95_2187 Row314Shared32DirectPage0080.sector824_2187 Row314Shared32DirectPage0374.sector1553_2187
private theorem sector1796_2187 : Span 1796 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1796 2187
    Row314Shared32DirectPage0900.sector1796_6561 Row314Shared32DirectPage0314.sector3983_6561 Row314Shared32DirectPage0616.sector6170_6561
private theorem sector338_729 : Span 338 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 338 729
    Row314Shared32DirectPage0136.sector338_2187 Row314Shared32DirectPage0815.sector1067_2187 sector1796_2187
private theorem sector581_729 : Span 581 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 581 729
    Row314Shared32DirectPage0264.sector581_2187 Row314Shared32DirectPage0889.sector1310_2187 Row314Shared32DirectPage0856.sector2039_2187
private theorem sector95_243 : Span 95 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 95 243
    sector95_729 sector338_729 sector581_729
private theorem sector176_729 : Span 176 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 176 729
    Row314Shared32DirectPage1022.sector176_2187 Row314Shared32DirectPage0642.sector905_2187 Row314Shared32DirectPage1065.sector1634_2187
private theorem sector419_729 : Span 419 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 419 729
    Row314Shared32DirectPage0688.sector419_2187 Row314Shared32DirectPage0903.sector1148_2187 Row314Shared32DirectPage0409.sector1877_2187
private theorem sector2120_2187 : Span 2120 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 2120 2187
    Row314Shared32DirectPage0372.sector2120_6561 Row314Shared32DirectPage0813.sector4307_6561 Row314Shared32DirectPage0839.sector6494_6561
private theorem sector662_729 : Span 662 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 662 729
    Row314Shared32DirectPage0443.sector662_2187 Row314Shared32DirectPage0511.sector1391_2187 sector2120_2187
private theorem sector176_243 : Span 176 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 176 243
    sector176_729 sector419_729 sector662_729
theorem sector14_81 : Span 14 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 14 81
    sector14_243 sector95_243 sector176_243
#print axioms sector14_81
end CollatzConjecture.Row314Shared32DirectJoin14
