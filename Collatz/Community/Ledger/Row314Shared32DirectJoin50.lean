import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0002
import Collatz.Community.Ledger.Row314Shared32DirectPage0154
import Collatz.Community.Ledger.Row314Shared32DirectPage0163
import Collatz.Community.Ledger.Row314Shared32DirectPage0186
import Collatz.Community.Ledger.Row314Shared32DirectPage0299
import Collatz.Community.Ledger.Row314Shared32DirectPage0334
import Collatz.Community.Ledger.Row314Shared32DirectPage0360
import Collatz.Community.Ledger.Row314Shared32DirectPage0384
import Collatz.Community.Ledger.Row314Shared32DirectPage0516
import Collatz.Community.Ledger.Row314Shared32DirectPage0576
import Collatz.Community.Ledger.Row314Shared32DirectPage0624
import Collatz.Community.Ledger.Row314Shared32DirectPage0654
import Collatz.Community.Ledger.Row314Shared32DirectPage0699
import Collatz.Community.Ledger.Row314Shared32DirectPage0716
import Collatz.Community.Ledger.Row314Shared32DirectPage0790
import Collatz.Community.Ledger.Row314Shared32DirectPage0819
import Collatz.Community.Ledger.Row314Shared32DirectPage0874
import Collatz.Community.Ledger.Row314Shared32DirectPage0924
import Collatz.Community.Ledger.Row314Shared32DirectPage0929
import Collatz.Community.Ledger.Row314Shared32DirectPage0933
import Collatz.Community.Ledger.Row314Shared32DirectPage0952
import Collatz.Community.Ledger.Row314Shared32DirectPage0957
import Collatz.Community.Ledger.Row314Shared32DirectPage0968
import Collatz.Community.Ledger.Row314Shared32DirectPage1008
import Collatz.Community.Ledger.Row314Shared32DirectPage1016
import Collatz.Community.Ledger.Row314Shared32DirectPage1047
import Collatz.Community.Ledger.Row314Shared32DirectPage1070

namespace CollatzConjecture.Row314Shared32DirectJoin50
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector50_729 : Span 50 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 50 729
    Row314Shared32DirectPage0654.sector50_2187 Row314Shared32DirectPage0924.sector779_2187 Row314Shared32DirectPage0163.sector1508_2187
private theorem sector293_729 : Span 293 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 293 729
    Row314Shared32DirectPage1016.sector293_2187 Row314Shared32DirectPage1008.sector1022_2187 Row314Shared32DirectPage0299.sector1751_2187
private theorem sector1994_2187 : Span 1994 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1994 2187
    Row314Shared32DirectPage0384.sector1994_6561 Row314Shared32DirectPage1047.sector4181_6561 Row314Shared32DirectPage0874.sector6368_6561
private theorem sector536_729 : Span 536 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 536 729
    Row314Shared32DirectPage0576.sector536_2187 Row314Shared32DirectPage0957.sector1265_2187 sector1994_2187
private theorem sector50_243 : Span 50 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 50 243
    sector50_729 sector293_729 sector536_729
private theorem sector617_729 : Span 617 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 617 729
    Row314Shared32DirectPage0952.sector617_2187 Row314Shared32DirectPage0929.sector1346_2187 Row314Shared32DirectPage0933.sector2075_2187
private theorem sector131_243 : Span 131 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 131 243
    Row314Shared32DirectPage0516.sector131_729 Row314Shared32DirectPage0716.sector374_729 sector617_729
private theorem sector941_2187 : Span 941 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 941 2187
    Row314Shared32DirectPage0699.sector941_6561 Row314Shared32DirectPage0186.sector3128_6561 Row314Shared32DirectPage0968.sector5315_6561
private theorem sector212_729 : Span 212 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 212 729
    Row314Shared32DirectPage0002.sector212_2187 sector941_2187 Row314Shared32DirectPage0360.sector1670_2187
private theorem sector455_729 : Span 455 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 455 729
    Row314Shared32DirectPage1070.sector455_2187 Row314Shared32DirectPage0334.sector1184_2187 Row314Shared32DirectPage0790.sector1913_2187
private theorem sector698_729 : Span 698 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 698 729
    Row314Shared32DirectPage0154.sector698_2187 Row314Shared32DirectPage0624.sector1427_2187 Row314Shared32DirectPage0819.sector2156_2187
private theorem sector212_243 : Span 212 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 212 243
    sector212_729 sector455_729 sector698_729
theorem sector50_81 : Span 50 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 50 81
    sector50_243 sector131_243 sector212_243
#print axioms sector50_81
end CollatzConjecture.Row314Shared32DirectJoin50
