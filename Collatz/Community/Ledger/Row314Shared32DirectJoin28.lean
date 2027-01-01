import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0010
import Collatz.Community.Ledger.Row314Shared32DirectPage0045
import Collatz.Community.Ledger.Row314Shared32DirectPage0105
import Collatz.Community.Ledger.Row314Shared32DirectPage0112
import Collatz.Community.Ledger.Row314Shared32DirectPage0158
import Collatz.Community.Ledger.Row314Shared32DirectPage0168
import Collatz.Community.Ledger.Row314Shared32DirectPage0209
import Collatz.Community.Ledger.Row314Shared32DirectPage0214
import Collatz.Community.Ledger.Row314Shared32DirectPage0277
import Collatz.Community.Ledger.Row314Shared32DirectPage0283
import Collatz.Community.Ledger.Row314Shared32DirectPage0291
import Collatz.Community.Ledger.Row314Shared32DirectPage0330
import Collatz.Community.Ledger.Row314Shared32DirectPage0353
import Collatz.Community.Ledger.Row314Shared32DirectPage0479
import Collatz.Community.Ledger.Row314Shared32DirectPage0645
import Collatz.Community.Ledger.Row314Shared32DirectPage0748
import Collatz.Community.Ledger.Row314Shared32DirectPage0871
import Collatz.Community.Ledger.Row314Shared32DirectPage0912
import Collatz.Community.Ledger.Row314Shared32DirectPage0950
import Collatz.Community.Ledger.Row314Shared32DirectPage0987
import Collatz.Community.Ledger.Row314Shared32DirectPage1027
import Collatz.Community.Ledger.Row314Shared32DirectPage1061
import Collatz.Community.Ledger.Row314Shared32DirectPage1066

namespace CollatzConjecture.Row314Shared32DirectJoin28
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector28_729 : Span 28 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 28 729
    Row314Shared32DirectPage0283.sector28_2187 Row314Shared32DirectPage0112.sector757_2187 Row314Shared32DirectPage0330.sector1486_2187
private theorem sector271_729 : Span 271 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 271 729
    Row314Shared32DirectPage0168.sector271_2187 Row314Shared32DirectPage0010.sector1000_2187 Row314Shared32DirectPage0277.sector1729_2187
private theorem sector514_729 : Span 514 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 514 729
    Row314Shared32DirectPage0353.sector514_2187 Row314Shared32DirectPage1061.sector1243_2187 Row314Shared32DirectPage1027.sector1972_2187
private theorem sector28_243 : Span 28 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 28 243
    sector28_729 sector271_729 sector514_729
private theorem sector352_729 : Span 352 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 352 729
    Row314Shared32DirectPage0950.sector352_2187 Row314Shared32DirectPage0748.sector1081_2187 Row314Shared32DirectPage0209.sector1810_2187
private theorem sector595_729 : Span 595 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 595 729
    Row314Shared32DirectPage0105.sector595_2187 Row314Shared32DirectPage0645.sector1324_2187 Row314Shared32DirectPage0214.sector2053_2187
private theorem sector109_243 : Span 109 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 109 243
    Row314Shared32DirectPage0045.sector109_729 sector352_729 sector595_729
private theorem sector190_729 : Span 190 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 190 729
    Row314Shared32DirectPage0479.sector190_2187 Row314Shared32DirectPage0158.sector919_2187 Row314Shared32DirectPage1066.sector1648_2187
private theorem sector676_729 : Span 676 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 676 729
    Row314Shared32DirectPage0912.sector676_2187 Row314Shared32DirectPage0291.sector1405_2187 Row314Shared32DirectPage0987.sector2134_2187
private theorem sector190_243 : Span 190 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 190 243
    sector190_729 Row314Shared32DirectPage0871.sector433_729 sector676_729
theorem sector28_81 : Span 28 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 28 81
    sector28_243 sector109_243 sector190_243
#print axioms sector28_81
end CollatzConjecture.Row314Shared32DirectJoin28
