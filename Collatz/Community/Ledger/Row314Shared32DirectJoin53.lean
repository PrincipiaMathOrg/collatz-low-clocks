import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0042
import Collatz.Community.Ledger.Row314Shared32DirectPage0062
import Collatz.Community.Ledger.Row314Shared32DirectPage0096
import Collatz.Community.Ledger.Row314Shared32DirectPage0180
import Collatz.Community.Ledger.Row314Shared32DirectPage0225
import Collatz.Community.Ledger.Row314Shared32DirectPage0404
import Collatz.Community.Ledger.Row314Shared32DirectPage0464
import Collatz.Community.Ledger.Row314Shared32DirectPage0521
import Collatz.Community.Ledger.Row314Shared32DirectPage0574
import Collatz.Community.Ledger.Row314Shared32DirectPage0661
import Collatz.Community.Ledger.Row314Shared32DirectPage0764
import Collatz.Community.Ledger.Row314Shared32DirectPage0774
import Collatz.Community.Ledger.Row314Shared32DirectPage0830
import Collatz.Community.Ledger.Row314Shared32DirectPage0869
import Collatz.Community.Ledger.Row314Shared32DirectPage0890
import Collatz.Community.Ledger.Row314Shared32DirectPage0904
import Collatz.Community.Ledger.Row314Shared32DirectPage0939
import Collatz.Community.Ledger.Row314Shared32DirectPage1013
import Collatz.Community.Ledger.Row314Shared32DirectPage1025
import Collatz.Community.Ledger.Row314Shared32DirectPage1027
import Collatz.Community.Ledger.Row314Shared32DirectPage1057

namespace CollatzConjecture.Row314Shared32DirectJoin53
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector1511_2187 : Span 1511 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1511 2187
    Row314Shared32DirectPage0574.sector1511_6561 Row314Shared32DirectPage1027.sector3698_6561 Row314Shared32DirectPage0869.sector5885_6561
private theorem sector53_729 : Span 53 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 53 729
    Row314Shared32DirectPage0180.sector53_2187 Row314Shared32DirectPage0774.sector782_2187 sector1511_2187
private theorem sector53_243 : Span 53 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 53 243
    sector53_729 Row314Shared32DirectPage0464.sector296_729 Row314Shared32DirectPage0062.sector539_729
private theorem sector134_729 : Span 134 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 134 729
    Row314Shared32DirectPage0939.sector134_2187 Row314Shared32DirectPage0661.sector863_2187 Row314Shared32DirectPage0042.sector1592_2187
private theorem sector377_729 : Span 377 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 377 729
    Row314Shared32DirectPage0521.sector377_2187 Row314Shared32DirectPage0404.sector1106_2187 Row314Shared32DirectPage1025.sector1835_2187
private theorem sector620_729 : Span 620 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 620 729
    Row314Shared32DirectPage0890.sector620_2187 Row314Shared32DirectPage0225.sector1349_2187 Row314Shared32DirectPage0830.sector2078_2187
private theorem sector134_243 : Span 134 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 134 243
    sector134_729 sector377_729 sector620_729
private theorem sector701_729 : Span 701 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 701 729
    Row314Shared32DirectPage1057.sector701_2187 Row314Shared32DirectPage0904.sector1430_2187 Row314Shared32DirectPage1013.sector2159_2187
private theorem sector215_243 : Span 215 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 215 243
    Row314Shared32DirectPage0096.sector215_729 Row314Shared32DirectPage0764.sector458_729 sector701_729
theorem sector53_81 : Span 53 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 53 81
    sector53_243 sector134_243 sector215_243
#print axioms sector53_81
end CollatzConjecture.Row314Shared32DirectJoin53
