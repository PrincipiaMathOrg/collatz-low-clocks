import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0001
import Collatz.Community.Ledger.Row314Shared32DirectPage0057
import Collatz.Community.Ledger.Row314Shared32DirectPage0229
import Collatz.Community.Ledger.Row314Shared32DirectPage0290
import Collatz.Community.Ledger.Row314Shared32DirectPage0306
import Collatz.Community.Ledger.Row314Shared32DirectPage0403
import Collatz.Community.Ledger.Row314Shared32DirectPage0424
import Collatz.Community.Ledger.Row314Shared32DirectPage0459
import Collatz.Community.Ledger.Row314Shared32DirectPage0462
import Collatz.Community.Ledger.Row314Shared32DirectPage0486
import Collatz.Community.Ledger.Row314Shared32DirectPage0492
import Collatz.Community.Ledger.Row314Shared32DirectPage0519
import Collatz.Community.Ledger.Row314Shared32DirectPage0532
import Collatz.Community.Ledger.Row314Shared32DirectPage0539
import Collatz.Community.Ledger.Row314Shared32DirectPage0726
import Collatz.Community.Ledger.Row314Shared32DirectPage0780
import Collatz.Community.Ledger.Row314Shared32DirectPage0797
import Collatz.Community.Ledger.Row314Shared32DirectPage0815
import Collatz.Community.Ledger.Row314Shared32DirectPage0882
import Collatz.Community.Ledger.Row314Shared32DirectPage0999
import Collatz.Community.Ledger.Row314Shared32DirectPage1020
import Collatz.Community.Ledger.Row314Shared32DirectPage1047
import Collatz.Community.Ledger.Row314Shared32DirectPage1052

namespace CollatzConjecture.Row314Shared32DirectJoin27
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector27_729 : Span 27 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 27 729
    Row314Shared32DirectPage0519.sector27_2187 Row314Shared32DirectPage0290.sector756_2187 Row314Shared32DirectPage0726.sector1485_2187
private theorem sector270_729 : Span 270 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 270 729
    Row314Shared32DirectPage0492.sector270_2187 Row314Shared32DirectPage0057.sector999_2187 Row314Shared32DirectPage0229.sector1728_2187
private theorem sector513_729 : Span 513 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 513 729
    Row314Shared32DirectPage0306.sector513_2187 Row314Shared32DirectPage0797.sector1242_2187 Row314Shared32DirectPage0532.sector1971_2187
private theorem sector27_243 : Span 27 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 27 243
    sector27_729 sector270_729 sector513_729
private theorem sector108_729 : Span 108 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 108 729
    Row314Shared32DirectPage1052.sector108_2187 Row314Shared32DirectPage0403.sector837_2187 Row314Shared32DirectPage0539.sector1566_2187
private theorem sector351_729 : Span 351 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 351 729
    Row314Shared32DirectPage1047.sector351_2187 Row314Shared32DirectPage0780.sector1080_2187 Row314Shared32DirectPage0882.sector1809_2187
private theorem sector594_729 : Span 594 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 594 729
    Row314Shared32DirectPage0815.sector594_2187 Row314Shared32DirectPage0424.sector1323_2187 Row314Shared32DirectPage0999.sector2052_2187
private theorem sector108_243 : Span 108 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 108 243
    sector108_729 sector351_729 sector594_729
private theorem sector189_729 : Span 189 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 189 729
    Row314Shared32DirectPage0462.sector189_2187 Row314Shared32DirectPage0486.sector918_2187 Row314Shared32DirectPage0459.sector1647_2187
private theorem sector189_243 : Span 189 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 189 243
    sector189_729 Row314Shared32DirectPage0001.sector432_729 Row314Shared32DirectPage1020.sector675_729
theorem sector27_81 : Span 27 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 27 81
    sector27_243 sector108_243 sector189_243
#print axioms sector27_81
end CollatzConjecture.Row314Shared32DirectJoin27
