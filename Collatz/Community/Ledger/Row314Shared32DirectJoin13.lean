import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0020
import Collatz.Community.Ledger.Row314Shared32DirectPage0031
import Collatz.Community.Ledger.Row314Shared32DirectPage0051
import Collatz.Community.Ledger.Row314Shared32DirectPage0091
import Collatz.Community.Ledger.Row314Shared32DirectPage0192
import Collatz.Community.Ledger.Row314Shared32DirectPage0231
import Collatz.Community.Ledger.Row314Shared32DirectPage0233
import Collatz.Community.Ledger.Row314Shared32DirectPage0318
import Collatz.Community.Ledger.Row314Shared32DirectPage0459
import Collatz.Community.Ledger.Row314Shared32DirectPage0497
import Collatz.Community.Ledger.Row314Shared32DirectPage0517
import Collatz.Community.Ledger.Row314Shared32DirectPage0527
import Collatz.Community.Ledger.Row314Shared32DirectPage0578
import Collatz.Community.Ledger.Row314Shared32DirectPage0593
import Collatz.Community.Ledger.Row314Shared32DirectPage0674
import Collatz.Community.Ledger.Row314Shared32DirectPage1046
import Collatz.Community.Ledger.Row314Shared32DirectPage1050

namespace CollatzConjecture.Row314Shared32DirectJoin13
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector256_729 : Span 256 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 256 729
    Row314Shared32DirectPage0031.sector256_2187 Row314Shared32DirectPage0459.sector985_2187 Row314Shared32DirectPage0578.sector1714_2187
private theorem sector13_243 : Span 13 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 13 243
    Row314Shared32DirectPage0192.sector13_729 sector256_729 Row314Shared32DirectPage0517.sector499_729
private theorem sector94_729 : Span 94 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 94 729
    Row314Shared32DirectPage0020.sector94_2187 Row314Shared32DirectPage0091.sector823_2187 Row314Shared32DirectPage0318.sector1552_2187
private theorem sector337_729 : Span 337 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 337 729
    Row314Shared32DirectPage0051.sector337_2187 Row314Shared32DirectPage1046.sector1066_2187 Row314Shared32DirectPage0674.sector1795_2187
private theorem sector580_729 : Span 580 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 580 729
    Row314Shared32DirectPage0233.sector580_2187 Row314Shared32DirectPage0527.sector1309_2187 Row314Shared32DirectPage0593.sector2038_2187
private theorem sector94_243 : Span 94 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 94 243
    sector94_729 sector337_729 sector580_729
private theorem sector175_243 : Span 175 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 175 243
    Row314Shared32DirectPage0231.sector175_729 Row314Shared32DirectPage1050.sector418_729 Row314Shared32DirectPage0497.sector661_729
theorem sector13_81 : Span 13 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 13 81
    sector13_243 sector94_243 sector175_243
#print axioms sector13_81
end CollatzConjecture.Row314Shared32DirectJoin13
