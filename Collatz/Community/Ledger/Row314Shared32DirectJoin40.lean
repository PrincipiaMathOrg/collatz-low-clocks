import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0074
import Collatz.Community.Ledger.Row314Shared32DirectPage0075
import Collatz.Community.Ledger.Row314Shared32DirectPage0362
import Collatz.Community.Ledger.Row314Shared32DirectPage0463
import Collatz.Community.Ledger.Row314Shared32DirectPage0515
import Collatz.Community.Ledger.Row314Shared32DirectPage0567
import Collatz.Community.Ledger.Row314Shared32DirectPage0639
import Collatz.Community.Ledger.Row314Shared32DirectPage0665
import Collatz.Community.Ledger.Row314Shared32DirectPage0686
import Collatz.Community.Ledger.Row314Shared32DirectPage0810
import Collatz.Community.Ledger.Row314Shared32DirectPage0823
import Collatz.Community.Ledger.Row314Shared32DirectPage1051
import Collatz.Community.Ledger.Row314Shared32DirectPage1063

namespace CollatzConjecture.Row314Shared32DirectJoin40
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector769_2187 : Span 769 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 769 2187
    Row314Shared32DirectPage0515.sector769_6561 Row314Shared32DirectPage0823.sector2956_6561 Row314Shared32DirectPage0567.sector5143_6561
private theorem sector40_729 : Span 40 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 40 729
    Row314Shared32DirectPage1051.sector40_2187 sector769_2187 Row314Shared32DirectPage1063.sector1498_2187
private theorem sector283_729 : Span 283 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 283 729
    Row314Shared32DirectPage0810.sector283_2187 Row314Shared32DirectPage0665.sector1012_2187 Row314Shared32DirectPage0639.sector1741_2187
private theorem sector40_243 : Span 40 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 40 243
    sector40_729 sector283_729 Row314Shared32DirectPage0362.sector526_729
private theorem sector121_243 : Span 121 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 121 243
    Row314Shared32DirectPage0075.sector121_729 Row314Shared32DirectPage0074.sector364_729 Row314Shared32DirectPage0686.sector607_729
theorem sector40_81 : Span 40 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 40 81
    sector40_243 sector121_243 Row314Shared32DirectPage0463.sector202_243
#print axioms sector40_81
end CollatzConjecture.Row314Shared32DirectJoin40
