import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0068
import Collatz.Community.Ledger.Row314Shared32DirectPage0122
import Collatz.Community.Ledger.Row314Shared32DirectPage0175
import Collatz.Community.Ledger.Row314Shared32DirectPage0234
import Collatz.Community.Ledger.Row314Shared32DirectPage0362
import Collatz.Community.Ledger.Row314Shared32DirectPage0365
import Collatz.Community.Ledger.Row314Shared32DirectPage0367
import Collatz.Community.Ledger.Row314Shared32DirectPage0387
import Collatz.Community.Ledger.Row314Shared32DirectPage0400
import Collatz.Community.Ledger.Row314Shared32DirectPage0402
import Collatz.Community.Ledger.Row314Shared32DirectPage0415
import Collatz.Community.Ledger.Row314Shared32DirectPage0489
import Collatz.Community.Ledger.Row314Shared32DirectPage0502
import Collatz.Community.Ledger.Row314Shared32DirectPage0651
import Collatz.Community.Ledger.Row314Shared32DirectPage0689
import Collatz.Community.Ledger.Row314Shared32DirectPage0695
import Collatz.Community.Ledger.Row314Shared32DirectPage0733
import Collatz.Community.Ledger.Row314Shared32DirectPage0835
import Collatz.Community.Ledger.Row314Shared32DirectPage0907
import Collatz.Community.Ledger.Row314Shared32DirectPage0925
import Collatz.Community.Ledger.Row314Shared32DirectPage0966
import Collatz.Community.Ledger.Row314Shared32DirectPage1060
import Collatz.Community.Ledger.Row314Shared32DirectPage1073

namespace CollatzConjecture.Row314Shared32DirectJoin42
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector285_729 : Span 285 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 285 729
    Row314Shared32DirectPage0966.sector285_2187 Row314Shared32DirectPage0402.sector1014_2187 Row314Shared32DirectPage0400.sector1743_2187
private theorem sector528_2187 : Span 528 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 528 2187
    Row314Shared32DirectPage0234.sector528_6561 Row314Shared32DirectPage0733.sector2715_6561 Row314Shared32DirectPage0367.sector4902_6561
private theorem sector528_729 : Span 528 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 528 729
    sector528_2187 Row314Shared32DirectPage0907.sector1257_2187 Row314Shared32DirectPage0387.sector1986_2187
private theorem sector42_243 : Span 42 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 42 243
    Row314Shared32DirectPage0415.sector42_729 sector285_729 sector528_729
private theorem sector366_729 : Span 366 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 366 729
    Row314Shared32DirectPage0502.sector366_2187 Row314Shared32DirectPage0489.sector1095_2187 Row314Shared32DirectPage0925.sector1824_2187
private theorem sector123_243 : Span 123 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 123 243
    Row314Shared32DirectPage0835.sector123_729 sector366_729 Row314Shared32DirectPage0365.sector609_729
private theorem sector1662_2187 : Span 1662 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1662 2187
    Row314Shared32DirectPage0695.sector1662_6561 Row314Shared32DirectPage0362.sector3849_6561 Row314Shared32DirectPage0122.sector6036_6561
private theorem sector204_729 : Span 204 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 204 729
    Row314Shared32DirectPage1073.sector204_2187 Row314Shared32DirectPage0068.sector933_2187 sector1662_2187
private theorem sector447_729 : Span 447 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 447 729
    Row314Shared32DirectPage0689.sector447_2187 Row314Shared32DirectPage1060.sector1176_2187 Row314Shared32DirectPage0175.sector1905_2187
private theorem sector204_243 : Span 204 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 204 243
    sector204_729 sector447_729 Row314Shared32DirectPage0651.sector690_729
theorem sector42_81 : Span 42 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 42 81
    sector42_243 sector123_243 sector204_243
#print axioms sector42_81
end CollatzConjecture.Row314Shared32DirectJoin42
