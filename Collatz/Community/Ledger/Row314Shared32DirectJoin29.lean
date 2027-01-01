import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0032
import Collatz.Community.Ledger.Row314Shared32DirectPage0043
import Collatz.Community.Ledger.Row314Shared32DirectPage0052
import Collatz.Community.Ledger.Row314Shared32DirectPage0216
import Collatz.Community.Ledger.Row314Shared32DirectPage0228
import Collatz.Community.Ledger.Row314Shared32DirectPage0242
import Collatz.Community.Ledger.Row314Shared32DirectPage0251
import Collatz.Community.Ledger.Row314Shared32DirectPage0268
import Collatz.Community.Ledger.Row314Shared32DirectPage0300
import Collatz.Community.Ledger.Row314Shared32DirectPage0346
import Collatz.Community.Ledger.Row314Shared32DirectPage0373
import Collatz.Community.Ledger.Row314Shared32DirectPage0664
import Collatz.Community.Ledger.Row314Shared32DirectPage0745
import Collatz.Community.Ledger.Row314Shared32DirectPage0790
import Collatz.Community.Ledger.Row314Shared32DirectPage0826
import Collatz.Community.Ledger.Row314Shared32DirectPage0868
import Collatz.Community.Ledger.Row314Shared32DirectPage0892
import Collatz.Community.Ledger.Row314Shared32DirectPage0893
import Collatz.Community.Ledger.Row314Shared32DirectPage1062

namespace CollatzConjecture.Row314Shared32DirectJoin29
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector1730_2187 : Span 1730 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1730 2187
    Row314Shared32DirectPage0373.sector1730_6561 Row314Shared32DirectPage0892.sector3917_6561 Row314Shared32DirectPage0868.sector6104_6561
private theorem sector272_729 : Span 272 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 272 729
    Row314Shared32DirectPage0032.sector272_2187 Row314Shared32DirectPage0043.sector1001_2187 sector1730_2187
private theorem sector515_729 : Span 515 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 515 729
    Row314Shared32DirectPage0346.sector515_2187 Row314Shared32DirectPage1062.sector1244_2187 Row314Shared32DirectPage0826.sector1973_2187
private theorem sector29_243 : Span 29 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 29 243
    Row314Shared32DirectPage0893.sector29_729 sector272_729 sector515_729
private theorem sector110_243 : Span 110 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 110 243
    Row314Shared32DirectPage0790.sector110_729 Row314Shared32DirectPage0242.sector353_729 Row314Shared32DirectPage0216.sector596_729
private theorem sector191_729 : Span 191 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 191 729
    Row314Shared32DirectPage0268.sector191_2187 Row314Shared32DirectPage0745.sector920_2187 Row314Shared32DirectPage0228.sector1649_2187
private theorem sector677_729 : Span 677 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 677 729
    Row314Shared32DirectPage0664.sector677_2187 Row314Shared32DirectPage0300.sector1406_2187 Row314Shared32DirectPage0251.sector2135_2187
private theorem sector191_243 : Span 191 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 191 243
    sector191_729 Row314Shared32DirectPage0052.sector434_729 sector677_729
theorem sector29_81 : Span 29 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 29 81
    sector29_243 sector110_243 sector191_243
#print axioms sector29_81
end CollatzConjecture.Row314Shared32DirectJoin29
