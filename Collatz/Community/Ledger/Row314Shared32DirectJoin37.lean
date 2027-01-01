import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0024
import Collatz.Community.Ledger.Row314Shared32DirectPage0047
import Collatz.Community.Ledger.Row314Shared32DirectPage0132
import Collatz.Community.Ledger.Row314Shared32DirectPage0325
import Collatz.Community.Ledger.Row314Shared32DirectPage0359
import Collatz.Community.Ledger.Row314Shared32DirectPage0364
import Collatz.Community.Ledger.Row314Shared32DirectPage0387
import Collatz.Community.Ledger.Row314Shared32DirectPage0391
import Collatz.Community.Ledger.Row314Shared32DirectPage0432
import Collatz.Community.Ledger.Row314Shared32DirectPage0441
import Collatz.Community.Ledger.Row314Shared32DirectPage0499
import Collatz.Community.Ledger.Row314Shared32DirectPage0584
import Collatz.Community.Ledger.Row314Shared32DirectPage0664
import Collatz.Community.Ledger.Row314Shared32DirectPage0708
import Collatz.Community.Ledger.Row314Shared32DirectPage0739
import Collatz.Community.Ledger.Row314Shared32DirectPage0870
import Collatz.Community.Ledger.Row314Shared32DirectPage0886
import Collatz.Community.Ledger.Row314Shared32DirectPage1017
import Collatz.Community.Ledger.Row314Shared32DirectPage1019

namespace CollatzConjecture.Row314Shared32DirectJoin37
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector37_729 : Span 37 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 37 729
    Row314Shared32DirectPage0499.sector37_2187 Row314Shared32DirectPage0584.sector766_2187 Row314Shared32DirectPage0391.sector1495_2187
private theorem sector523_729 : Span 523 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 523 729
    Row314Shared32DirectPage0387.sector523_2187 Row314Shared32DirectPage0024.sector1252_2187 Row314Shared32DirectPage0886.sector1981_2187
private theorem sector37_243 : Span 37 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 37 243
    sector37_729 Row314Shared32DirectPage1019.sector280_729 sector523_729
private theorem sector118_243 : Span 118 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 118 243
    Row314Shared32DirectPage0870.sector118_729 Row314Shared32DirectPage0047.sector361_729 Row314Shared32DirectPage0364.sector604_729
private theorem sector199_729 : Span 199 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 199 729
    Row314Shared32DirectPage1017.sector199_2187 Row314Shared32DirectPage0441.sector928_2187 Row314Shared32DirectPage0359.sector1657_2187
private theorem sector2143_2187 : Span 2143 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 2143 2187
    Row314Shared32DirectPage0739.sector2143_6561 Row314Shared32DirectPage0325.sector4330_6561 Row314Shared32DirectPage0664.sector6517_6561
private theorem sector685_729 : Span 685 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 685 729
    Row314Shared32DirectPage0432.sector685_2187 Row314Shared32DirectPage0708.sector1414_2187 sector2143_2187
private theorem sector199_243 : Span 199 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 199 243
    sector199_729 Row314Shared32DirectPage0132.sector442_729 sector685_729
theorem sector37_81 : Span 37 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 37 81
    sector37_243 sector118_243 sector199_243
#print axioms sector37_81
end CollatzConjecture.Row314Shared32DirectJoin37
