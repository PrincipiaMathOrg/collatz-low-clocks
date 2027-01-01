import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0027
import Collatz.Community.Ledger.Row314Shared32DirectPage0034
import Collatz.Community.Ledger.Row314Shared32DirectPage0077
import Collatz.Community.Ledger.Row314Shared32DirectPage0107
import Collatz.Community.Ledger.Row314Shared32DirectPage0122
import Collatz.Community.Ledger.Row314Shared32DirectPage0283
import Collatz.Community.Ledger.Row314Shared32DirectPage0286
import Collatz.Community.Ledger.Row314Shared32DirectPage0381
import Collatz.Community.Ledger.Row314Shared32DirectPage0439
import Collatz.Community.Ledger.Row314Shared32DirectPage0500
import Collatz.Community.Ledger.Row314Shared32DirectPage0643
import Collatz.Community.Ledger.Row314Shared32DirectPage0766
import Collatz.Community.Ledger.Row314Shared32DirectPage0807
import Collatz.Community.Ledger.Row314Shared32DirectPage0888
import Collatz.Community.Ledger.Row314Shared32DirectPage0977
import Collatz.Community.Ledger.Row314Shared32DirectPage0989
import Collatz.Community.Ledger.Row314Shared32DirectPage0996
import Collatz.Community.Ledger.Row314Shared32DirectPage1023
import Collatz.Community.Ledger.Row314Shared32DirectPage1044

namespace CollatzConjecture.Row314Shared32DirectJoin15
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector15_243 : Span 15 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 15 243
    Row314Shared32DirectPage0807.sector15_729 Row314Shared32DirectPage0122.sector258_729 Row314Shared32DirectPage0077.sector501_729
private theorem sector96_2187 : Span 96 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 96 2187
    Row314Shared32DirectPage0766.sector96_6561 Row314Shared32DirectPage0996.sector2283_6561 Row314Shared32DirectPage0283.sector4470_6561
private theorem sector96_729 : Span 96 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 96 729
    sector96_2187 Row314Shared32DirectPage0034.sector825_2187 Row314Shared32DirectPage0643.sector1554_2187
private theorem sector582_729 : Span 582 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 582 729
    Row314Shared32DirectPage0286.sector582_2187 Row314Shared32DirectPage0439.sector1311_2187 Row314Shared32DirectPage0888.sector2040_2187
private theorem sector96_243 : Span 96 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 96 243
    sector96_729 Row314Shared32DirectPage0027.sector339_729 sector582_729
private theorem sector906_2187 : Span 906 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 906 2187
    Row314Shared32DirectPage0989.sector906_6561 Row314Shared32DirectPage1044.sector3093_6561 Row314Shared32DirectPage0977.sector5280_6561
private theorem sector177_729 : Span 177 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 177 729
    Row314Shared32DirectPage0500.sector177_2187 sector906_2187 Row314Shared32DirectPage1023.sector1635_2187
private theorem sector177_243 : Span 177 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 177 243
    sector177_729 Row314Shared32DirectPage0107.sector420_729 Row314Shared32DirectPage0381.sector663_729
theorem sector15_81 : Span 15 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 15 81
    sector15_243 sector96_243 sector177_243
#print axioms sector15_81
end CollatzConjecture.Row314Shared32DirectJoin15
