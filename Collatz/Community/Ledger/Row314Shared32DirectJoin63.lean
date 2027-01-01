import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0060
import Collatz.Community.Ledger.Row314Shared32DirectPage0200
import Collatz.Community.Ledger.Row314Shared32DirectPage0226
import Collatz.Community.Ledger.Row314Shared32DirectPage0232
import Collatz.Community.Ledger.Row314Shared32DirectPage0336
import Collatz.Community.Ledger.Row314Shared32DirectPage0354
import Collatz.Community.Ledger.Row314Shared32DirectPage0367
import Collatz.Community.Ledger.Row314Shared32DirectPage0405
import Collatz.Community.Ledger.Row314Shared32DirectPage0553
import Collatz.Community.Ledger.Row314Shared32DirectPage0571
import Collatz.Community.Ledger.Row314Shared32DirectPage0624
import Collatz.Community.Ledger.Row314Shared32DirectPage0660
import Collatz.Community.Ledger.Row314Shared32DirectPage0677
import Collatz.Community.Ledger.Row314Shared32DirectPage0724
import Collatz.Community.Ledger.Row314Shared32DirectPage0736
import Collatz.Community.Ledger.Row314Shared32DirectPage0749
import Collatz.Community.Ledger.Row314Shared32DirectPage0775
import Collatz.Community.Ledger.Row314Shared32DirectPage0811
import Collatz.Community.Ledger.Row314Shared32DirectPage0824
import Collatz.Community.Ledger.Row314Shared32DirectPage0829
import Collatz.Community.Ledger.Row314Shared32DirectPage0835
import Collatz.Community.Ledger.Row314Shared32DirectPage0842
import Collatz.Community.Ledger.Row314Shared32DirectPage0860
import Collatz.Community.Ledger.Row314Shared32DirectPage0873
import Collatz.Community.Ledger.Row314Shared32DirectPage0919
import Collatz.Community.Ledger.Row314Shared32DirectPage1035
import Collatz.Community.Ledger.Row314Shared32DirectPage1038

namespace CollatzConjecture.Row314Shared32DirectJoin63
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector63_729 : Span 63 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 63 729
    Row314Shared32DirectPage0736.sector63_2187 Row314Shared32DirectPage0775.sector792_2187 Row314Shared32DirectPage1038.sector1521_2187
private theorem sector306_729 : Span 306 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 306 729
    Row314Shared32DirectPage0571.sector306_2187 Row314Shared32DirectPage0860.sector1035_2187 Row314Shared32DirectPage0724.sector1764_2187
private theorem sector63_243 : Span 63 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 63 243
    sector63_729 sector306_729 Row314Shared32DirectPage0232.sector549_729
private theorem sector1602_2187 : Span 1602 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1602 2187
    Row314Shared32DirectPage0824.sector1602_6561 Row314Shared32DirectPage0919.sector3789_6561 Row314Shared32DirectPage0835.sector5976_6561
private theorem sector144_729 : Span 144 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 144 729
    Row314Shared32DirectPage0200.sector144_2187 Row314Shared32DirectPage0354.sector873_2187 sector1602_2187
private theorem sector387_729 : Span 387 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 387 729
    Row314Shared32DirectPage0367.sector387_2187 Row314Shared32DirectPage0405.sector1116_2187 Row314Shared32DirectPage1035.sector1845_2187
private theorem sector1359_2187 : Span 1359 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1359 2187
    Row314Shared32DirectPage0624.sector1359_6561 Row314Shared32DirectPage0811.sector3546_6561 Row314Shared32DirectPage0842.sector5733_6561
private theorem sector630_729 : Span 630 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 630 729
    Row314Shared32DirectPage0660.sector630_2187 sector1359_2187 Row314Shared32DirectPage0829.sector2088_2187
private theorem sector144_243 : Span 144 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 144 243
    sector144_729 sector387_729 sector630_729
private theorem sector225_729 : Span 225 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 225 729
    Row314Shared32DirectPage0873.sector225_2187 Row314Shared32DirectPage0677.sector954_2187 Row314Shared32DirectPage0060.sector1683_2187
private theorem sector711_729 : Span 711 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 711 729
    Row314Shared32DirectPage0553.sector711_2187 Row314Shared32DirectPage0749.sector1440_2187 Row314Shared32DirectPage0336.sector2169_2187
private theorem sector225_243 : Span 225 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 225 243
    sector225_729 Row314Shared32DirectPage0226.sector468_729 sector711_729
theorem sector63_81 : Span 63 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 63 81
    sector63_243 sector144_243 sector225_243
#print axioms sector63_81
end CollatzConjecture.Row314Shared32DirectJoin63
