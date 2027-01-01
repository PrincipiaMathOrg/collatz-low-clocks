import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0004
import Collatz.Community.Ledger.Row314Shared32DirectPage0101
import Collatz.Community.Ledger.Row314Shared32DirectPage0121
import Collatz.Community.Ledger.Row314Shared32DirectPage0178
import Collatz.Community.Ledger.Row314Shared32DirectPage0229
import Collatz.Community.Ledger.Row314Shared32DirectPage0304
import Collatz.Community.Ledger.Row314Shared32DirectPage0309
import Collatz.Community.Ledger.Row314Shared32DirectPage0380
import Collatz.Community.Ledger.Row314Shared32DirectPage0409
import Collatz.Community.Ledger.Row314Shared32DirectPage0467
import Collatz.Community.Ledger.Row314Shared32DirectPage0488
import Collatz.Community.Ledger.Row314Shared32DirectPage0500
import Collatz.Community.Ledger.Row314Shared32DirectPage0540
import Collatz.Community.Ledger.Row314Shared32DirectPage0684
import Collatz.Community.Ledger.Row314Shared32DirectPage0710
import Collatz.Community.Ledger.Row314Shared32DirectPage0731
import Collatz.Community.Ledger.Row314Shared32DirectPage0794
import Collatz.Community.Ledger.Row314Shared32DirectPage0882
import Collatz.Community.Ledger.Row314Shared32DirectPage1026

namespace CollatzConjecture.Row314Shared32DirectJoin16
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector16_729 : Span 16 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 16 729
    Row314Shared32DirectPage0467.sector16_2187 Row314Shared32DirectPage0229.sector745_2187 Row314Shared32DirectPage0882.sector1474_2187
private theorem sector502_729 : Span 502 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 502 729
    Row314Shared32DirectPage0101.sector502_2187 Row314Shared32DirectPage0178.sector1231_2187 Row314Shared32DirectPage1026.sector1960_2187
private theorem sector16_243 : Span 16 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 16 243
    sector16_729 Row314Shared32DirectPage0004.sector259_729 sector502_729
private theorem sector340_729 : Span 340 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 340 729
    Row314Shared32DirectPage0500.sector340_2187 Row314Shared32DirectPage0488.sector1069_2187 Row314Shared32DirectPage0309.sector1798_2187
private theorem sector583_729 : Span 583 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 583 729
    Row314Shared32DirectPage0409.sector583_2187 Row314Shared32DirectPage0540.sector1312_2187 Row314Shared32DirectPage0710.sector2041_2187
private theorem sector97_243 : Span 97 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 97 243
    Row314Shared32DirectPage0121.sector97_729 sector340_729 sector583_729
private theorem sector664_729 : Span 664 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 664 729
    Row314Shared32DirectPage0794.sector664_2187 Row314Shared32DirectPage0304.sector1393_2187 Row314Shared32DirectPage0731.sector2122_2187
private theorem sector178_243 : Span 178 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 178 243
    Row314Shared32DirectPage0380.sector178_729 Row314Shared32DirectPage0684.sector421_729 sector664_729
theorem sector16_81 : Span 16 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 16 81
    sector16_243 sector97_243 sector178_243
#print axioms sector16_81
end CollatzConjecture.Row314Shared32DirectJoin16
