import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0050
import Collatz.Community.Ledger.Row314Shared32DirectPage0067
import Collatz.Community.Ledger.Row314Shared32DirectPage0116
import Collatz.Community.Ledger.Row314Shared32DirectPage0223
import Collatz.Community.Ledger.Row314Shared32DirectPage0237
import Collatz.Community.Ledger.Row314Shared32DirectPage0267
import Collatz.Community.Ledger.Row314Shared32DirectPage0304
import Collatz.Community.Ledger.Row314Shared32DirectPage0343
import Collatz.Community.Ledger.Row314Shared32DirectPage0379
import Collatz.Community.Ledger.Row314Shared32DirectPage0384
import Collatz.Community.Ledger.Row314Shared32DirectPage0418
import Collatz.Community.Ledger.Row314Shared32DirectPage0450
import Collatz.Community.Ledger.Row314Shared32DirectPage0464
import Collatz.Community.Ledger.Row314Shared32DirectPage0498
import Collatz.Community.Ledger.Row314Shared32DirectPage0595
import Collatz.Community.Ledger.Row314Shared32DirectPage0641
import Collatz.Community.Ledger.Row314Shared32DirectPage0753
import Collatz.Community.Ledger.Row314Shared32DirectPage0767
import Collatz.Community.Ledger.Row314Shared32DirectPage0776
import Collatz.Community.Ledger.Row314Shared32DirectPage0854
import Collatz.Community.Ledger.Row314Shared32DirectPage0876
import Collatz.Community.Ledger.Row314Shared32DirectPage1000
import Collatz.Community.Ledger.Row314Shared32DirectPage1033

namespace CollatzConjecture.Row314Shared32DirectJoin10
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector10_729 : Span 10 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 10 729
    Row314Shared32DirectPage0384.sector10_2187 Row314Shared32DirectPage0876.sector739_2187 Row314Shared32DirectPage0237.sector1468_2187
private theorem sector253_729 : Span 253 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 253 729
    Row314Shared32DirectPage0267.sector253_2187 Row314Shared32DirectPage0753.sector982_2187 Row314Shared32DirectPage1033.sector1711_2187
private theorem sector496_729 : Span 496 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 496 729
    Row314Shared32DirectPage0343.sector496_2187 Row314Shared32DirectPage0223.sector1225_2187 Row314Shared32DirectPage0464.sector1954_2187
private theorem sector10_243 : Span 10 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 10 243
    sector10_729 sector253_729 sector496_729
private theorem sector91_729 : Span 91 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 91 729
    Row314Shared32DirectPage0767.sector91_2187 Row314Shared32DirectPage0304.sector820_2187 Row314Shared32DirectPage0116.sector1549_2187
private theorem sector334_729 : Span 334 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 334 729
    Row314Shared32DirectPage0379.sector334_2187 Row314Shared32DirectPage0050.sector1063_2187 Row314Shared32DirectPage0595.sector1792_2187
private theorem sector91_243 : Span 91 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 91 243
    sector91_729 sector334_729 Row314Shared32DirectPage0498.sector577_729
private theorem sector172_729 : Span 172 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 172 729
    Row314Shared32DirectPage0418.sector172_2187 Row314Shared32DirectPage0776.sector901_2187 Row314Shared32DirectPage0641.sector1630_2187
private theorem sector415_729 : Span 415 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 415 729
    Row314Shared32DirectPage1000.sector415_2187 Row314Shared32DirectPage0067.sector1144_2187 Row314Shared32DirectPage0854.sector1873_2187
private theorem sector172_243 : Span 172 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 172 243
    sector172_729 sector415_729 Row314Shared32DirectPage0450.sector658_729
theorem sector10_81 : Span 10 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 10 81
    sector10_243 sector91_243 sector172_243
#print axioms sector10_81
end CollatzConjecture.Row314Shared32DirectJoin10
