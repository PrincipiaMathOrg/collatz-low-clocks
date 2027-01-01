import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0084
import Collatz.Community.Ledger.Row314Shared32DirectPage0262
import Collatz.Community.Ledger.Row314Shared32DirectPage0264
import Collatz.Community.Ledger.Row314Shared32DirectPage0320
import Collatz.Community.Ledger.Row314Shared32DirectPage0341
import Collatz.Community.Ledger.Row314Shared32DirectPage0411
import Collatz.Community.Ledger.Row314Shared32DirectPage0483
import Collatz.Community.Ledger.Row314Shared32DirectPage0490
import Collatz.Community.Ledger.Row314Shared32DirectPage0538
import Collatz.Community.Ledger.Row314Shared32DirectPage0618
import Collatz.Community.Ledger.Row314Shared32DirectPage0625
import Collatz.Community.Ledger.Row314Shared32DirectPage0672
import Collatz.Community.Ledger.Row314Shared32DirectPage0682
import Collatz.Community.Ledger.Row314Shared32DirectPage0697
import Collatz.Community.Ledger.Row314Shared32DirectPage0801
import Collatz.Community.Ledger.Row314Shared32DirectPage0812
import Collatz.Community.Ledger.Row314Shared32DirectPage0819
import Collatz.Community.Ledger.Row314Shared32DirectPage0871
import Collatz.Community.Ledger.Row314Shared32DirectPage0878
import Collatz.Community.Ledger.Row314Shared32DirectPage0884
import Collatz.Community.Ledger.Row314Shared32DirectPage0907
import Collatz.Community.Ledger.Row314Shared32DirectPage0967
import Collatz.Community.Ledger.Row314Shared32DirectPage0968
import Collatz.Community.Ledger.Row314Shared32DirectPage0978
import Collatz.Community.Ledger.Row314Shared32DirectPage0998
import Collatz.Community.Ledger.Row314Shared32DirectPage1045
import Collatz.Community.Ledger.Row314Shared32DirectPage1063

namespace CollatzConjecture.Row314Shared32DirectJoin60
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector60_729 : Span 60 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 60 729
    Row314Shared32DirectPage0968.sector60_2187 Row314Shared32DirectPage0801.sector789_2187 Row314Shared32DirectPage1063.sector1518_2187
private theorem sector303_729 : Span 303 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 303 729
    Row314Shared32DirectPage0538.sector303_2187 Row314Shared32DirectPage0262.sector1032_2187 Row314Shared32DirectPage0264.sector1761_2187
private theorem sector1275_2187 : Span 1275 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1275 2187
    Row314Shared32DirectPage0625.sector1275_6561 Row314Shared32DirectPage1045.sector3462_6561 Row314Shared32DirectPage0618.sector5649_6561
private theorem sector546_729 : Span 546 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 546 729
    Row314Shared32DirectPage0320.sector546_2187 sector1275_2187 Row314Shared32DirectPage0084.sector2004_2187
private theorem sector60_243 : Span 60 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 60 243
    sector60_729 sector303_729 sector546_729
private theorem sector627_729 : Span 627 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 627 729
    Row314Shared32DirectPage0483.sector627_2187 Row314Shared32DirectPage0819.sector1356_2187 Row314Shared32DirectPage0672.sector2085_2187
private theorem sector141_243 : Span 141 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 141 243
    Row314Shared32DirectPage0682.sector141_729 Row314Shared32DirectPage0341.sector384_729 sector627_729
private theorem sector222_729 : Span 222 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 222 729
    Row314Shared32DirectPage0967.sector222_2187 Row314Shared32DirectPage0878.sector951_2187 Row314Shared32DirectPage0884.sector1680_2187
private theorem sector465_729 : Span 465 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 465 729
    Row314Shared32DirectPage0411.sector465_2187 Row314Shared32DirectPage0978.sector1194_2187 Row314Shared32DirectPage0907.sector1923_2187
private theorem sector1437_2187 : Span 1437 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1437 2187
    Row314Shared32DirectPage0998.sector1437_6561 Row314Shared32DirectPage0871.sector3624_6561 Row314Shared32DirectPage0697.sector5811_6561
private theorem sector708_729 : Span 708 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 708 729
    Row314Shared32DirectPage0490.sector708_2187 sector1437_2187 Row314Shared32DirectPage0812.sector2166_2187
private theorem sector222_243 : Span 222 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 222 243
    sector222_729 sector465_729 sector708_729
theorem sector60_81 : Span 60 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 60 81
    sector60_243 sector141_243 sector222_243
#print axioms sector60_81
end CollatzConjecture.Row314Shared32DirectJoin60
