import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0010
import Collatz.Community.Ledger.Row314Shared32DirectPage0012
import Collatz.Community.Ledger.Row314Shared32DirectPage0179
import Collatz.Community.Ledger.Row314Shared32DirectPage0211
import Collatz.Community.Ledger.Row314Shared32DirectPage0258
import Collatz.Community.Ledger.Row314Shared32DirectPage0309
import Collatz.Community.Ledger.Row314Shared32DirectPage0316
import Collatz.Community.Ledger.Row314Shared32DirectPage0317
import Collatz.Community.Ledger.Row314Shared32DirectPage0364
import Collatz.Community.Ledger.Row314Shared32DirectPage0423
import Collatz.Community.Ledger.Row314Shared32DirectPage0473
import Collatz.Community.Ledger.Row314Shared32DirectPage0474
import Collatz.Community.Ledger.Row314Shared32DirectPage0499
import Collatz.Community.Ledger.Row314Shared32DirectPage0523
import Collatz.Community.Ledger.Row314Shared32DirectPage0543
import Collatz.Community.Ledger.Row314Shared32DirectPage0657
import Collatz.Community.Ledger.Row314Shared32DirectPage0672
import Collatz.Community.Ledger.Row314Shared32DirectPage0681
import Collatz.Community.Ledger.Row314Shared32DirectPage0687
import Collatz.Community.Ledger.Row314Shared32DirectPage0708
import Collatz.Community.Ledger.Row314Shared32DirectPage0818
import Collatz.Community.Ledger.Row314Shared32DirectPage0885
import Collatz.Community.Ledger.Row314Shared32DirectPage0895
import Collatz.Community.Ledger.Row314Shared32DirectPage0906
import Collatz.Community.Ledger.Row314Shared32DirectPage0910
import Collatz.Community.Ledger.Row314Shared32DirectPage0921
import Collatz.Community.Ledger.Row314Shared32DirectPage0962
import Collatz.Community.Ledger.Row314Shared32DirectPage0974
import Collatz.Community.Ledger.Row314Shared32DirectPage1027

namespace CollatzConjecture.Row314Shared32DirectJoin31
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector31_729 : Span 31 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 31 729
    Row314Shared32DirectPage0309.sector31_2187 Row314Shared32DirectPage0474.sector760_2187 Row314Shared32DirectPage0317.sector1489_2187
private theorem sector517_729 : Span 517 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 517 729
    Row314Shared32DirectPage0962.sector517_2187 Row314Shared32DirectPage0211.sector1246_2187 Row314Shared32DirectPage1027.sector1975_2187
private theorem sector31_243 : Span 31 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 31 243
    sector31_729 Row314Shared32DirectPage0010.sector274_729 sector517_729
private theorem sector112_729 : Span 112 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 112 729
    Row314Shared32DirectPage0499.sector112_2187 Row314Shared32DirectPage0012.sector841_2187 Row314Shared32DirectPage0672.sector1570_2187
private theorem sector355_729 : Span 355 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 355 729
    Row314Shared32DirectPage0657.sector355_2187 Row314Shared32DirectPage0910.sector1084_2187 Row314Shared32DirectPage0906.sector1813_2187
private theorem sector598_729 : Span 598 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 598 729
    Row314Shared32DirectPage0974.sector598_2187 Row314Shared32DirectPage0818.sector1327_2187 Row314Shared32DirectPage0179.sector2056_2187
private theorem sector112_243 : Span 112 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 112 243
    sector112_729 sector355_729 sector598_729
private theorem sector193_729 : Span 193 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 193 729
    Row314Shared32DirectPage0687.sector193_2187 Row314Shared32DirectPage0473.sector922_2187 Row314Shared32DirectPage0885.sector1651_2187
private theorem sector436_2187 : Span 436 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 436 2187
    Row314Shared32DirectPage0921.sector436_6561 Row314Shared32DirectPage0364.sector2623_6561 Row314Shared32DirectPage0895.sector4810_6561
private theorem sector436_729 : Span 436 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 436 729
    sector436_2187 Row314Shared32DirectPage0543.sector1165_2187 Row314Shared32DirectPage0708.sector1894_2187
private theorem sector679_2187 : Span 679 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 679 2187
    Row314Shared32DirectPage0523.sector679_6561 Row314Shared32DirectPage0258.sector2866_6561 Row314Shared32DirectPage0681.sector5053_6561
private theorem sector679_729 : Span 679 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 679 729
    sector679_2187 Row314Shared32DirectPage0316.sector1408_2187 Row314Shared32DirectPage0423.sector2137_2187
private theorem sector193_243 : Span 193 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 193 243
    sector193_729 sector436_729 sector679_729
theorem sector31_81 : Span 31 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 31 81
    sector31_243 sector112_243 sector193_243
#print axioms sector31_81
end CollatzConjecture.Row314Shared32DirectJoin31
