import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0009
import Collatz.Community.Ledger.Row314Shared32DirectPage0163
import Collatz.Community.Ledger.Row314Shared32DirectPage0214
import Collatz.Community.Ledger.Row314Shared32DirectPage0235
import Collatz.Community.Ledger.Row314Shared32DirectPage0261
import Collatz.Community.Ledger.Row314Shared32DirectPage0273
import Collatz.Community.Ledger.Row314Shared32DirectPage0323
import Collatz.Community.Ledger.Row314Shared32DirectPage0348
import Collatz.Community.Ledger.Row314Shared32DirectPage0453
import Collatz.Community.Ledger.Row314Shared32DirectPage0539
import Collatz.Community.Ledger.Row314Shared32DirectPage0552
import Collatz.Community.Ledger.Row314Shared32DirectPage0637
import Collatz.Community.Ledger.Row314Shared32DirectPage0670
import Collatz.Community.Ledger.Row314Shared32DirectPage0694
import Collatz.Community.Ledger.Row314Shared32DirectPage0731
import Collatz.Community.Ledger.Row314Shared32DirectPage0779
import Collatz.Community.Ledger.Row314Shared32DirectPage0797
import Collatz.Community.Ledger.Row314Shared32DirectPage0841
import Collatz.Community.Ledger.Row314Shared32DirectPage0940
import Collatz.Community.Ledger.Row314Shared32DirectPage0947
import Collatz.Community.Ledger.Row314Shared32DirectPage1001

namespace CollatzConjecture.Row314Shared32DirectJoin66
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector66_729 : Span 66 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 66 729
    Row314Shared32DirectPage0940.sector66_2187 Row314Shared32DirectPage0841.sector795_2187 Row314Shared32DirectPage0670.sector1524_2187
private theorem sector309_729 : Span 309 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 309 729
    Row314Shared32DirectPage0539.sector309_2187 Row314Shared32DirectPage0797.sector1038_2187 Row314Shared32DirectPage0235.sector1767_2187
private theorem sector552_729 : Span 552 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 552 729
    Row314Shared32DirectPage0552.sector552_2187 Row314Shared32DirectPage0261.sector1281_2187 Row314Shared32DirectPage0453.sector2010_2187
private theorem sector66_243 : Span 66 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 66 243
    sector66_729 sector309_729 sector552_729
private theorem sector390_729 : Span 390 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 390 729
    Row314Shared32DirectPage0348.sector390_2187 Row314Shared32DirectPage0273.sector1119_2187 Row314Shared32DirectPage1001.sector1848_2187
private theorem sector147_243 : Span 147 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 147 243
    Row314Shared32DirectPage0009.sector147_729 sector390_729 Row314Shared32DirectPage0214.sector633_729
private theorem sector228_729 : Span 228 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 228 729
    Row314Shared32DirectPage0947.sector228_2187 Row314Shared32DirectPage0731.sector957_2187 Row314Shared32DirectPage0163.sector1686_2187
private theorem sector714_729 : Span 714 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 714 729
    Row314Shared32DirectPage0694.sector714_2187 Row314Shared32DirectPage0779.sector1443_2187 Row314Shared32DirectPage0637.sector2172_2187
private theorem sector228_243 : Span 228 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 228 243
    sector228_729 Row314Shared32DirectPage0323.sector471_729 sector714_729
theorem sector66_81 : Span 66 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 66 81
    sector66_243 sector147_243 sector228_243
#print axioms sector66_81
end CollatzConjecture.Row314Shared32DirectJoin66
