import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0041
import Collatz.Community.Ledger.Row314Shared32DirectPage0064
import Collatz.Community.Ledger.Row314Shared32DirectPage0195
import Collatz.Community.Ledger.Row314Shared32DirectPage0247
import Collatz.Community.Ledger.Row314Shared32DirectPage0254
import Collatz.Community.Ledger.Row314Shared32DirectPage0331
import Collatz.Community.Ledger.Row314Shared32DirectPage0365
import Collatz.Community.Ledger.Row314Shared32DirectPage0390
import Collatz.Community.Ledger.Row314Shared32DirectPage0437
import Collatz.Community.Ledger.Row314Shared32DirectPage0503
import Collatz.Community.Ledger.Row314Shared32DirectPage0561
import Collatz.Community.Ledger.Row314Shared32DirectPage0569
import Collatz.Community.Ledger.Row314Shared32DirectPage0585
import Collatz.Community.Ledger.Row314Shared32DirectPage0594
import Collatz.Community.Ledger.Row314Shared32DirectPage0599
import Collatz.Community.Ledger.Row314Shared32DirectPage0614
import Collatz.Community.Ledger.Row314Shared32DirectPage0647
import Collatz.Community.Ledger.Row314Shared32DirectPage0880
import Collatz.Community.Ledger.Row314Shared32DirectPage0930
import Collatz.Community.Ledger.Row314Shared32DirectPage1044
import Collatz.Community.Ledger.Row314Shared32DirectPage1071

namespace CollatzConjecture.Row314Shared32DirectJoin64
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector307_729 : Span 307 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 307 729
    Row314Shared32DirectPage0614.sector307_2187 Row314Shared32DirectPage0390.sector1036_2187 Row314Shared32DirectPage0437.sector1765_2187
private theorem sector550_729 : Span 550 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 550 729
    Row314Shared32DirectPage0041.sector550_2187 Row314Shared32DirectPage0880.sector1279_2187 Row314Shared32DirectPage0585.sector2008_2187
private theorem sector64_243 : Span 64 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 64 243
    Row314Shared32DirectPage0254.sector64_729 sector307_729 sector550_729
private theorem sector388_729 : Span 388 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 388 729
    Row314Shared32DirectPage1071.sector388_2187 Row314Shared32DirectPage1044.sector1117_2187 Row314Shared32DirectPage0594.sector1846_2187
private theorem sector145_243 : Span 145 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 145 243
    Row314Shared32DirectPage0195.sector145_729 sector388_729 Row314Shared32DirectPage0365.sector631_729
private theorem sector226_729 : Span 226 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 226 729
    Row314Shared32DirectPage0569.sector226_2187 Row314Shared32DirectPage0064.sector955_2187 Row314Shared32DirectPage0930.sector1684_2187
private theorem sector469_729 : Span 469 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 469 729
    Row314Shared32DirectPage0503.sector469_2187 Row314Shared32DirectPage0247.sector1198_2187 Row314Shared32DirectPage0647.sector1927_2187
private theorem sector712_729 : Span 712 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 712 729
    Row314Shared32DirectPage0599.sector712_2187 Row314Shared32DirectPage0331.sector1441_2187 Row314Shared32DirectPage0561.sector2170_2187
private theorem sector226_243 : Span 226 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 226 243
    sector226_729 sector469_729 sector712_729
theorem sector64_81 : Span 64 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 64 81
    sector64_243 sector145_243 sector226_243
#print axioms sector64_81
end CollatzConjecture.Row314Shared32DirectJoin64
