import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0011
import Collatz.Community.Ledger.Row314Shared32DirectPage0042
import Collatz.Community.Ledger.Row314Shared32DirectPage0083
import Collatz.Community.Ledger.Row314Shared32DirectPage0125
import Collatz.Community.Ledger.Row314Shared32DirectPage0139
import Collatz.Community.Ledger.Row314Shared32DirectPage0174
import Collatz.Community.Ledger.Row314Shared32DirectPage0234
import Collatz.Community.Ledger.Row314Shared32DirectPage0242
import Collatz.Community.Ledger.Row314Shared32DirectPage0461
import Collatz.Community.Ledger.Row314Shared32DirectPage0463
import Collatz.Community.Ledger.Row314Shared32DirectPage0495
import Collatz.Community.Ledger.Row314Shared32DirectPage0579
import Collatz.Community.Ledger.Row314Shared32DirectPage0581
import Collatz.Community.Ledger.Row314Shared32DirectPage0590
import Collatz.Community.Ledger.Row314Shared32DirectPage0613
import Collatz.Community.Ledger.Row314Shared32DirectPage0681
import Collatz.Community.Ledger.Row314Shared32DirectPage0695
import Collatz.Community.Ledger.Row314Shared32DirectPage0721
import Collatz.Community.Ledger.Row314Shared32DirectPage0728
import Collatz.Community.Ledger.Row314Shared32DirectPage0748
import Collatz.Community.Ledger.Row314Shared32DirectPage0837
import Collatz.Community.Ledger.Row314Shared32DirectPage0839
import Collatz.Community.Ledger.Row314Shared32DirectPage0916
import Collatz.Community.Ledger.Row314Shared32DirectPage0983
import Collatz.Community.Ledger.Row314Shared32DirectPage1021
import Collatz.Community.Ledger.Row314Shared32DirectPage1033
import Collatz.Community.Ledger.Row314Shared32DirectPage1039

namespace CollatzConjecture.Row314Shared32DirectJoin55
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector55_729 : Span 55 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 55 729
    Row314Shared32DirectPage0495.sector55_2187 Row314Shared32DirectPage0695.sector784_2187 Row314Shared32DirectPage1039.sector1513_2187
private theorem sector298_729 : Span 298 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 298 729
    Row314Shared32DirectPage0613.sector298_2187 Row314Shared32DirectPage0579.sector1027_2187 Row314Shared32DirectPage0083.sector1756_2187
private theorem sector1999_2187 : Span 1999 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1999 2187
    Row314Shared32DirectPage0242.sector1999_6561 Row314Shared32DirectPage0590.sector4186_6561 Row314Shared32DirectPage0837.sector6373_6561
private theorem sector541_729 : Span 541 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 541 729
    Row314Shared32DirectPage0721.sector541_2187 Row314Shared32DirectPage0728.sector1270_2187 sector1999_2187
private theorem sector55_243 : Span 55 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 55 243
    sector55_729 sector298_729 sector541_729
private theorem sector136_729 : Span 136 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 136 729
    Row314Shared32DirectPage1021.sector136_2187 Row314Shared32DirectPage0461.sector865_2187 Row314Shared32DirectPage0748.sector1594_2187
private theorem sector622_729 : Span 622 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 622 729
    Row314Shared32DirectPage0234.sector622_2187 Row314Shared32DirectPage0125.sector1351_2187 Row314Shared32DirectPage1033.sector2080_2187
private theorem sector136_243 : Span 136 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 136 243
    sector136_729 Row314Shared32DirectPage0681.sector379_729 sector622_729
private theorem sector217_729 : Span 217 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 217 729
    Row314Shared32DirectPage0839.sector217_2187 Row314Shared32DirectPage0139.sector946_2187 Row314Shared32DirectPage0983.sector1675_2187
private theorem sector460_729 : Span 460 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 460 729
    Row314Shared32DirectPage0011.sector460_2187 Row314Shared32DirectPage0581.sector1189_2187 Row314Shared32DirectPage0463.sector1918_2187
private theorem sector703_729 : Span 703 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 703 729
    Row314Shared32DirectPage0042.sector703_2187 Row314Shared32DirectPage0916.sector1432_2187 Row314Shared32DirectPage0174.sector2161_2187
private theorem sector217_243 : Span 217 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 217 243
    sector217_729 sector460_729 sector703_729
theorem sector55_81 : Span 55 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 55 81
    sector55_243 sector136_243 sector217_243
#print axioms sector55_81
end CollatzConjecture.Row314Shared32DirectJoin55
