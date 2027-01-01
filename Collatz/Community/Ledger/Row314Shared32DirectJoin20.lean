import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0016
import Collatz.Community.Ledger.Row314Shared32DirectPage0046
import Collatz.Community.Ledger.Row314Shared32DirectPage0065
import Collatz.Community.Ledger.Row314Shared32DirectPage0098
import Collatz.Community.Ledger.Row314Shared32DirectPage0119
import Collatz.Community.Ledger.Row314Shared32DirectPage0260
import Collatz.Community.Ledger.Row314Shared32DirectPage0276
import Collatz.Community.Ledger.Row314Shared32DirectPage0333
import Collatz.Community.Ledger.Row314Shared32DirectPage0349
import Collatz.Community.Ledger.Row314Shared32DirectPage0369
import Collatz.Community.Ledger.Row314Shared32DirectPage0524
import Collatz.Community.Ledger.Row314Shared32DirectPage0529
import Collatz.Community.Ledger.Row314Shared32DirectPage0559
import Collatz.Community.Ledger.Row314Shared32DirectPage0596
import Collatz.Community.Ledger.Row314Shared32DirectPage0602
import Collatz.Community.Ledger.Row314Shared32DirectPage0635
import Collatz.Community.Ledger.Row314Shared32DirectPage0788
import Collatz.Community.Ledger.Row314Shared32DirectPage0923
import Collatz.Community.Ledger.Row314Shared32DirectPage0934
import Collatz.Community.Ledger.Row314Shared32DirectPage0981
import Collatz.Community.Ledger.Row314Shared32DirectPage0982
import Collatz.Community.Ledger.Row314Shared32DirectPage1027
import Collatz.Community.Ledger.Row314Shared32DirectPage1049

namespace CollatzConjecture.Row314Shared32DirectJoin20
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector263_729 : Span 263 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 263 729
    Row314Shared32DirectPage0349.sector263_2187 Row314Shared32DirectPage0934.sector992_2187 Row314Shared32DirectPage0596.sector1721_2187
private theorem sector506_2187 : Span 506 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 506 2187
    Row314Shared32DirectPage0524.sector506_6561 Row314Shared32DirectPage0276.sector2693_6561 Row314Shared32DirectPage1049.sector4880_6561
private theorem sector506_729 : Span 506 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 506 729
    sector506_2187 Row314Shared32DirectPage0529.sector1235_2187 Row314Shared32DirectPage0982.sector1964_2187
private theorem sector20_243 : Span 20 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 20 243
    Row314Shared32DirectPage0788.sector20_729 sector263_729 sector506_729
private theorem sector101_729 : Span 101 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 101 729
    Row314Shared32DirectPage0635.sector101_2187 Row314Shared32DirectPage1027.sector830_2187 Row314Shared32DirectPage0559.sector1559_2187
private theorem sector344_729 : Span 344 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 344 729
    Row314Shared32DirectPage0119.sector344_2187 Row314Shared32DirectPage0333.sector1073_2187 Row314Shared32DirectPage0260.sector1802_2187
private theorem sector587_729 : Span 587 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 587 729
    Row314Shared32DirectPage0923.sector587_2187 Row314Shared32DirectPage0602.sector1316_2187 Row314Shared32DirectPage0981.sector2045_2187
private theorem sector101_243 : Span 101 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 101 243
    sector101_729 sector344_729 sector587_729
private theorem sector425_729 : Span 425 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 425 729
    Row314Shared32DirectPage0369.sector425_2187 Row314Shared32DirectPage0065.sector1154_2187 Row314Shared32DirectPage0016.sector1883_2187
private theorem sector182_243 : Span 182 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 182 243
    Row314Shared32DirectPage0046.sector182_729 sector425_729 Row314Shared32DirectPage0098.sector668_729
theorem sector20_81 : Span 20 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 20 81
    sector20_243 sector101_243 sector182_243
#print axioms sector20_81
end CollatzConjecture.Row314Shared32DirectJoin20
