import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0023
import Collatz.Community.Ledger.Row314Shared32DirectPage0030
import Collatz.Community.Ledger.Row314Shared32DirectPage0063
import Collatz.Community.Ledger.Row314Shared32DirectPage0129
import Collatz.Community.Ledger.Row314Shared32DirectPage0160
import Collatz.Community.Ledger.Row314Shared32DirectPage0191
import Collatz.Community.Ledger.Row314Shared32DirectPage0297
import Collatz.Community.Ledger.Row314Shared32DirectPage0329
import Collatz.Community.Ledger.Row314Shared32DirectPage0395
import Collatz.Community.Ledger.Row314Shared32DirectPage0457
import Collatz.Community.Ledger.Row314Shared32DirectPage0493
import Collatz.Community.Ledger.Row314Shared32DirectPage0613
import Collatz.Community.Ledger.Row314Shared32DirectPage0626
import Collatz.Community.Ledger.Row314Shared32DirectPage0642
import Collatz.Community.Ledger.Row314Shared32DirectPage0644
import Collatz.Community.Ledger.Row314Shared32DirectPage0666
import Collatz.Community.Ledger.Row314Shared32DirectPage0671
import Collatz.Community.Ledger.Row314Shared32DirectPage0679
import Collatz.Community.Ledger.Row314Shared32DirectPage0705
import Collatz.Community.Ledger.Row314Shared32DirectPage0722
import Collatz.Community.Ledger.Row314Shared32DirectPage0835
import Collatz.Community.Ledger.Row314Shared32DirectPage0858
import Collatz.Community.Ledger.Row314Shared32DirectPage0916
import Collatz.Community.Ledger.Row314Shared32DirectPage0941
import Collatz.Community.Ledger.Row314Shared32DirectPage0954
import Collatz.Community.Ledger.Row314Shared32DirectPage1024
import Collatz.Community.Ledger.Row314Shared32DirectPage1055

namespace CollatzConjecture.Row314Shared32DirectJoin09
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector252_729 : Span 252 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 252 729
    Row314Shared32DirectPage0030.sector252_2187 Row314Shared32DirectPage0954.sector981_2187 Row314Shared32DirectPage1024.sector1710_2187
private theorem sector495_729 : Span 495 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 495 729
    Row314Shared32DirectPage0613.sector495_2187 Row314Shared32DirectPage0160.sector1224_2187 Row314Shared32DirectPage0395.sector1953_2187
private theorem sector9_243 : Span 9 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 9 243
    Row314Shared32DirectPage0916.sector9_729 sector252_729 sector495_729
private theorem sector90_729 : Span 90 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 90 729
    Row314Shared32DirectPage0191.sector90_2187 Row314Shared32DirectPage0129.sector819_2187 Row314Shared32DirectPage0626.sector1548_2187
private theorem sector333_729 : Span 333 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 333 729
    Row314Shared32DirectPage0679.sector333_2187 Row314Shared32DirectPage0666.sector1062_2187 Row314Shared32DirectPage0705.sector1791_2187
private theorem sector576_2187 : Span 576 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 576 2187
    Row314Shared32DirectPage0671.sector576_6561 Row314Shared32DirectPage0835.sector2763_6561 Row314Shared32DirectPage0941.sector4950_6561
private theorem sector576_729 : Span 576 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 576 729
    sector576_2187 Row314Shared32DirectPage0644.sector1305_2187 Row314Shared32DirectPage0297.sector2034_2187
private theorem sector90_243 : Span 90 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 90 243
    sector90_729 sector333_729 sector576_729
private theorem sector171_729 : Span 171 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 171 729
    Row314Shared32DirectPage0063.sector171_2187 Row314Shared32DirectPage0023.sector900_2187 Row314Shared32DirectPage0642.sector1629_2187
private theorem sector414_729 : Span 414 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 414 729
    Row314Shared32DirectPage1055.sector414_2187 Row314Shared32DirectPage0858.sector1143_2187 Row314Shared32DirectPage0493.sector1872_2187
private theorem sector657_729 : Span 657 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 657 729
    Row314Shared32DirectPage0722.sector657_2187 Row314Shared32DirectPage0457.sector1386_2187 Row314Shared32DirectPage0329.sector2115_2187
private theorem sector171_243 : Span 171 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 171 243
    sector171_729 sector414_729 sector657_729
theorem sector9_81 : Span 9 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 9 81
    sector9_243 sector90_243 sector171_243
#print axioms sector9_81
end CollatzConjecture.Row314Shared32DirectJoin09
