import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0067
import Collatz.Community.Ledger.Row314Shared32DirectPage0097
import Collatz.Community.Ledger.Row314Shared32DirectPage0103
import Collatz.Community.Ledger.Row314Shared32DirectPage0173
import Collatz.Community.Ledger.Row314Shared32DirectPage0219
import Collatz.Community.Ledger.Row314Shared32DirectPage0357
import Collatz.Community.Ledger.Row314Shared32DirectPage0363
import Collatz.Community.Ledger.Row314Shared32DirectPage0484
import Collatz.Community.Ledger.Row314Shared32DirectPage0510
import Collatz.Community.Ledger.Row314Shared32DirectPage0522
import Collatz.Community.Ledger.Row314Shared32DirectPage0528
import Collatz.Community.Ledger.Row314Shared32DirectPage0606
import Collatz.Community.Ledger.Row314Shared32DirectPage0617
import Collatz.Community.Ledger.Row314Shared32DirectPage0627
import Collatz.Community.Ledger.Row314Shared32DirectPage0629
import Collatz.Community.Ledger.Row314Shared32DirectPage0719
import Collatz.Community.Ledger.Row314Shared32DirectPage0727
import Collatz.Community.Ledger.Row314Shared32DirectPage0782
import Collatz.Community.Ledger.Row314Shared32DirectPage0796
import Collatz.Community.Ledger.Row314Shared32DirectPage0919
import Collatz.Community.Ledger.Row314Shared32DirectPage0992
import Collatz.Community.Ledger.Row314Shared32DirectPage1024
import Collatz.Community.Ledger.Row314Shared32DirectPage1053

namespace CollatzConjecture.Row314Shared32DirectJoin80
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector80_729 : Span 80 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 80 729
    Row314Shared32DirectPage0363.sector80_2187 Row314Shared32DirectPage0606.sector809_2187 Row314Shared32DirectPage0067.sector1538_2187
private theorem sector566_729 : Span 566 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 566 729
    Row314Shared32DirectPage0522.sector566_2187 Row314Shared32DirectPage0727.sector1295_2187 Row314Shared32DirectPage0629.sector2024_2187
private theorem sector80_243 : Span 80 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 80 243
    sector80_729 Row314Shared32DirectPage0097.sector323_729 sector566_729
private theorem sector161_729 : Span 161 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 161 729
    Row314Shared32DirectPage0919.sector161_2187 Row314Shared32DirectPage0173.sector890_2187 Row314Shared32DirectPage0528.sector1619_2187
private theorem sector404_729 : Span 404 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 404 729
    Row314Shared32DirectPage0219.sector404_2187 Row314Shared32DirectPage0103.sector1133_2187 Row314Shared32DirectPage0627.sector1862_2187
private theorem sector161_243 : Span 161 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 161 243
    sector161_729 sector404_729 Row314Shared32DirectPage0992.sector647_729
private theorem sector242_729 : Span 242 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 242 729
    Row314Shared32DirectPage1053.sector242_2187 Row314Shared32DirectPage0796.sector971_2187 Row314Shared32DirectPage1024.sector1700_2187
private theorem sector485_729 : Span 485 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 485 729
    Row314Shared32DirectPage0617.sector485_2187 Row314Shared32DirectPage0357.sector1214_2187 Row314Shared32DirectPage0782.sector1943_2187
private theorem sector728_729 : Span 728 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 728 729
    Row314Shared32DirectPage0484.sector728_2187 Row314Shared32DirectPage0510.sector1457_2187 Row314Shared32DirectPage0719.sector2186_2187
private theorem sector242_243 : Span 242 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 242 243
    sector242_729 sector485_729 sector728_729
theorem sector80_81 : Span 80 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 80 81
    sector80_243 sector161_243 sector242_243
#print axioms sector80_81
end CollatzConjecture.Row314Shared32DirectJoin80
