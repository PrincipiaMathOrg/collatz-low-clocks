import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0174
import Collatz.Community.Ledger.Row314Shared32DirectPage0175
import Collatz.Community.Ledger.Row314Shared32DirectPage0213
import Collatz.Community.Ledger.Row314Shared32DirectPage0252
import Collatz.Community.Ledger.Row314Shared32DirectPage0313
import Collatz.Community.Ledger.Row314Shared32DirectPage0329
import Collatz.Community.Ledger.Row314Shared32DirectPage0340
import Collatz.Community.Ledger.Row314Shared32DirectPage0361
import Collatz.Community.Ledger.Row314Shared32DirectPage0363
import Collatz.Community.Ledger.Row314Shared32DirectPage0414
import Collatz.Community.Ledger.Row314Shared32DirectPage0469
import Collatz.Community.Ledger.Row314Shared32DirectPage0485
import Collatz.Community.Ledger.Row314Shared32DirectPage0514
import Collatz.Community.Ledger.Row314Shared32DirectPage0544
import Collatz.Community.Ledger.Row314Shared32DirectPage0557
import Collatz.Community.Ledger.Row314Shared32DirectPage0565
import Collatz.Community.Ledger.Row314Shared32DirectPage0659
import Collatz.Community.Ledger.Row314Shared32DirectPage0675
import Collatz.Community.Ledger.Row314Shared32DirectPage0718
import Collatz.Community.Ledger.Row314Shared32DirectPage0785
import Collatz.Community.Ledger.Row314Shared32DirectPage0950
import Collatz.Community.Ledger.Row314Shared32DirectPage1008
import Collatz.Community.Ledger.Row314Shared32DirectPage1009

namespace CollatzConjecture.Row314Shared32DirectJoin38
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector38_729 : Span 38 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 38 729
    Row314Shared32DirectPage0361.sector38_2187 Row314Shared32DirectPage0485.sector767_2187 Row314Shared32DirectPage0175.sector1496_2187
private theorem sector38_243 : Span 38 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 38 243
    sector38_729 Row314Shared32DirectPage0340.sector281_729 Row314Shared32DirectPage0363.sector524_729
private theorem sector848_2187 : Span 848 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 848 2187
    Row314Shared32DirectPage0785.sector848_6561 Row314Shared32DirectPage0950.sector3035_6561 Row314Shared32DirectPage0565.sector5222_6561
private theorem sector119_729 : Span 119 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 119 729
    Row314Shared32DirectPage0252.sector119_2187 sector848_2187 Row314Shared32DirectPage0213.sector1577_2187
private theorem sector605_729 : Span 605 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 605 729
    Row314Shared32DirectPage0659.sector605_2187 Row314Shared32DirectPage1008.sector1334_2187 Row314Shared32DirectPage0557.sector2063_2187
private theorem sector119_243 : Span 119 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 119 243
    sector119_729 Row314Shared32DirectPage0414.sector362_729 sector605_729
private theorem sector200_729 : Span 200 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 200 729
    Row314Shared32DirectPage0718.sector200_2187 Row314Shared32DirectPage0313.sector929_2187 Row314Shared32DirectPage1009.sector1658_2187
private theorem sector443_729 : Span 443 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 443 729
    Row314Shared32DirectPage0469.sector443_2187 Row314Shared32DirectPage0675.sector1172_2187 Row314Shared32DirectPage0544.sector1901_2187
private theorem sector686_729 : Span 686 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 686 729
    Row314Shared32DirectPage0329.sector686_2187 Row314Shared32DirectPage0174.sector1415_2187 Row314Shared32DirectPage0514.sector2144_2187
private theorem sector200_243 : Span 200 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 200 243
    sector200_729 sector443_729 sector686_729
theorem sector38_81 : Span 38 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 38 81
    sector38_243 sector119_243 sector200_243
#print axioms sector38_81
end CollatzConjecture.Row314Shared32DirectJoin38
