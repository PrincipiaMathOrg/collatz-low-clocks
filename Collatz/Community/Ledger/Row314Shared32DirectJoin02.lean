import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0060
import Collatz.Community.Ledger.Row314Shared32DirectPage0153
import Collatz.Community.Ledger.Row314Shared32DirectPage0172
import Collatz.Community.Ledger.Row314Shared32DirectPage0211
import Collatz.Community.Ledger.Row314Shared32DirectPage0268
import Collatz.Community.Ledger.Row314Shared32DirectPage0339
import Collatz.Community.Ledger.Row314Shared32DirectPage0345
import Collatz.Community.Ledger.Row314Shared32DirectPage0381
import Collatz.Community.Ledger.Row314Shared32DirectPage0389
import Collatz.Community.Ledger.Row314Shared32DirectPage0399
import Collatz.Community.Ledger.Row314Shared32DirectPage0463
import Collatz.Community.Ledger.Row314Shared32DirectPage0468
import Collatz.Community.Ledger.Row314Shared32DirectPage0634
import Collatz.Community.Ledger.Row314Shared32DirectPage0665
import Collatz.Community.Ledger.Row314Shared32DirectPage0671
import Collatz.Community.Ledger.Row314Shared32DirectPage0676
import Collatz.Community.Ledger.Row314Shared32DirectPage0700
import Collatz.Community.Ledger.Row314Shared32DirectPage0704
import Collatz.Community.Ledger.Row314Shared32DirectPage0734
import Collatz.Community.Ledger.Row314Shared32DirectPage0758
import Collatz.Community.Ledger.Row314Shared32DirectPage0760
import Collatz.Community.Ledger.Row314Shared32DirectPage0776
import Collatz.Community.Ledger.Row314Shared32DirectPage0815
import Collatz.Community.Ledger.Row314Shared32DirectPage0855
import Collatz.Community.Ledger.Row314Shared32DirectPage0863
import Collatz.Community.Ledger.Row314Shared32DirectPage0864
import Collatz.Community.Ledger.Row314Shared32DirectPage1068

namespace CollatzConjecture.Row314Shared32DirectJoin02
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector488_2187 : Span 488 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 488 2187
    Row314Shared32DirectPage0700.sector488_6561 Row314Shared32DirectPage0864.sector2675_6561 Row314Shared32DirectPage0760.sector4862_6561
private theorem sector488_729 : Span 488 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 488 729
    sector488_2187 Row314Shared32DirectPage0345.sector1217_2187 Row314Shared32DirectPage1068.sector1946_2187
private theorem sector2_243 : Span 2 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 2 243
    Row314Shared32DirectPage0339.sector2_729 Row314Shared32DirectPage0463.sector245_729 sector488_729
private theorem sector83_729 : Span 83 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 83 729
    Row314Shared32DirectPage0634.sector83_2187 Row314Shared32DirectPage0665.sector812_2187 Row314Shared32DirectPage0671.sector1541_2187
private theorem sector326_729 : Span 326 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 326 729
    Row314Shared32DirectPage0468.sector326_2187 Row314Shared32DirectPage0815.sector1055_2187 Row314Shared32DirectPage0704.sector1784_2187
private theorem sector569_729 : Span 569 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 569 729
    Row314Shared32DirectPage0060.sector569_2187 Row314Shared32DirectPage0776.sector1298_2187 Row314Shared32DirectPage0855.sector2027_2187
private theorem sector83_243 : Span 83 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 83 243
    sector83_729 sector326_729 sector569_729
private theorem sector164_729 : Span 164 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 164 729
    Row314Shared32DirectPage0758.sector164_2187 Row314Shared32DirectPage0389.sector893_2187 Row314Shared32DirectPage0211.sector1622_2187
private theorem sector407_729 : Span 407 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 407 729
    Row314Shared32DirectPage0734.sector407_2187 Row314Shared32DirectPage0676.sector1136_2187 Row314Shared32DirectPage0399.sector1865_2187
private theorem sector2108_2187 : Span 2108 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 2108 2187
    Row314Shared32DirectPage0863.sector2108_6561 Row314Shared32DirectPage0381.sector4295_6561 Row314Shared32DirectPage0268.sector6482_6561
private theorem sector650_729 : Span 650 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 650 729
    Row314Shared32DirectPage0172.sector650_2187 Row314Shared32DirectPage0153.sector1379_2187 sector2108_2187
private theorem sector164_243 : Span 164 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 164 243
    sector164_729 sector407_729 sector650_729
theorem sector2_81 : Span 2 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 2 81
    sector2_243 sector83_243 sector164_243
#print axioms sector2_81
end CollatzConjecture.Row314Shared32DirectJoin02
