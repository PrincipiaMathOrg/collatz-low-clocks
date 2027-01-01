import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0019
import Collatz.Community.Ledger.Row314Shared32DirectPage0059
import Collatz.Community.Ledger.Row314Shared32DirectPage0092
import Collatz.Community.Ledger.Row314Shared32DirectPage0206
import Collatz.Community.Ledger.Row314Shared32DirectPage0227
import Collatz.Community.Ledger.Row314Shared32DirectPage0235
import Collatz.Community.Ledger.Row314Shared32DirectPage0263
import Collatz.Community.Ledger.Row314Shared32DirectPage0269
import Collatz.Community.Ledger.Row314Shared32DirectPage0350
import Collatz.Community.Ledger.Row314Shared32DirectPage0364
import Collatz.Community.Ledger.Row314Shared32DirectPage0385
import Collatz.Community.Ledger.Row314Shared32DirectPage0444
import Collatz.Community.Ledger.Row314Shared32DirectPage0466
import Collatz.Community.Ledger.Row314Shared32DirectPage0598
import Collatz.Community.Ledger.Row314Shared32DirectPage0603
import Collatz.Community.Ledger.Row314Shared32DirectPage0683
import Collatz.Community.Ledger.Row314Shared32DirectPage0689
import Collatz.Community.Ledger.Row314Shared32DirectPage0698
import Collatz.Community.Ledger.Row314Shared32DirectPage0715
import Collatz.Community.Ledger.Row314Shared32DirectPage0725
import Collatz.Community.Ledger.Row314Shared32DirectPage0763
import Collatz.Community.Ledger.Row314Shared32DirectPage0787
import Collatz.Community.Ledger.Row314Shared32DirectPage0822
import Collatz.Community.Ledger.Row314Shared32DirectPage0963
import Collatz.Community.Ledger.Row314Shared32DirectPage1012
import Collatz.Community.Ledger.Row314Shared32DirectPage1014
import Collatz.Community.Ledger.Row314Shared32DirectPage1072

namespace CollatzConjecture.Row314Shared32DirectJoin32
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector32_243 : Span 32 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 32 243
    Row314Shared32DirectPage0269.sector32_729 Row314Shared32DirectPage0763.sector275_729 Row314Shared32DirectPage0019.sector518_729
private theorem sector113_2187 : Span 113 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 113 2187
    Row314Shared32DirectPage1014.sector113_6561 Row314Shared32DirectPage0787.sector2300_6561 Row314Shared32DirectPage0683.sector4487_6561
private theorem sector113_729 : Span 113 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 113 729
    sector113_2187 Row314Shared32DirectPage0235.sector842_2187 Row314Shared32DirectPage0227.sector1571_2187
private theorem sector356_2187 : Span 356 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 356 2187
    Row314Shared32DirectPage0350.sector356_6561 Row314Shared32DirectPage0206.sector2543_6561 Row314Shared32DirectPage0092.sector4730_6561
private theorem sector356_729 : Span 356 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 356 729
    sector356_2187 Row314Shared32DirectPage0725.sector1085_2187 Row314Shared32DirectPage0963.sector1814_2187
private theorem sector113_243 : Span 113 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 113 243
    sector113_729 sector356_729 Row314Shared32DirectPage0364.sector599_729
private theorem sector923_2187 : Span 923 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 923 2187
    Row314Shared32DirectPage0385.sector923_6561 Row314Shared32DirectPage0822.sector3110_6561 Row314Shared32DirectPage0698.sector5297_6561
private theorem sector194_729 : Span 194 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 194 729
    Row314Shared32DirectPage0715.sector194_2187 sector923_2187 Row314Shared32DirectPage0263.sector1652_2187
private theorem sector437_729 : Span 437 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 437 729
    Row314Shared32DirectPage0444.sector437_2187 Row314Shared32DirectPage0603.sector1166_2187 Row314Shared32DirectPage1012.sector1895_2187
private theorem sector2138_2187 : Span 2138 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 2138 2187
    Row314Shared32DirectPage1072.sector2138_6561 Row314Shared32DirectPage0466.sector4325_6561 Row314Shared32DirectPage0689.sector6512_6561
private theorem sector680_729 : Span 680 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 680 729
    Row314Shared32DirectPage0598.sector680_2187 Row314Shared32DirectPage0059.sector1409_2187 sector2138_2187
private theorem sector194_243 : Span 194 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 194 243
    sector194_729 sector437_729 sector680_729
theorem sector32_81 : Span 32 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 32 81
    sector32_243 sector113_243 sector194_243
#print axioms sector32_81
end CollatzConjecture.Row314Shared32DirectJoin32
