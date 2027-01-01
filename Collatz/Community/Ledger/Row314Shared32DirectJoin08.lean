import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0015
import Collatz.Community.Ledger.Row314Shared32DirectPage0114
import Collatz.Community.Ledger.Row314Shared32DirectPage0140
import Collatz.Community.Ledger.Row314Shared32DirectPage0187
import Collatz.Community.Ledger.Row314Shared32DirectPage0246
import Collatz.Community.Ledger.Row314Shared32DirectPage0249
import Collatz.Community.Ledger.Row314Shared32DirectPage0258
import Collatz.Community.Ledger.Row314Shared32DirectPage0280
import Collatz.Community.Ledger.Row314Shared32DirectPage0296
import Collatz.Community.Ledger.Row314Shared32DirectPage0342
import Collatz.Community.Ledger.Row314Shared32DirectPage0372
import Collatz.Community.Ledger.Row314Shared32DirectPage0383
import Collatz.Community.Ledger.Row314Shared32DirectPage0408
import Collatz.Community.Ledger.Row314Shared32DirectPage0416
import Collatz.Community.Ledger.Row314Shared32DirectPage0499
import Collatz.Community.Ledger.Row314Shared32DirectPage0505
import Collatz.Community.Ledger.Row314Shared32DirectPage0550
import Collatz.Community.Ledger.Row314Shared32DirectPage0580
import Collatz.Community.Ledger.Row314Shared32DirectPage0615
import Collatz.Community.Ledger.Row314Shared32DirectPage0656
import Collatz.Community.Ledger.Row314Shared32DirectPage0692
import Collatz.Community.Ledger.Row314Shared32DirectPage0703
import Collatz.Community.Ledger.Row314Shared32DirectPage0720
import Collatz.Community.Ledger.Row314Shared32DirectPage0756
import Collatz.Community.Ledger.Row314Shared32DirectPage0813
import Collatz.Community.Ledger.Row314Shared32DirectPage0816
import Collatz.Community.Ledger.Row314Shared32DirectPage0833
import Collatz.Community.Ledger.Row314Shared32DirectPage0849
import Collatz.Community.Ledger.Row314Shared32DirectPage0852
import Collatz.Community.Ledger.Row314Shared32DirectPage0854
import Collatz.Community.Ledger.Row314Shared32DirectPage0885
import Collatz.Community.Ledger.Row314Shared32DirectPage0897
import Collatz.Community.Ledger.Row314Shared32DirectPage0903
import Collatz.Community.Ledger.Row314Shared32DirectPage0935
import Collatz.Community.Ledger.Row314Shared32DirectPage0997
import Collatz.Community.Ledger.Row314Shared32DirectPage1014
import Collatz.Community.Ledger.Row314Shared32DirectPage1017

namespace CollatzConjecture.Row314Shared32DirectJoin08
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector8_729 : Span 8 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 8 729
    Row314Shared32DirectPage0383.sector8_2187 Row314Shared32DirectPage0372.sector737_2187 Row314Shared32DirectPage0140.sector1466_2187
private theorem sector251_729 : Span 251 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 251 729
    Row314Shared32DirectPage0997.sector251_2187 Row314Shared32DirectPage0114.sector980_2187 Row314Shared32DirectPage0854.sector1709_2187
private theorem sector1952_2187 : Span 1952 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1952 2187
    Row314Shared32DirectPage0756.sector1952_6561 Row314Shared32DirectPage0833.sector4139_6561 Row314Shared32DirectPage0615.sector6326_6561
private theorem sector494_729 : Span 494 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 494 729
    Row314Shared32DirectPage0720.sector494_2187 Row314Shared32DirectPage0249.sector1223_2187 sector1952_2187
private theorem sector8_243 : Span 8 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 8 243
    sector8_729 sector251_729 sector494_729
private theorem sector1547_2187 : Span 1547 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1547 2187
    Row314Shared32DirectPage0505.sector1547_6561 Row314Shared32DirectPage0816.sector3734_6561 Row314Shared32DirectPage0692.sector5921_6561
private theorem sector89_729 : Span 89 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 89 729
    Row314Shared32DirectPage0296.sector89_2187 Row314Shared32DirectPage0246.sector818_2187 sector1547_2187
private theorem sector1790_2187 : Span 1790 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1790 2187
    Row314Shared32DirectPage0342.sector1790_6561 Row314Shared32DirectPage1017.sector3977_6561 Row314Shared32DirectPage0656.sector6164_6561
private theorem sector332_729 : Span 332 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 332 729
    Row314Shared32DirectPage1014.sector332_2187 Row314Shared32DirectPage0580.sector1061_2187 sector1790_2187
private theorem sector2033_2187 : Span 2033 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 2033 2187
    Row314Shared32DirectPage0813.sector2033_6561 Row314Shared32DirectPage0416.sector4220_6561 Row314Shared32DirectPage0280.sector6407_6561
private theorem sector575_729 : Span 575 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 575 729
    Row314Shared32DirectPage0935.sector575_2187 Row314Shared32DirectPage0852.sector1304_2187 sector2033_2187
private theorem sector89_243 : Span 89 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 89 243
    sector89_729 sector332_729 sector575_729
private theorem sector170_2187 : Span 170 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 170 2187
    Row314Shared32DirectPage0703.sector170_6561 Row314Shared32DirectPage0499.sector2357_6561 Row314Shared32DirectPage0897.sector4544_6561
private theorem sector170_729 : Span 170 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 170 729
    sector170_2187 Row314Shared32DirectPage0258.sector899_2187 Row314Shared32DirectPage0015.sector1628_2187
private theorem sector413_729 : Span 413 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 413 729
    Row314Shared32DirectPage0550.sector413_2187 Row314Shared32DirectPage0849.sector1142_2187 Row314Shared32DirectPage0885.sector1871_2187
private theorem sector656_729 : Span 656 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 656 729
    Row314Shared32DirectPage0408.sector656_2187 Row314Shared32DirectPage0187.sector1385_2187 Row314Shared32DirectPage0903.sector2114_2187
private theorem sector170_243 : Span 170 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 170 243
    sector170_729 sector413_729 sector656_729
theorem sector8_81 : Span 8 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 8 81
    sector8_243 sector89_243 sector170_243
#print axioms sector8_81
end CollatzConjecture.Row314Shared32DirectJoin08
