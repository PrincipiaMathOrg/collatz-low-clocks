import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0189
import Collatz.Community.Ledger.Row314Shared32DirectPage0202
import Collatz.Community.Ledger.Row314Shared32DirectPage0228
import Collatz.Community.Ledger.Row314Shared32DirectPage0288
import Collatz.Community.Ledger.Row314Shared32DirectPage0320
import Collatz.Community.Ledger.Row314Shared32DirectPage0324
import Collatz.Community.Ledger.Row314Shared32DirectPage0328
import Collatz.Community.Ledger.Row314Shared32DirectPage0332
import Collatz.Community.Ledger.Row314Shared32DirectPage0343
import Collatz.Community.Ledger.Row314Shared32DirectPage0350
import Collatz.Community.Ledger.Row314Shared32DirectPage0351
import Collatz.Community.Ledger.Row314Shared32DirectPage0386
import Collatz.Community.Ledger.Row314Shared32DirectPage0421
import Collatz.Community.Ledger.Row314Shared32DirectPage0579
import Collatz.Community.Ledger.Row314Shared32DirectPage0583
import Collatz.Community.Ledger.Row314Shared32DirectPage0621
import Collatz.Community.Ledger.Row314Shared32DirectPage0630
import Collatz.Community.Ledger.Row314Shared32DirectPage0649
import Collatz.Community.Ledger.Row314Shared32DirectPage0711
import Collatz.Community.Ledger.Row314Shared32DirectPage0714
import Collatz.Community.Ledger.Row314Shared32DirectPage0716
import Collatz.Community.Ledger.Row314Shared32DirectPage0732
import Collatz.Community.Ledger.Row314Shared32DirectPage0818
import Collatz.Community.Ledger.Row314Shared32DirectPage0855
import Collatz.Community.Ledger.Row314Shared32DirectPage0872
import Collatz.Community.Ledger.Row314Shared32DirectPage0954
import Collatz.Community.Ledger.Row314Shared32DirectPage0967
import Collatz.Community.Ledger.Row314Shared32DirectPage0999
import Collatz.Community.Ledger.Row314Shared32DirectPage1036
import Collatz.Community.Ledger.Row314Shared32DirectPage1068
import Collatz.Community.Ledger.Row314Shared32DirectPage1074

namespace CollatzConjecture.Row314Shared32DirectJoin01
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector1_2187 : Span 1 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1 2187
    Row314Shared32DirectPage0202.sector1_6561 Row314Shared32DirectPage0649.sector2188_6561 Row314Shared32DirectPage0324.sector4375_6561
private theorem sector1_729 : Span 1 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1 729
    sector1_2187 Row314Shared32DirectPage0288.sector730_2187 Row314Shared32DirectPage0855.sector1459_2187
private theorem sector244_729 : Span 244 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 244 729
    Row314Shared32DirectPage0189.sector244_2187 Row314Shared32DirectPage0228.sector973_2187 Row314Shared32DirectPage0320.sector1702_2187
private theorem sector1_243 : Span 1 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1 243
    sector1_729 sector244_729 Row314Shared32DirectPage0872.sector487_729
private theorem sector82_729 : Span 82 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 82 729
    Row314Shared32DirectPage0350.sector82_2187 Row314Shared32DirectPage0732.sector811_2187 Row314Shared32DirectPage0579.sector1540_2187
private theorem sector325_2187 : Span 325 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 325 2187
    Row314Shared32DirectPage0351.sector325_6561 Row314Shared32DirectPage0711.sector2512_6561 Row314Shared32DirectPage0714.sector4699_6561
private theorem sector325_729 : Span 325 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 325 729
    sector325_2187 Row314Shared32DirectPage0421.sector1054_2187 Row314Shared32DirectPage1036.sector1783_2187
private theorem sector568_729 : Span 568 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 568 729
    Row314Shared32DirectPage1068.sector568_2187 Row314Shared32DirectPage0818.sector1297_2187 Row314Shared32DirectPage0630.sector2026_2187
private theorem sector82_243 : Span 82 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 82 243
    sector82_729 sector325_729 sector568_729
private theorem sector163_2187 : Span 163 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 163 2187
    Row314Shared32DirectPage0386.sector163_6561 Row314Shared32DirectPage0621.sector2350_6561 Row314Shared32DirectPage0967.sector4537_6561
private theorem sector163_729 : Span 163 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 163 729
    sector163_2187 Row314Shared32DirectPage0583.sector892_2187 Row314Shared32DirectPage0954.sector1621_2187
private theorem sector406_729 : Span 406 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 406 729
    Row314Shared32DirectPage0999.sector406_2187 Row314Shared32DirectPage0621.sector1135_2187 Row314Shared32DirectPage0288.sector1864_2187
private theorem sector649_2187 : Span 649 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 649 2187
    Row314Shared32DirectPage0328.sector649_6561 Row314Shared32DirectPage0716.sector2836_6561 Row314Shared32DirectPage1074.sector5023_6561
private theorem sector649_729 : Span 649 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 649 729
    sector649_2187 Row314Shared32DirectPage0332.sector1378_2187 Row314Shared32DirectPage0343.sector2107_2187
private theorem sector163_243 : Span 163 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 163 243
    sector163_729 sector406_729 sector649_729
theorem sector1_81 : Span 1 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1 81
    sector1_243 sector82_243 sector163_243
#print axioms sector1_81
end CollatzConjecture.Row314Shared32DirectJoin01
