import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0040
import Collatz.Community.Ledger.Row314Shared32DirectPage0058
import Collatz.Community.Ledger.Row314Shared32DirectPage0161
import Collatz.Community.Ledger.Row314Shared32DirectPage0208
import Collatz.Community.Ledger.Row314Shared32DirectPage0237
import Collatz.Community.Ledger.Row314Shared32DirectPage0254
import Collatz.Community.Ledger.Row314Shared32DirectPage0270
import Collatz.Community.Ledger.Row314Shared32DirectPage0293
import Collatz.Community.Ledger.Row314Shared32DirectPage0302
import Collatz.Community.Ledger.Row314Shared32DirectPage0312
import Collatz.Community.Ledger.Row314Shared32DirectPage0391
import Collatz.Community.Ledger.Row314Shared32DirectPage0429
import Collatz.Community.Ledger.Row314Shared32DirectPage0543
import Collatz.Community.Ledger.Row314Shared32DirectPage0603
import Collatz.Community.Ledger.Row314Shared32DirectPage0612
import Collatz.Community.Ledger.Row314Shared32DirectPage0622
import Collatz.Community.Ledger.Row314Shared32DirectPage0632
import Collatz.Community.Ledger.Row314Shared32DirectPage0706
import Collatz.Community.Ledger.Row314Shared32DirectPage0723
import Collatz.Community.Ledger.Row314Shared32DirectPage0734
import Collatz.Community.Ledger.Row314Shared32DirectPage0742
import Collatz.Community.Ledger.Row314Shared32DirectPage0851
import Collatz.Community.Ledger.Row314Shared32DirectPage0853
import Collatz.Community.Ledger.Row314Shared32DirectPage0892
import Collatz.Community.Ledger.Row314Shared32DirectPage0926
import Collatz.Community.Ledger.Row314Shared32DirectPage0986
import Collatz.Community.Ledger.Row314Shared32DirectPage1018
import Collatz.Community.Ledger.Row314Shared32DirectPage1026
import Collatz.Community.Ledger.Row314Shared32DirectPage1046
import Collatz.Community.Ledger.Row314Shared32DirectPage1054

namespace CollatzConjecture.Row314Shared32DirectJoin39
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector39_729 : Span 39 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 39 729
    Row314Shared32DirectPage0892.sector39_2187 Row314Shared32DirectPage0302.sector768_2187 Row314Shared32DirectPage0543.sector1497_2187
private theorem sector282_729 : Span 282 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 282 729
    Row314Shared32DirectPage0208.sector282_2187 Row314Shared32DirectPage0391.sector1011_2187 Row314Shared32DirectPage0706.sector1740_2187
private theorem sector525_729 : Span 525 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 525 729
    Row314Shared32DirectPage1026.sector525_2187 Row314Shared32DirectPage0851.sector1254_2187 Row314Shared32DirectPage0986.sector1983_2187
private theorem sector39_243 : Span 39 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 39 243
    sector39_729 sector282_729 sector525_729
private theorem sector120_729 : Span 120 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 120 729
    Row314Shared32DirectPage0270.sector120_2187 Row314Shared32DirectPage0723.sector849_2187 Row314Shared32DirectPage0853.sector1578_2187
private theorem sector363_729 : Span 363 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 363 729
    Row314Shared32DirectPage1054.sector363_2187 Row314Shared32DirectPage0058.sector1092_2187 Row314Shared32DirectPage0926.sector1821_2187
private theorem sector120_243 : Span 120 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 120 243
    sector120_729 sector363_729 Row314Shared32DirectPage0612.sector606_729
private theorem sector930_2187 : Span 930 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 930 2187
    Row314Shared32DirectPage0612.sector930_6561 Row314Shared32DirectPage0734.sector3117_6561 Row314Shared32DirectPage0312.sector5304_6561
private theorem sector201_729 : Span 201 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 201 729
    Row314Shared32DirectPage0040.sector201_2187 sector930_2187 Row314Shared32DirectPage0237.sector1659_2187
private theorem sector444_729 : Span 444 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 444 729
    Row314Shared32DirectPage0293.sector444_2187 Row314Shared32DirectPage0603.sector1173_2187 Row314Shared32DirectPage0429.sector1902_2187
private theorem sector1416_2187 : Span 1416 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1416 2187
    Row314Shared32DirectPage0632.sector1416_6561 Row314Shared32DirectPage1046.sector3603_6561 Row314Shared32DirectPage0161.sector5790_6561
private theorem sector2145_2187 : Span 2145 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 2145 2187
    Row314Shared32DirectPage0622.sector2145_6561 Row314Shared32DirectPage1018.sector4332_6561 Row314Shared32DirectPage0254.sector6519_6561
private theorem sector687_729 : Span 687 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 687 729
    Row314Shared32DirectPage0742.sector687_2187 sector1416_2187 sector2145_2187
private theorem sector201_243 : Span 201 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 201 243
    sector201_729 sector444_729 sector687_729
theorem sector39_81 : Span 39 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 39 81
    sector39_243 sector120_243 sector201_243
#print axioms sector39_81
end CollatzConjecture.Row314Shared32DirectJoin39
