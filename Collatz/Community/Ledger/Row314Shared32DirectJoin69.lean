import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0022
import Collatz.Community.Ledger.Row314Shared32DirectPage0023
import Collatz.Community.Ledger.Row314Shared32DirectPage0036
import Collatz.Community.Ledger.Row314Shared32DirectPage0048
import Collatz.Community.Ledger.Row314Shared32DirectPage0089
import Collatz.Community.Ledger.Row314Shared32DirectPage0127
import Collatz.Community.Ledger.Row314Shared32DirectPage0165
import Collatz.Community.Ledger.Row314Shared32DirectPage0167
import Collatz.Community.Ledger.Row314Shared32DirectPage0176
import Collatz.Community.Ledger.Row314Shared32DirectPage0182
import Collatz.Community.Ledger.Row314Shared32DirectPage0279
import Collatz.Community.Ledger.Row314Shared32DirectPage0375
import Collatz.Community.Ledger.Row314Shared32DirectPage0398
import Collatz.Community.Ledger.Row314Shared32DirectPage0431
import Collatz.Community.Ledger.Row314Shared32DirectPage0506
import Collatz.Community.Ledger.Row314Shared32DirectPage0562
import Collatz.Community.Ledger.Row314Shared32DirectPage0570
import Collatz.Community.Ledger.Row314Shared32DirectPage0582
import Collatz.Community.Ledger.Row314Shared32DirectPage0586
import Collatz.Community.Ledger.Row314Shared32DirectPage0611
import Collatz.Community.Ledger.Row314Shared32DirectPage0630
import Collatz.Community.Ledger.Row314Shared32DirectPage0666
import Collatz.Community.Ledger.Row314Shared32DirectPage0673
import Collatz.Community.Ledger.Row314Shared32DirectPage0793
import Collatz.Community.Ledger.Row314Shared32DirectPage0846
import Collatz.Community.Ledger.Row314Shared32DirectPage0865
import Collatz.Community.Ledger.Row314Shared32DirectPage0869
import Collatz.Community.Ledger.Row314Shared32DirectPage0888
import Collatz.Community.Ledger.Row314Shared32DirectPage0931

namespace CollatzConjecture.Row314Shared32DirectJoin69
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector69_729 : Span 69 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 69 729
    Row314Shared32DirectPage0167.sector69_2187 Row314Shared32DirectPage0279.sector798_2187 Row314Shared32DirectPage0888.sector1527_2187
private theorem sector312_729 : Span 312 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 312 729
    Row314Shared32DirectPage0089.sector312_2187 Row314Shared32DirectPage0666.sector1041_2187 Row314Shared32DirectPage0673.sector1770_2187
private theorem sector555_729 : Span 555 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 555 729
    Row314Shared32DirectPage0865.sector555_2187 Row314Shared32DirectPage0023.sector1284_2187 Row314Shared32DirectPage0165.sector2013_2187
private theorem sector69_243 : Span 69 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 69 243
    sector69_729 sector312_729 sector555_729
private theorem sector150_729 : Span 150 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 150 729
    Row314Shared32DirectPage0630.sector150_2187 Row314Shared32DirectPage0022.sector879_2187 Row314Shared32DirectPage0375.sector1608_2187
private theorem sector393_729 : Span 393 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 393 729
    Row314Shared32DirectPage0048.sector393_2187 Row314Shared32DirectPage0582.sector1122_2187 Row314Shared32DirectPage0793.sector1851_2187
private theorem sector1365_2187 : Span 1365 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1365 2187
    Row314Shared32DirectPage0398.sector1365_6561 Row314Shared32DirectPage0431.sector3552_6561 Row314Shared32DirectPage0869.sector5739_6561
private theorem sector636_729 : Span 636 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 636 729
    Row314Shared32DirectPage0127.sector636_2187 sector1365_2187 Row314Shared32DirectPage0586.sector2094_2187
private theorem sector150_243 : Span 150 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 150 243
    sector150_729 sector393_729 sector636_729
private theorem sector231_729 : Span 231 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 231 729
    Row314Shared32DirectPage0570.sector231_2187 Row314Shared32DirectPage0036.sector960_2187 Row314Shared32DirectPage0176.sector1689_2187
private theorem sector717_2187 : Span 717 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 717 2187
    Row314Shared32DirectPage0506.sector717_6561 Row314Shared32DirectPage0846.sector2904_6561 Row314Shared32DirectPage0611.sector5091_6561
private theorem sector717_729 : Span 717 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 717 729
    sector717_2187 Row314Shared32DirectPage0931.sector1446_2187 Row314Shared32DirectPage0562.sector2175_2187
private theorem sector231_243 : Span 231 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 231 243
    sector231_729 Row314Shared32DirectPage0182.sector474_729 sector717_729
theorem sector69_81 : Span 69 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 69 81
    sector69_243 sector150_243 sector231_243
#print axioms sector69_81
end CollatzConjecture.Row314Shared32DirectJoin69
