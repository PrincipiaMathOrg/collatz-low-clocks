import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0002
import Collatz.Community.Ledger.Row314Shared32DirectPage0254
import Collatz.Community.Ledger.Row314Shared32DirectPage0265
import Collatz.Community.Ledger.Row314Shared32DirectPage0369
import Collatz.Community.Ledger.Row314Shared32DirectPage0371
import Collatz.Community.Ledger.Row314Shared32DirectPage0380
import Collatz.Community.Ledger.Row314Shared32DirectPage0445
import Collatz.Community.Ledger.Row314Shared32DirectPage0472
import Collatz.Community.Ledger.Row314Shared32DirectPage0494
import Collatz.Community.Ledger.Row314Shared32DirectPage0556
import Collatz.Community.Ledger.Row314Shared32DirectPage0655
import Collatz.Community.Ledger.Row314Shared32DirectPage0717
import Collatz.Community.Ledger.Row314Shared32DirectPage0720
import Collatz.Community.Ledger.Row314Shared32DirectPage0721
import Collatz.Community.Ledger.Row314Shared32DirectPage0750
import Collatz.Community.Ledger.Row314Shared32DirectPage0755
import Collatz.Community.Ledger.Row314Shared32DirectPage0788
import Collatz.Community.Ledger.Row314Shared32DirectPage0795
import Collatz.Community.Ledger.Row314Shared32DirectPage0804
import Collatz.Community.Ledger.Row314Shared32DirectPage0826
import Collatz.Community.Ledger.Row314Shared32DirectPage0860
import Collatz.Community.Ledger.Row314Shared32DirectPage0871
import Collatz.Community.Ledger.Row314Shared32DirectPage0883
import Collatz.Community.Ledger.Row314Shared32DirectPage0890
import Collatz.Community.Ledger.Row314Shared32DirectPage0902
import Collatz.Community.Ledger.Row314Shared32DirectPage0914
import Collatz.Community.Ledger.Row314Shared32DirectPage0943
import Collatz.Community.Ledger.Row314Shared32DirectPage0975
import Collatz.Community.Ledger.Row314Shared32DirectPage1075

namespace CollatzConjecture.Row314Shared32DirectJoin58
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector58_2187 : Span 58 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 58 2187
    Row314Shared32DirectPage0826.sector58_6561 Row314Shared32DirectPage0717.sector2245_6561 Row314Shared32DirectPage0380.sector4432_6561
private theorem sector58_729 : Span 58 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 58 729
    sector58_2187 Row314Shared32DirectPage0755.sector787_2187 Row314Shared32DirectPage0254.sector1516_2187
private theorem sector301_729 : Span 301 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 301 729
    Row314Shared32DirectPage0445.sector301_2187 Row314Shared32DirectPage0902.sector1030_2187 Row314Shared32DirectPage0750.sector1759_2187
private theorem sector1273_2187 : Span 1273 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1273 2187
    Row314Shared32DirectPage0860.sector1273_6561 Row314Shared32DirectPage0871.sector3460_6561 Row314Shared32DirectPage0914.sector5647_6561
private theorem sector544_729 : Span 544 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 544 729
    Row314Shared32DirectPage0265.sector544_2187 sector1273_2187 Row314Shared32DirectPage0788.sector2002_2187
private theorem sector58_243 : Span 58 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 58 243
    sector58_729 sector301_729 sector544_729
private theorem sector1354_2187 : Span 1354 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1354 2187
    Row314Shared32DirectPage0890.sector1354_6561 Row314Shared32DirectPage0369.sector3541_6561 Row314Shared32DirectPage1075.sector5728_6561
private theorem sector625_729 : Span 625 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 625 729
    Row314Shared32DirectPage0371.sector625_2187 sector1354_2187 Row314Shared32DirectPage0721.sector2083_2187
private theorem sector139_243 : Span 139 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 139 243
    Row314Shared32DirectPage0943.sector139_729 Row314Shared32DirectPage0002.sector382_729 sector625_729
private theorem sector220_729 : Span 220 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 220 729
    Row314Shared32DirectPage0655.sector220_2187 Row314Shared32DirectPage0795.sector949_2187 Row314Shared32DirectPage0883.sector1678_2187
private theorem sector463_729 : Span 463 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 463 729
    Row314Shared32DirectPage0804.sector463_2187 Row314Shared32DirectPage0556.sector1192_2187 Row314Shared32DirectPage0494.sector1921_2187
private theorem sector706_729 : Span 706 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 706 729
    Row314Shared32DirectPage0975.sector706_2187 Row314Shared32DirectPage0472.sector1435_2187 Row314Shared32DirectPage0720.sector2164_2187
private theorem sector220_243 : Span 220 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 220 243
    sector220_729 sector463_729 sector706_729
theorem sector58_81 : Span 58 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 58 81
    sector58_243 sector139_243 sector220_243
#print axioms sector58_81
end CollatzConjecture.Row314Shared32DirectJoin58
