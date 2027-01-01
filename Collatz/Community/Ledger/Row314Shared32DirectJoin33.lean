import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0014
import Collatz.Community.Ledger.Row314Shared32DirectPage0326
import Collatz.Community.Ledger.Row314Shared32DirectPage0335
import Collatz.Community.Ledger.Row314Shared32DirectPage0342
import Collatz.Community.Ledger.Row314Shared32DirectPage0411
import Collatz.Community.Ledger.Row314Shared32DirectPage0486
import Collatz.Community.Ledger.Row314Shared32DirectPage0488
import Collatz.Community.Ledger.Row314Shared32DirectPage0491
import Collatz.Community.Ledger.Row314Shared32DirectPage0501
import Collatz.Community.Ledger.Row314Shared32DirectPage0535
import Collatz.Community.Ledger.Row314Shared32DirectPage0555
import Collatz.Community.Ledger.Row314Shared32DirectPage0578
import Collatz.Community.Ledger.Row314Shared32DirectPage0619
import Collatz.Community.Ledger.Row314Shared32DirectPage0636
import Collatz.Community.Ledger.Row314Shared32DirectPage0664
import Collatz.Community.Ledger.Row314Shared32DirectPage0666
import Collatz.Community.Ledger.Row314Shared32DirectPage0685
import Collatz.Community.Ledger.Row314Shared32DirectPage0769
import Collatz.Community.Ledger.Row314Shared32DirectPage0786
import Collatz.Community.Ledger.Row314Shared32DirectPage0805
import Collatz.Community.Ledger.Row314Shared32DirectPage0848
import Collatz.Community.Ledger.Row314Shared32DirectPage0867
import Collatz.Community.Ledger.Row314Shared32DirectPage0916
import Collatz.Community.Ledger.Row314Shared32DirectPage0926
import Collatz.Community.Ledger.Row314Shared32DirectPage0927
import Collatz.Community.Ledger.Row314Shared32DirectPage0933
import Collatz.Community.Ledger.Row314Shared32DirectPage1030
import Collatz.Community.Ledger.Row314Shared32DirectPage1056
import Collatz.Community.Ledger.Row314Shared32DirectPage1061

namespace CollatzConjecture.Row314Shared32DirectJoin33
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector33_729 : Span 33 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 33 729
    Row314Shared32DirectPage0786.sector33_2187 Row314Shared32DirectPage0664.sector762_2187 Row314Shared32DirectPage0014.sector1491_2187
private theorem sector276_729 : Span 276 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 276 729
    Row314Shared32DirectPage0805.sector276_2187 Row314Shared32DirectPage0848.sector1005_2187 Row314Shared32DirectPage0486.sector1734_2187
private theorem sector519_729 : Span 519 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 519 729
    Row314Shared32DirectPage0491.sector519_2187 Row314Shared32DirectPage1030.sector1248_2187 Row314Shared32DirectPage0769.sector1977_2187
private theorem sector33_243 : Span 33 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 33 243
    sector33_729 sector276_729 sector519_729
private theorem sector1572_2187 : Span 1572 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1572 2187
    Row314Shared32DirectPage0555.sector1572_6561 Row314Shared32DirectPage0326.sector3759_6561 Row314Shared32DirectPage0916.sector5946_6561
private theorem sector114_729 : Span 114 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 114 729
    Row314Shared32DirectPage0535.sector114_2187 Row314Shared32DirectPage0666.sector843_2187 sector1572_2187
private theorem sector357_729 : Span 357 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 357 729
    Row314Shared32DirectPage0501.sector357_2187 Row314Shared32DirectPage0926.sector1086_2187 Row314Shared32DirectPage0927.sector1815_2187
private theorem sector114_243 : Span 114 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 114 243
    sector114_729 sector357_729 Row314Shared32DirectPage0685.sector600_729
private theorem sector195_729 : Span 195 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 195 729
    Row314Shared32DirectPage0342.sector195_2187 Row314Shared32DirectPage0488.sector924_2187 Row314Shared32DirectPage1061.sector1653_2187
private theorem sector438_729 : Span 438 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 438 729
    Row314Shared32DirectPage1056.sector438_2187 Row314Shared32DirectPage0933.sector1167_2187 Row314Shared32DirectPage0411.sector1896_2187
private theorem sector1410_2187 : Span 1410 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1410 2187
    Row314Shared32DirectPage0636.sector1410_6561 Row314Shared32DirectPage0619.sector3597_6561 Row314Shared32DirectPage0867.sector5784_6561
private theorem sector681_729 : Span 681 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 681 729
    Row314Shared32DirectPage0578.sector681_2187 sector1410_2187 Row314Shared32DirectPage0335.sector2139_2187
private theorem sector195_243 : Span 195 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 195 243
    sector195_729 sector438_729 sector681_729
theorem sector33_81 : Span 33 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 33 81
    sector33_243 sector114_243 sector195_243
#print axioms sector33_81
end CollatzConjecture.Row314Shared32DirectJoin33
