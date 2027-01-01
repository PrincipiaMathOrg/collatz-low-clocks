import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0007
import Collatz.Community.Ledger.Row314Shared32DirectPage0013
import Collatz.Community.Ledger.Row314Shared32DirectPage0066
import Collatz.Community.Ledger.Row314Shared32DirectPage0102
import Collatz.Community.Ledger.Row314Shared32DirectPage0153
import Collatz.Community.Ledger.Row314Shared32DirectPage0161
import Collatz.Community.Ledger.Row314Shared32DirectPage0198
import Collatz.Community.Ledger.Row314Shared32DirectPage0243
import Collatz.Community.Ledger.Row314Shared32DirectPage0248
import Collatz.Community.Ledger.Row314Shared32DirectPage0307
import Collatz.Community.Ledger.Row314Shared32DirectPage0413
import Collatz.Community.Ledger.Row314Shared32DirectPage0465
import Collatz.Community.Ledger.Row314Shared32DirectPage0605
import Collatz.Community.Ledger.Row314Shared32DirectPage0691
import Collatz.Community.Ledger.Row314Shared32DirectPage0713
import Collatz.Community.Ledger.Row314Shared32DirectPage0728
import Collatz.Community.Ledger.Row314Shared32DirectPage0793
import Collatz.Community.Ledger.Row314Shared32DirectPage0812
import Collatz.Community.Ledger.Row314Shared32DirectPage0827
import Collatz.Community.Ledger.Row314Shared32DirectPage0836
import Collatz.Community.Ledger.Row314Shared32DirectPage0863
import Collatz.Community.Ledger.Row314Shared32DirectPage0874
import Collatz.Community.Ledger.Row314Shared32DirectPage1036

namespace CollatzConjecture.Row314Shared32DirectJoin77
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector320_729 : Span 320 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 320 729
    Row314Shared32DirectPage0874.sector320_2187 Row314Shared32DirectPage0605.sector1049_2187 Row314Shared32DirectPage1036.sector1778_2187
private theorem sector563_729 : Span 563 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 563 729
    Row314Shared32DirectPage0793.sector563_2187 Row314Shared32DirectPage0161.sector1292_2187 Row314Shared32DirectPage0827.sector2021_2187
private theorem sector77_243 : Span 77 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 77 243
    Row314Shared32DirectPage0836.sector77_729 sector320_729 sector563_729
private theorem sector1130_2187 : Span 1130 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1130 2187
    Row314Shared32DirectPage0243.sector1130_6561 Row314Shared32DirectPage0713.sector3317_6561 Row314Shared32DirectPage0691.sector5504_6561
private theorem sector401_729 : Span 401 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 401 729
    Row314Shared32DirectPage0307.sector401_2187 sector1130_2187 Row314Shared32DirectPage0248.sector1859_2187
private theorem sector644_729 : Span 644 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 644 729
    Row314Shared32DirectPage0863.sector644_2187 Row314Shared32DirectPage0066.sector1373_2187 Row314Shared32DirectPage0465.sector2102_2187
private theorem sector158_243 : Span 158 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 158 243
    Row314Shared32DirectPage0007.sector158_729 sector401_729 sector644_729
private theorem sector239_729 : Span 239 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 239 729
    Row314Shared32DirectPage0413.sector239_2187 Row314Shared32DirectPage0102.sector968_2187 Row314Shared32DirectPage0728.sector1697_2187
private theorem sector725_729 : Span 725 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 725 729
    Row314Shared32DirectPage0153.sector725_2187 Row314Shared32DirectPage0013.sector1454_2187 Row314Shared32DirectPage0812.sector2183_2187
private theorem sector239_243 : Span 239 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 239 243
    sector239_729 Row314Shared32DirectPage0198.sector482_729 sector725_729
theorem sector77_81 : Span 77 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 77 81
    sector77_243 sector158_243 sector239_243
#print axioms sector77_81
end CollatzConjecture.Row314Shared32DirectJoin77
