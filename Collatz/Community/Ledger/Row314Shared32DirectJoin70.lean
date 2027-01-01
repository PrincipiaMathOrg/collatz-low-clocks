import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0038
import Collatz.Community.Ledger.Row314Shared32DirectPage0126
import Collatz.Community.Ledger.Row314Shared32DirectPage0145
import Collatz.Community.Ledger.Row314Shared32DirectPage0152
import Collatz.Community.Ledger.Row314Shared32DirectPage0186
import Collatz.Community.Ledger.Row314Shared32DirectPage0215
import Collatz.Community.Ledger.Row314Shared32DirectPage0262
import Collatz.Community.Ledger.Row314Shared32DirectPage0465
import Collatz.Community.Ledger.Row314Shared32DirectPage0490
import Collatz.Community.Ledger.Row314Shared32DirectPage0597
import Collatz.Community.Ledger.Row314Shared32DirectPage0707
import Collatz.Community.Ledger.Row314Shared32DirectPage0742
import Collatz.Community.Ledger.Row314Shared32DirectPage0828
import Collatz.Community.Ledger.Row314Shared32DirectPage0870
import Collatz.Community.Ledger.Row314Shared32DirectPage0937
import Collatz.Community.Ledger.Row314Shared32DirectPage0988
import Collatz.Community.Ledger.Row314Shared32DirectPage1011

namespace CollatzConjecture.Row314Shared32DirectJoin70
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector70_243 : Span 70 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 70 243
    Row314Shared32DirectPage0145.sector70_729 Row314Shared32DirectPage0215.sector313_729 Row314Shared32DirectPage0038.sector556_729
private theorem sector394_729 : Span 394 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 394 729
    Row314Shared32DirectPage1011.sector394_2187 Row314Shared32DirectPage0490.sector1123_2187 Row314Shared32DirectPage0707.sector1852_2187
private theorem sector637_729 : Span 637 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 637 729
    Row314Shared32DirectPage0126.sector637_2187 Row314Shared32DirectPage0186.sector1366_2187 Row314Shared32DirectPage0828.sector2095_2187
private theorem sector151_243 : Span 151 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 151 243
    Row314Shared32DirectPage0870.sector151_729 sector394_729 sector637_729
private theorem sector232_729 : Span 232 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 232 729
    Row314Shared32DirectPage0937.sector232_2187 Row314Shared32DirectPage0152.sector961_2187 Row314Shared32DirectPage0597.sector1690_2187
private theorem sector718_729 : Span 718 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 718 729
    Row314Shared32DirectPage0988.sector718_2187 Row314Shared32DirectPage0262.sector1447_2187 Row314Shared32DirectPage0742.sector2176_2187
private theorem sector232_243 : Span 232 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 232 243
    sector232_729 Row314Shared32DirectPage0465.sector475_729 sector718_729
theorem sector70_81 : Span 70 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 70 81
    sector70_243 sector151_243 sector232_243
#print axioms sector70_81
end CollatzConjecture.Row314Shared32DirectJoin70
