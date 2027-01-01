import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0190
import Collatz.Community.Ledger.Row314Shared32DirectPage0203
import Collatz.Community.Ledger.Row314Shared32DirectPage0206
import Collatz.Community.Ledger.Row314Shared32DirectPage0261
import Collatz.Community.Ledger.Row314Shared32DirectPage0305
import Collatz.Community.Ledger.Row314Shared32DirectPage0567
import Collatz.Community.Ledger.Row314Shared32DirectPage0577
import Collatz.Community.Ledger.Row314Shared32DirectPage0600
import Collatz.Community.Ledger.Row314Shared32DirectPage0609
import Collatz.Community.Ledger.Row314Shared32DirectPage0674
import Collatz.Community.Ledger.Row314Shared32DirectPage0757
import Collatz.Community.Ledger.Row314Shared32DirectPage0769
import Collatz.Community.Ledger.Row314Shared32DirectPage0791
import Collatz.Community.Ledger.Row314Shared32DirectPage0798
import Collatz.Community.Ledger.Row314Shared32DirectPage0803
import Collatz.Community.Ledger.Row314Shared32DirectPage0806
import Collatz.Community.Ledger.Row314Shared32DirectPage0898
import Collatz.Community.Ledger.Row314Shared32DirectPage0928
import Collatz.Community.Ledger.Row314Shared32DirectPage0977

namespace CollatzConjecture.Row314Shared32DirectJoin49
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector130_729 : Span 130 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 130 729
    Row314Shared32DirectPage0769.sector130_2187 Row314Shared32DirectPage0600.sector859_2187 Row314Shared32DirectPage0928.sector1588_2187
private theorem sector373_729 : Span 373 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 373 729
    Row314Shared32DirectPage0757.sector373_2187 Row314Shared32DirectPage0977.sector1102_2187 Row314Shared32DirectPage0577.sector1831_2187
private theorem sector616_729 : Span 616 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 616 729
    Row314Shared32DirectPage0305.sector616_2187 Row314Shared32DirectPage0261.sector1345_2187 Row314Shared32DirectPage0203.sector2074_2187
private theorem sector130_243 : Span 130 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 130 243
    sector130_729 sector373_729 sector616_729
private theorem sector211_729 : Span 211 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 211 729
    Row314Shared32DirectPage0806.sector211_2187 Row314Shared32DirectPage0898.sector940_2187 Row314Shared32DirectPage0674.sector1669_2187
private theorem sector454_729 : Span 454 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 454 729
    Row314Shared32DirectPage0609.sector454_2187 Row314Shared32DirectPage0798.sector1183_2187 Row314Shared32DirectPage0791.sector1912_2187
private theorem sector697_729 : Span 697 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 697 729
    Row314Shared32DirectPage0803.sector697_2187 Row314Shared32DirectPage0206.sector1426_2187 Row314Shared32DirectPage0190.sector2155_2187
private theorem sector211_243 : Span 211 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 211 243
    sector211_729 sector454_729 sector697_729
theorem sector49_81 : Span 49 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 49 81
    Row314Shared32DirectPage0567.sector49_243 sector130_243 sector211_243
#print axioms sector49_81
end CollatzConjecture.Row314Shared32DirectJoin49
