import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0078
import Collatz.Community.Ledger.Row314Shared32DirectPage0190
import Collatz.Community.Ledger.Row314Shared32DirectPage0202
import Collatz.Community.Ledger.Row314Shared32DirectPage0220
import Collatz.Community.Ledger.Row314Shared32DirectPage0224
import Collatz.Community.Ledger.Row314Shared32DirectPage0236
import Collatz.Community.Ledger.Row314Shared32DirectPage0243
import Collatz.Community.Ledger.Row314Shared32DirectPage0295
import Collatz.Community.Ledger.Row314Shared32DirectPage0311
import Collatz.Community.Ledger.Row314Shared32DirectPage0335
import Collatz.Community.Ledger.Row314Shared32DirectPage0433
import Collatz.Community.Ledger.Row314Shared32DirectPage0512
import Collatz.Community.Ledger.Row314Shared32DirectPage0540
import Collatz.Community.Ledger.Row314Shared32DirectPage0622
import Collatz.Community.Ledger.Row314Shared32DirectPage0678
import Collatz.Community.Ledger.Row314Shared32DirectPage0719
import Collatz.Community.Ledger.Row314Shared32DirectPage0761
import Collatz.Community.Ledger.Row314Shared32DirectPage0784
import Collatz.Community.Ledger.Row314Shared32DirectPage0852
import Collatz.Community.Ledger.Row314Shared32DirectPage0883
import Collatz.Community.Ledger.Row314Shared32DirectPage0917
import Collatz.Community.Ledger.Row314Shared32DirectPage0981
import Collatz.Community.Ledger.Row314Shared32DirectPage1069

namespace CollatzConjecture.Row314Shared32DirectJoin11
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector11_729 : Span 11 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 11 729
    Row314Shared32DirectPage0311.sector11_2187 Row314Shared32DirectPage0678.sector740_2187 Row314Shared32DirectPage0981.sector1469_2187
private theorem sector254_729 : Span 254 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 254 729
    Row314Shared32DirectPage0784.sector254_2187 Row314Shared32DirectPage0512.sector983_2187 Row314Shared32DirectPage0883.sector1712_2187
private theorem sector497_729 : Span 497 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 497 729
    Row314Shared32DirectPage0220.sector497_2187 Row314Shared32DirectPage0224.sector1226_2187 Row314Shared32DirectPage1069.sector1955_2187
private theorem sector11_243 : Span 11 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 11 243
    sector11_729 sector254_729 sector497_729
private theorem sector92_729 : Span 92 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 92 729
    Row314Shared32DirectPage0078.sector92_2187 Row314Shared32DirectPage0540.sector821_2187 Row314Shared32DirectPage0917.sector1550_2187
private theorem sector578_729 : Span 578 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 578 729
    Row314Shared32DirectPage0433.sector578_2187 Row314Shared32DirectPage0622.sector1307_2187 Row314Shared32DirectPage0852.sector2036_2187
private theorem sector92_243 : Span 92 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 92 243
    sector92_729 Row314Shared32DirectPage0761.sector335_729 sector578_729
private theorem sector173_729 : Span 173 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 173 729
    Row314Shared32DirectPage0190.sector173_2187 Row314Shared32DirectPage0202.sector902_2187 Row314Shared32DirectPage0236.sector1631_2187
private theorem sector416_729 : Span 416 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 416 729
    Row314Shared32DirectPage0719.sector416_2187 Row314Shared32DirectPage0335.sector1145_2187 Row314Shared32DirectPage0295.sector1874_2187
private theorem sector173_243 : Span 173 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 173 243
    sector173_729 sector416_729 Row314Shared32DirectPage0243.sector659_729
theorem sector11_81 : Span 11 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 11 81
    sector11_243 sector92_243 sector173_243
#print axioms sector11_81
end CollatzConjecture.Row314Shared32DirectJoin11
