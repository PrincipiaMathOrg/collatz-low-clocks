import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0035
import Collatz.Community.Ledger.Row314Shared32DirectPage0104
import Collatz.Community.Ledger.Row314Shared32DirectPage0169
import Collatz.Community.Ledger.Row314Shared32DirectPage0330
import Collatz.Community.Ledger.Row314Shared32DirectPage0363
import Collatz.Community.Ledger.Row314Shared32DirectPage0394
import Collatz.Community.Ledger.Row314Shared32DirectPage0405
import Collatz.Community.Ledger.Row314Shared32DirectPage0408
import Collatz.Community.Ledger.Row314Shared32DirectPage0461
import Collatz.Community.Ledger.Row314Shared32DirectPage0471
import Collatz.Community.Ledger.Row314Shared32DirectPage0499
import Collatz.Community.Ledger.Row314Shared32DirectPage0517
import Collatz.Community.Ledger.Row314Shared32DirectPage0524
import Collatz.Community.Ledger.Row314Shared32DirectPage0534
import Collatz.Community.Ledger.Row314Shared32DirectPage0547
import Collatz.Community.Ledger.Row314Shared32DirectPage0549
import Collatz.Community.Ledger.Row314Shared32DirectPage0552
import Collatz.Community.Ledger.Row314Shared32DirectPage0567
import Collatz.Community.Ledger.Row314Shared32DirectPage0655
import Collatz.Community.Ledger.Row314Shared32DirectPage0657
import Collatz.Community.Ledger.Row314Shared32DirectPage0658
import Collatz.Community.Ledger.Row314Shared32DirectPage0732
import Collatz.Community.Ledger.Row314Shared32DirectPage0739
import Collatz.Community.Ledger.Row314Shared32DirectPage0744
import Collatz.Community.Ledger.Row314Shared32DirectPage0848
import Collatz.Community.Ledger.Row314Shared32DirectPage0870
import Collatz.Community.Ledger.Row314Shared32DirectPage0887
import Collatz.Community.Ledger.Row314Shared32DirectPage0918
import Collatz.Community.Ledger.Row314Shared32DirectPage0938
import Collatz.Community.Ledger.Row314Shared32DirectPage0986

namespace CollatzConjecture.Row314Shared32DirectJoin52
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector52_729 : Span 52 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 52 729
    Row314Shared32DirectPage0567.sector52_2187 Row314Shared32DirectPage0405.sector781_2187 Row314Shared32DirectPage0986.sector1510_2187
private theorem sector1753_2187 : Span 1753 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1753 2187
    Row314Shared32DirectPage0547.sector1753_6561 Row314Shared32DirectPage0363.sector3940_6561 Row314Shared32DirectPage0658.sector6127_6561
private theorem sector295_729 : Span 295 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 295 729
    Row314Shared32DirectPage0547.sector295_2187 Row314Shared32DirectPage0035.sector1024_2187 sector1753_2187
private theorem sector538_729 : Span 538 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 538 729
    Row314Shared32DirectPage0169.sector538_2187 Row314Shared32DirectPage0471.sector1267_2187 Row314Shared32DirectPage0887.sector1996_2187
private theorem sector52_243 : Span 52 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 52 243
    sector52_729 sector295_729 sector538_729
private theorem sector1591_2187 : Span 1591 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1591 2187
    Row314Shared32DirectPage0848.sector1591_6561 Row314Shared32DirectPage0938.sector3778_6561 Row314Shared32DirectPage0657.sector5965_6561
private theorem sector133_729 : Span 133 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 133 729
    Row314Shared32DirectPage0499.sector133_2187 Row314Shared32DirectPage0524.sector862_2187 sector1591_2187
private theorem sector1105_2187 : Span 1105 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1105 2187
    Row314Shared32DirectPage0732.sector1105_6561 Row314Shared32DirectPage0517.sector3292_6561 Row314Shared32DirectPage0870.sector5479_6561
private theorem sector376_729 : Span 376 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 376 729
    Row314Shared32DirectPage0739.sector376_2187 sector1105_2187 Row314Shared32DirectPage0394.sector1834_2187
private theorem sector133_243 : Span 133 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 133 243
    sector133_729 sector376_729 Row314Shared32DirectPage0918.sector619_729
private theorem sector943_2187 : Span 943 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 943 2187
    Row314Shared32DirectPage0104.sector943_6561 Row314Shared32DirectPage0461.sector3130_6561 Row314Shared32DirectPage0552.sector5317_6561
private theorem sector214_729 : Span 214 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 214 729
    Row314Shared32DirectPage0534.sector214_2187 sector943_2187 Row314Shared32DirectPage0744.sector1672_2187
private theorem sector700_729 : Span 700 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 700 729
    Row314Shared32DirectPage0330.sector700_2187 Row314Shared32DirectPage0408.sector1429_2187 Row314Shared32DirectPage0655.sector2158_2187
private theorem sector214_243 : Span 214 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 214 243
    sector214_729 Row314Shared32DirectPage0549.sector457_729 sector700_729
theorem sector52_81 : Span 52 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 52 81
    sector52_243 sector133_243 sector214_243
#print axioms sector52_81
end CollatzConjecture.Row314Shared32DirectJoin52
