import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0001
import Collatz.Community.Ledger.Row314Shared32DirectPage0012
import Collatz.Community.Ledger.Row314Shared32DirectPage0017
import Collatz.Community.Ledger.Row314Shared32DirectPage0118
import Collatz.Community.Ledger.Row314Shared32DirectPage0226
import Collatz.Community.Ledger.Row314Shared32DirectPage0245
import Collatz.Community.Ledger.Row314Shared32DirectPage0253
import Collatz.Community.Ledger.Row314Shared32DirectPage0440
import Collatz.Community.Ledger.Row314Shared32DirectPage0446
import Collatz.Community.Ledger.Row314Shared32DirectPage0509
import Collatz.Community.Ledger.Row314Shared32DirectPage0541
import Collatz.Community.Ledger.Row314Shared32DirectPage0643
import Collatz.Community.Ledger.Row314Shared32DirectPage0676
import Collatz.Community.Ledger.Row314Shared32DirectPage0714
import Collatz.Community.Ledger.Row314Shared32DirectPage0792
import Collatz.Community.Ledger.Row314Shared32DirectPage0822
import Collatz.Community.Ledger.Row314Shared32DirectPage0836
import Collatz.Community.Ledger.Row314Shared32DirectPage0876
import Collatz.Community.Ledger.Row314Shared32DirectPage0897
import Collatz.Community.Ledger.Row314Shared32DirectPage0938
import Collatz.Community.Ledger.Row314Shared32DirectPage0965

namespace CollatzConjecture.Row314Shared32DirectJoin71
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector314_729 : Span 314 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 314 729
    Row314Shared32DirectPage0897.sector314_2187 Row314Shared32DirectPage0440.sector1043_2187 Row314Shared32DirectPage0509.sector1772_2187
private theorem sector2015_2187 : Span 2015 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 2015 2187
    Row314Shared32DirectPage0965.sector2015_6561 Row314Shared32DirectPage0836.sector4202_6561 Row314Shared32DirectPage0876.sector6389_6561
private theorem sector557_729 : Span 557 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 557 729
    Row314Shared32DirectPage0714.sector557_2187 Row314Shared32DirectPage0541.sector1286_2187 sector2015_2187
private theorem sector71_243 : Span 71 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 71 243
    Row314Shared32DirectPage0253.sector71_729 sector314_729 sector557_729
private theorem sector152_729 : Span 152 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 152 729
    Row314Shared32DirectPage0938.sector152_2187 Row314Shared32DirectPage0012.sector881_2187 Row314Shared32DirectPage0446.sector1610_2187
private theorem sector395_729 : Span 395 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 395 729
    Row314Shared32DirectPage0118.sector395_2187 Row314Shared32DirectPage0643.sector1124_2187 Row314Shared32DirectPage0792.sector1853_2187
private theorem sector152_243 : Span 152 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 152 243
    sector152_729 sector395_729 Row314Shared32DirectPage0001.sector638_729
private theorem sector719_729 : Span 719 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 719 729
    Row314Shared32DirectPage0245.sector719_2187 Row314Shared32DirectPage0822.sector1448_2187 Row314Shared32DirectPage0676.sector2177_2187
private theorem sector233_243 : Span 233 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 233 243
    Row314Shared32DirectPage0017.sector233_729 Row314Shared32DirectPage0226.sector476_729 sector719_729
theorem sector71_81 : Span 71 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 71 81
    sector71_243 sector152_243 sector233_243
#print axioms sector71_81
end CollatzConjecture.Row314Shared32DirectJoin71
