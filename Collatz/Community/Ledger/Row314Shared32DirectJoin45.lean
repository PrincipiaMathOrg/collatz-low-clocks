import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0000
import Collatz.Community.Ledger.Row314Shared32DirectPage0146
import Collatz.Community.Ledger.Row314Shared32DirectPage0176
import Collatz.Community.Ledger.Row314Shared32DirectPage0272
import Collatz.Community.Ledger.Row314Shared32DirectPage0307
import Collatz.Community.Ledger.Row314Shared32DirectPage0327
import Collatz.Community.Ledger.Row314Shared32DirectPage0445
import Collatz.Community.Ledger.Row314Shared32DirectPage0447
import Collatz.Community.Ledger.Row314Shared32DirectPage0452
import Collatz.Community.Ledger.Row314Shared32DirectPage0481
import Collatz.Community.Ledger.Row314Shared32DirectPage0498
import Collatz.Community.Ledger.Row314Shared32DirectPage0503
import Collatz.Community.Ledger.Row314Shared32DirectPage0536
import Collatz.Community.Ledger.Row314Shared32DirectPage0541
import Collatz.Community.Ledger.Row314Shared32DirectPage0587
import Collatz.Community.Ledger.Row314Shared32DirectPage0592
import Collatz.Community.Ledger.Row314Shared32DirectPage0601
import Collatz.Community.Ledger.Row314Shared32DirectPage0685
import Collatz.Community.Ledger.Row314Shared32DirectPage0707
import Collatz.Community.Ledger.Row314Shared32DirectPage0800
import Collatz.Community.Ledger.Row314Shared32DirectPage0812
import Collatz.Community.Ledger.Row314Shared32DirectPage0851
import Collatz.Community.Ledger.Row314Shared32DirectPage0859
import Collatz.Community.Ledger.Row314Shared32DirectPage0913
import Collatz.Community.Ledger.Row314Shared32DirectPage0932
import Collatz.Community.Ledger.Row314Shared32DirectPage0961
import Collatz.Community.Ledger.Row314Shared32DirectPage0989
import Collatz.Community.Ledger.Row314Shared32DirectPage0993
import Collatz.Community.Ledger.Row314Shared32DirectPage1074

namespace CollatzConjecture.Row314Shared32DirectJoin45
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector774_2187 : Span 774 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 774 2187
    Row314Shared32DirectPage0327.sector774_6561 Row314Shared32DirectPage0503.sector2961_6561 Row314Shared32DirectPage0993.sector5148_6561
private theorem sector45_729 : Span 45 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 45 729
    Row314Shared32DirectPage0498.sector45_2187 sector774_2187 Row314Shared32DirectPage0707.sector1503_2187
private theorem sector288_729 : Span 288 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 288 729
    Row314Shared32DirectPage0587.sector288_2187 Row314Shared32DirectPage0601.sector1017_2187 Row314Shared32DirectPage0176.sector1746_2187
private theorem sector1260_2187 : Span 1260 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1260 2187
    Row314Shared32DirectPage0859.sector1260_6561 Row314Shared32DirectPage0452.sector3447_6561 Row314Shared32DirectPage0913.sector5634_6561
private theorem sector531_729 : Span 531 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 531 729
    Row314Shared32DirectPage0989.sector531_2187 sector1260_2187 Row314Shared32DirectPage1074.sector1989_2187
private theorem sector45_243 : Span 45 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 45 243
    sector45_729 sector288_729 sector531_729
private theorem sector126_2187 : Span 126 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 126 2187
    Row314Shared32DirectPage0851.sector126_6561 Row314Shared32DirectPage0536.sector2313_6561 Row314Shared32DirectPage0685.sector4500_6561
private theorem sector126_729 : Span 126 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 126 729
    sector126_2187 Row314Shared32DirectPage0541.sector855_2187 Row314Shared32DirectPage0307.sector1584_2187
private theorem sector369_729 : Span 369 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 369 729
    Row314Shared32DirectPage0481.sector369_2187 Row314Shared32DirectPage0800.sector1098_2187 Row314Shared32DirectPage0447.sector1827_2187
private theorem sector612_729 : Span 612 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 612 729
    Row314Shared32DirectPage0961.sector612_2187 Row314Shared32DirectPage0932.sector1341_2187 Row314Shared32DirectPage0592.sector2070_2187
private theorem sector126_243 : Span 126 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 126 243
    sector126_729 sector369_729 sector612_729
private theorem sector693_729 : Span 693 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 693 729
    Row314Shared32DirectPage0272.sector693_2187 Row314Shared32DirectPage0445.sector1422_2187 Row314Shared32DirectPage0812.sector2151_2187
private theorem sector207_243 : Span 207 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 207 243
    Row314Shared32DirectPage0146.sector207_729 Row314Shared32DirectPage0000.sector450_729 sector693_729
theorem sector45_81 : Span 45 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 45 81
    sector45_243 sector126_243 sector207_243
#print axioms sector45_81
end CollatzConjecture.Row314Shared32DirectJoin45
