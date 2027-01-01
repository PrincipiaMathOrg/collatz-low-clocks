import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0003
import Collatz.Community.Ledger.Row314Shared32DirectPage0095
import Collatz.Community.Ledger.Row314Shared32DirectPage0141
import Collatz.Community.Ledger.Row314Shared32DirectPage0188
import Collatz.Community.Ledger.Row314Shared32DirectPage0285
import Collatz.Community.Ledger.Row314Shared32DirectPage0291
import Collatz.Community.Ledger.Row314Shared32DirectPage0311
import Collatz.Community.Ledger.Row314Shared32DirectPage0338
import Collatz.Community.Ledger.Row314Shared32DirectPage0407
import Collatz.Community.Ledger.Row314Shared32DirectPage0458
import Collatz.Community.Ledger.Row314Shared32DirectPage0470
import Collatz.Community.Ledger.Row314Shared32DirectPage0520
import Collatz.Community.Ledger.Row314Shared32DirectPage0592
import Collatz.Community.Ledger.Row314Shared32DirectPage0684
import Collatz.Community.Ledger.Row314Shared32DirectPage0706
import Collatz.Community.Ledger.Row314Shared32DirectPage0709
import Collatz.Community.Ledger.Row314Shared32DirectPage0771
import Collatz.Community.Ledger.Row314Shared32DirectPage0805
import Collatz.Community.Ledger.Row314Shared32DirectPage0861
import Collatz.Community.Ledger.Row314Shared32DirectPage0865
import Collatz.Community.Ledger.Row314Shared32DirectPage0873
import Collatz.Community.Ledger.Row314Shared32DirectPage0942
import Collatz.Community.Ledger.Row314Shared32DirectPage0944
import Collatz.Community.Ledger.Row314Shared32DirectPage0990
import Collatz.Community.Ledger.Row314Shared32DirectPage1000

namespace CollatzConjecture.Row314Shared32DirectJoin12
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector12_729 : Span 12 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 12 729
    Row314Shared32DirectPage0095.sector12_2187 Row314Shared32DirectPage0861.sector741_2187 Row314Shared32DirectPage0141.sector1470_2187
private theorem sector1227_2187 : Span 1227 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1227 2187
    Row314Shared32DirectPage0520.sector1227_6561 Row314Shared32DirectPage0865.sector3414_6561 Row314Shared32DirectPage0311.sector5601_6561
private theorem sector498_729 : Span 498 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 498 729
    Row314Shared32DirectPage0338.sector498_2187 sector1227_2187 Row314Shared32DirectPage0873.sector1956_2187
private theorem sector12_243 : Span 12 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 12 243
    sector12_729 Row314Shared32DirectPage0944.sector255_729 sector498_729
private theorem sector336_729 : Span 336 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 336 729
    Row314Shared32DirectPage0771.sector336_2187 Row314Shared32DirectPage0458.sector1065_2187 Row314Shared32DirectPage0706.sector1794_2187
private theorem sector579_729 : Span 579 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 579 729
    Row314Shared32DirectPage0285.sector579_2187 Row314Shared32DirectPage0407.sector1308_2187 Row314Shared32DirectPage0709.sector2037_2187
private theorem sector93_243 : Span 93 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 93 243
    Row314Shared32DirectPage0592.sector93_729 sector336_729 sector579_729
private theorem sector417_729 : Span 417 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 417 729
    Row314Shared32DirectPage0003.sector417_2187 Row314Shared32DirectPage0470.sector1146_2187 Row314Shared32DirectPage1000.sector1875_2187
private theorem sector2118_2187 : Span 2118 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 2118 2187
    Row314Shared32DirectPage0990.sector2118_6561 Row314Shared32DirectPage0805.sector4305_6561 Row314Shared32DirectPage0684.sector6492_6561
private theorem sector660_729 : Span 660 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 660 729
    Row314Shared32DirectPage0291.sector660_2187 Row314Shared32DirectPage0188.sector1389_2187 sector2118_2187
private theorem sector174_243 : Span 174 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 174 243
    Row314Shared32DirectPage0942.sector174_729 sector417_729 sector660_729
theorem sector12_81 : Span 12 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 12 81
    sector12_243 sector93_243 sector174_243
#print axioms sector12_81
end CollatzConjecture.Row314Shared32DirectJoin12
