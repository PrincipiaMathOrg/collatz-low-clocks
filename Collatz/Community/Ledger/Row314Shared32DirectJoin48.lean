import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0123
import Collatz.Community.Ledger.Row314Shared32DirectPage0378
import Collatz.Community.Ledger.Row314Shared32DirectPage0401
import Collatz.Community.Ledger.Row314Shared32DirectPage0406
import Collatz.Community.Ledger.Row314Shared32DirectPage0421
import Collatz.Community.Ledger.Row314Shared32DirectPage0426
import Collatz.Community.Ledger.Row314Shared32DirectPage0439
import Collatz.Community.Ledger.Row314Shared32DirectPage0449
import Collatz.Community.Ledger.Row314Shared32DirectPage0471
import Collatz.Community.Ledger.Row314Shared32DirectPage0485
import Collatz.Community.Ledger.Row314Shared32DirectPage0507
import Collatz.Community.Ledger.Row314Shared32DirectPage0508
import Collatz.Community.Ledger.Row314Shared32DirectPage0574
import Collatz.Community.Ledger.Row314Shared32DirectPage0575
import Collatz.Community.Ledger.Row314Shared32DirectPage0663
import Collatz.Community.Ledger.Row314Shared32DirectPage0687
import Collatz.Community.Ledger.Row314Shared32DirectPage0693
import Collatz.Community.Ledger.Row314Shared32DirectPage0702
import Collatz.Community.Ledger.Row314Shared32DirectPage0733
import Collatz.Community.Ledger.Row314Shared32DirectPage0737
import Collatz.Community.Ledger.Row314Shared32DirectPage0752
import Collatz.Community.Ledger.Row314Shared32DirectPage0802
import Collatz.Community.Ledger.Row314Shared32DirectPage0843
import Collatz.Community.Ledger.Row314Shared32DirectPage0872
import Collatz.Community.Ledger.Row314Shared32DirectPage0873
import Collatz.Community.Ledger.Row314Shared32DirectPage0917
import Collatz.Community.Ledger.Row314Shared32DirectPage0992
import Collatz.Community.Ledger.Row314Shared32DirectPage1019
import Collatz.Community.Ledger.Row314Shared32DirectPage1055

namespace CollatzConjecture.Row314Shared32DirectJoin48
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector48_2187 : Span 48 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 48 2187
    Row314Shared32DirectPage0575.sector48_6561 Row314Shared32DirectPage0421.sector2235_6561 Row314Shared32DirectPage1019.sector4422_6561
private theorem sector48_729 : Span 48 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 48 729
    sector48_2187 Row314Shared32DirectPage0401.sector777_2187 Row314Shared32DirectPage0917.sector1506_2187
private theorem sector291_2187 : Span 291 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 291 2187
    Row314Shared32DirectPage0702.sector291_6561 Row314Shared32DirectPage0123.sector2478_6561 Row314Shared32DirectPage0992.sector4665_6561
private theorem sector291_729 : Span 291 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 291 729
    sector291_2187 Row314Shared32DirectPage0378.sector1020_2187 Row314Shared32DirectPage0485.sector1749_2187
private theorem sector48_243 : Span 48 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 48 243
    sector48_729 sector291_729 Row314Shared32DirectPage0449.sector534_729
private theorem sector129_729 : Span 129 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 129 729
    Row314Shared32DirectPage0872.sector129_2187 Row314Shared32DirectPage0843.sector858_2187 Row314Shared32DirectPage0426.sector1587_2187
private theorem sector372_729 : Span 372 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 372 729
    Row314Shared32DirectPage0574.sector372_2187 Row314Shared32DirectPage0507.sector1101_2187 Row314Shared32DirectPage0802.sector1830_2187
private theorem sector129_243 : Span 129 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 129 243
    sector129_729 sector372_729 Row314Shared32DirectPage0873.sector615_729
private theorem sector1668_2187 : Span 1668 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1668 2187
    Row314Shared32DirectPage1055.sector1668_6561 Row314Shared32DirectPage0687.sector3855_6561 Row314Shared32DirectPage0737.sector6042_6561
private theorem sector210_729 : Span 210 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 210 729
    Row314Shared32DirectPage0439.sector210_2187 Row314Shared32DirectPage0663.sector939_2187 sector1668_2187
private theorem sector453_729 : Span 453 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 453 729
    Row314Shared32DirectPage0733.sector453_2187 Row314Shared32DirectPage0406.sector1182_2187 Row314Shared32DirectPage0752.sector1911_2187
private theorem sector696_729 : Span 696 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 696 729
    Row314Shared32DirectPage0693.sector696_2187 Row314Shared32DirectPage0471.sector1425_2187 Row314Shared32DirectPage0508.sector2154_2187
private theorem sector210_243 : Span 210 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 210 243
    sector210_729 sector453_729 sector696_729
theorem sector48_81 : Span 48 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 48 81
    sector48_243 sector129_243 sector210_243
#print axioms sector48_81
end CollatzConjecture.Row314Shared32DirectJoin48
