import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0007
import Collatz.Community.Ledger.Row314Shared32DirectPage0104
import Collatz.Community.Ledger.Row314Shared32DirectPage0204
import Collatz.Community.Ledger.Row314Shared32DirectPage0257
import Collatz.Community.Ledger.Row314Shared32DirectPage0365
import Collatz.Community.Ledger.Row314Shared32DirectPage0397
import Collatz.Community.Ledger.Row314Shared32DirectPage0418
import Collatz.Community.Ledger.Row314Shared32DirectPage0465
import Collatz.Community.Ledger.Row314Shared32DirectPage0477
import Collatz.Community.Ledger.Row314Shared32DirectPage0567
import Collatz.Community.Ledger.Row314Shared32DirectPage0601
import Collatz.Community.Ledger.Row314Shared32DirectPage0628
import Collatz.Community.Ledger.Row314Shared32DirectPage0665
import Collatz.Community.Ledger.Row314Shared32DirectPage0754
import Collatz.Community.Ledger.Row314Shared32DirectPage0764
import Collatz.Community.Ledger.Row314Shared32DirectPage0817
import Collatz.Community.Ledger.Row314Shared32DirectPage0843
import Collatz.Community.Ledger.Row314Shared32DirectPage0850
import Collatz.Community.Ledger.Row314Shared32DirectPage0861
import Collatz.Community.Ledger.Row314Shared32DirectPage0922
import Collatz.Community.Ledger.Row314Shared32DirectPage0948
import Collatz.Community.Ledger.Row314Shared32DirectPage0949
import Collatz.Community.Ledger.Row314Shared32DirectPage0951
import Collatz.Community.Ledger.Row314Shared32DirectPage0960
import Collatz.Community.Ledger.Row314Shared32DirectPage1074

namespace CollatzConjecture.Row314Shared32DirectJoin73
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector154_729 : Span 154 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 154 729
    Row314Shared32DirectPage0365.sector154_2187 Row314Shared32DirectPage0257.sector883_2187 Row314Shared32DirectPage0960.sector1612_2187
private theorem sector1126_2187 : Span 1126 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1126 2187
    Row314Shared32DirectPage0764.sector1126_6561 Row314Shared32DirectPage0418.sector3313_6561 Row314Shared32DirectPage0843.sector5500_6561
private theorem sector1855_2187 : Span 1855 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1855 2187
    Row314Shared32DirectPage0861.sector1855_6561 Row314Shared32DirectPage0397.sector4042_6561 Row314Shared32DirectPage0665.sector6229_6561
private theorem sector397_729 : Span 397 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 397 729
    Row314Shared32DirectPage0951.sector397_2187 sector1126_2187 sector1855_2187
private theorem sector640_2187 : Span 640 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 640 2187
    Row314Shared32DirectPage0477.sector640_6561 Row314Shared32DirectPage0567.sector2827_6561 Row314Shared32DirectPage0949.sector5014_6561
private theorem sector640_729 : Span 640 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 640 729
    sector640_2187 Row314Shared32DirectPage0104.sector1369_2187 Row314Shared32DirectPage1074.sector2098_2187
private theorem sector154_243 : Span 154 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 154 243
    sector154_729 sector397_729 sector640_729
private theorem sector235_729 : Span 235 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 235 729
    Row314Shared32DirectPage0948.sector235_2187 Row314Shared32DirectPage0204.sector964_2187 Row314Shared32DirectPage0007.sector1693_2187
private theorem sector478_729 : Span 478 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 478 729
    Row314Shared32DirectPage0922.sector478_2187 Row314Shared32DirectPage0850.sector1207_2187 Row314Shared32DirectPage0628.sector1936_2187
private theorem sector721_729 : Span 721 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 721 729
    Row314Shared32DirectPage0817.sector721_2187 Row314Shared32DirectPage0601.sector1450_2187 Row314Shared32DirectPage0754.sector2179_2187
private theorem sector235_243 : Span 235 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 235 243
    sector235_729 sector478_729 sector721_729
theorem sector73_81 : Span 73 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 73 81
    Row314Shared32DirectPage0465.sector73_243 sector154_243 sector235_243
#print axioms sector73_81
end CollatzConjecture.Row314Shared32DirectJoin73
