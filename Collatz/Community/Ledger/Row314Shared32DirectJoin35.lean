import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0016
import Collatz.Community.Ledger.Row314Shared32DirectPage0068
import Collatz.Community.Ledger.Row314Shared32DirectPage0069
import Collatz.Community.Ledger.Row314Shared32DirectPage0106
import Collatz.Community.Ledger.Row314Shared32DirectPage0142
import Collatz.Community.Ledger.Row314Shared32DirectPage0147
import Collatz.Community.Ledger.Row314Shared32DirectPage0179
import Collatz.Community.Ledger.Row314Shared32DirectPage0205
import Collatz.Community.Ledger.Row314Shared32DirectPage0417
import Collatz.Community.Ledger.Row314Shared32DirectPage0428
import Collatz.Community.Ledger.Row314Shared32DirectPage0430
import Collatz.Community.Ledger.Row314Shared32DirectPage0434
import Collatz.Community.Ledger.Row314Shared32DirectPage0501
import Collatz.Community.Ledger.Row314Shared32DirectPage0550
import Collatz.Community.Ledger.Row314Shared32DirectPage0604
import Collatz.Community.Ledger.Row314Shared32DirectPage0614
import Collatz.Community.Ledger.Row314Shared32DirectPage0703
import Collatz.Community.Ledger.Row314Shared32DirectPage0816
import Collatz.Community.Ledger.Row314Shared32DirectPage0857
import Collatz.Community.Ledger.Row314Shared32DirectPage0866
import Collatz.Community.Ledger.Row314Shared32DirectPage0936
import Collatz.Community.Ledger.Row314Shared32DirectPage0952
import Collatz.Community.Ledger.Row314Shared32DirectPage1003
import Collatz.Community.Ledger.Row314Shared32DirectPage1004
import Collatz.Community.Ledger.Row314Shared32DirectPage1013

namespace CollatzConjecture.Row314Shared32DirectJoin35
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector278_729 : Span 278 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 278 729
    Row314Shared32DirectPage0501.sector278_2187 Row314Shared32DirectPage1003.sector1007_2187 Row314Shared32DirectPage0703.sector1736_2187
private theorem sector521_729 : Span 521 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 521 729
    Row314Shared32DirectPage0434.sector521_2187 Row314Shared32DirectPage0604.sector1250_2187 Row314Shared32DirectPage0106.sector1979_2187
private theorem sector35_243 : Span 35 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 35 243
    Row314Shared32DirectPage0069.sector35_729 sector278_729 sector521_729
private theorem sector116_729 : Span 116 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 116 729
    Row314Shared32DirectPage0417.sector116_2187 Row314Shared32DirectPage0430.sector845_2187 Row314Shared32DirectPage0205.sector1574_2187
private theorem sector359_729 : Span 359 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 359 729
    Row314Shared32DirectPage1013.sector359_2187 Row314Shared32DirectPage0816.sector1088_2187 Row314Shared32DirectPage0068.sector1817_2187
private theorem sector602_729 : Span 602 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 602 729
    Row314Shared32DirectPage0614.sector602_2187 Row314Shared32DirectPage1004.sector1331_2187 Row314Shared32DirectPage0857.sector2060_2187
private theorem sector116_243 : Span 116 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 116 243
    sector116_729 sector359_729 sector602_729
private theorem sector197_729 : Span 197 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 197 729
    Row314Shared32DirectPage0147.sector197_2187 Row314Shared32DirectPage0179.sector926_2187 Row314Shared32DirectPage0142.sector1655_2187
private theorem sector1169_2187 : Span 1169 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1169 2187
    Row314Shared32DirectPage0952.sector1169_6561 Row314Shared32DirectPage0550.sector3356_6561 Row314Shared32DirectPage0866.sector5543_6561
private theorem sector440_729 : Span 440 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 440 729
    Row314Shared32DirectPage0936.sector440_2187 sector1169_2187 Row314Shared32DirectPage0428.sector1898_2187
private theorem sector197_243 : Span 197 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 197 243
    sector197_729 sector440_729 Row314Shared32DirectPage0016.sector683_729
theorem sector35_81 : Span 35 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 35 81
    sector35_243 sector116_243 sector197_243
#print axioms sector35_81
end CollatzConjecture.Row314Shared32DirectJoin35
