import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0003
import Collatz.Community.Ledger.Row314Shared32DirectPage0055
import Collatz.Community.Ledger.Row314Shared32DirectPage0071
import Collatz.Community.Ledger.Row314Shared32DirectPage0218
import Collatz.Community.Ledger.Row314Shared32DirectPage0299
import Collatz.Community.Ledger.Row314Shared32DirectPage0378
import Collatz.Community.Ledger.Row314Shared32DirectPage0427
import Collatz.Community.Ledger.Row314Shared32DirectPage0476
import Collatz.Community.Ledger.Row314Shared32DirectPage0494
import Collatz.Community.Ledger.Row314Shared32DirectPage0527
import Collatz.Community.Ledger.Row314Shared32DirectPage0544
import Collatz.Community.Ledger.Row314Shared32DirectPage0591
import Collatz.Community.Ledger.Row314Shared32DirectPage0647
import Collatz.Community.Ledger.Row314Shared32DirectPage0784
import Collatz.Community.Ledger.Row314Shared32DirectPage0816
import Collatz.Community.Ledger.Row314Shared32DirectPage0866
import Collatz.Community.Ledger.Row314Shared32DirectPage0868
import Collatz.Community.Ledger.Row314Shared32DirectPage0956
import Collatz.Community.Ledger.Row314Shared32DirectPage0958
import Collatz.Community.Ledger.Row314Shared32DirectPage1023
import Collatz.Community.Ledger.Row314Shared32DirectPage1059
import Collatz.Community.Ledger.Row314Shared32DirectPage1073

namespace CollatzConjecture.Row314Shared32DirectJoin57
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector786_2187 : Span 786 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 786 2187
    Row314Shared32DirectPage0378.sector786_6561 Row314Shared32DirectPage1073.sector2973_6561 Row314Shared32DirectPage0591.sector5160_6561
private theorem sector57_729 : Span 57 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 57 729
    Row314Shared32DirectPage0591.sector57_2187 sector786_2187 Row314Shared32DirectPage0427.sector1515_2187
private theorem sector57_243 : Span 57 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 57 243
    sector57_729 Row314Shared32DirectPage0003.sector300_729 Row314Shared32DirectPage0868.sector543_729
private theorem sector138_729 : Span 138 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 138 729
    Row314Shared32DirectPage0494.sector138_2187 Row314Shared32DirectPage0071.sector867_2187 Row314Shared32DirectPage0527.sector1596_2187
private theorem sector381_729 : Span 381 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 381 729
    Row314Shared32DirectPage0218.sector381_2187 Row314Shared32DirectPage0816.sector1110_2187 Row314Shared32DirectPage1059.sector1839_2187
private theorem sector138_243 : Span 138 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 138 243
    sector138_729 sector381_729 Row314Shared32DirectPage0055.sector624_729
private theorem sector219_729 : Span 219 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 219 729
    Row314Shared32DirectPage0299.sector219_2187 Row314Shared32DirectPage0544.sector948_2187 Row314Shared32DirectPage1023.sector1677_2187
private theorem sector462_729 : Span 462 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 462 729
    Row314Shared32DirectPage0866.sector462_2187 Row314Shared32DirectPage0956.sector1191_2187 Row314Shared32DirectPage0476.sector1920_2187
private theorem sector705_729 : Span 705 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 705 729
    Row314Shared32DirectPage0647.sector705_2187 Row314Shared32DirectPage0958.sector1434_2187 Row314Shared32DirectPage0784.sector2163_2187
private theorem sector219_243 : Span 219 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 219 243
    sector219_729 sector462_729 sector705_729
theorem sector57_81 : Span 57 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 57 81
    sector57_243 sector138_243 sector219_243
#print axioms sector57_81
end CollatzConjecture.Row314Shared32DirectJoin57
