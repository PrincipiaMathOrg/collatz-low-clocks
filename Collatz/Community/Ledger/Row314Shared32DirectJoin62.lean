import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0005
import Collatz.Community.Ledger.Row314Shared32DirectPage0143
import Collatz.Community.Ledger.Row314Shared32DirectPage0170
import Collatz.Community.Ledger.Row314Shared32DirectPage0196
import Collatz.Community.Ledger.Row314Shared32DirectPage0298
import Collatz.Community.Ledger.Row314Shared32DirectPage0301
import Collatz.Community.Ledger.Row314Shared32DirectPage0322
import Collatz.Community.Ledger.Row314Shared32DirectPage0332
import Collatz.Community.Ledger.Row314Shared32DirectPage0344
import Collatz.Community.Ledger.Row314Shared32DirectPage0376
import Collatz.Community.Ledger.Row314Shared32DirectPage0473
import Collatz.Community.Ledger.Row314Shared32DirectPage0508
import Collatz.Community.Ledger.Row314Shared32DirectPage0604
import Collatz.Community.Ledger.Row314Shared32DirectPage0636
import Collatz.Community.Ledger.Row314Shared32DirectPage0662
import Collatz.Community.Ledger.Row314Shared32DirectPage0727
import Collatz.Community.Ledger.Row314Shared32DirectPage0740
import Collatz.Community.Ledger.Row314Shared32DirectPage0766
import Collatz.Community.Ledger.Row314Shared32DirectPage0833
import Collatz.Community.Ledger.Row314Shared32DirectPage0889
import Collatz.Community.Ledger.Row314Shared32DirectPage0921
import Collatz.Community.Ledger.Row314Shared32DirectPage0932
import Collatz.Community.Ledger.Row314Shared32DirectPage0982

namespace CollatzConjecture.Row314Shared32DirectJoin62
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector62_729 : Span 62 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 62 729
    Row314Shared32DirectPage0766.sector62_2187 Row314Shared32DirectPage0344.sector791_2187 Row314Shared32DirectPage0727.sector1520_2187
private theorem sector305_729 : Span 305 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 305 729
    Row314Shared32DirectPage0921.sector305_2187 Row314Shared32DirectPage0332.sector1034_2187 Row314Shared32DirectPage0143.sector1763_2187
private theorem sector548_729 : Span 548 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 548 729
    Row314Shared32DirectPage0170.sector548_2187 Row314Shared32DirectPage0508.sector1277_2187 Row314Shared32DirectPage0932.sector2006_2187
private theorem sector62_243 : Span 62 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 62 243
    sector62_729 sector305_729 sector548_729
private theorem sector143_729 : Span 143 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 143 729
    Row314Shared32DirectPage0636.sector143_2187 Row314Shared32DirectPage0662.sector872_2187 Row314Shared32DirectPage0982.sector1601_2187
private theorem sector386_729 : Span 386 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 386 729
    Row314Shared32DirectPage0740.sector386_2187 Row314Shared32DirectPage0604.sector1115_2187 Row314Shared32DirectPage0376.sector1844_2187
private theorem sector629_729 : Span 629 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 629 729
    Row314Shared32DirectPage0833.sector629_2187 Row314Shared32DirectPage0301.sector1358_2187 Row314Shared32DirectPage0889.sector2087_2187
private theorem sector143_243 : Span 143 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 143 243
    sector143_729 sector386_729 sector629_729
private theorem sector710_729 : Span 710 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 710 729
    Row314Shared32DirectPage0005.sector710_2187 Row314Shared32DirectPage0473.sector1439_2187 Row314Shared32DirectPage0322.sector2168_2187
private theorem sector224_243 : Span 224 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 224 243
    Row314Shared32DirectPage0196.sector224_729 Row314Shared32DirectPage0298.sector467_729 sector710_729
theorem sector62_81 : Span 62 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 62 81
    sector62_243 sector143_243 sector224_243
#print axioms sector62_81
end CollatzConjecture.Row314Shared32DirectJoin62
