import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0162
import Collatz.Community.Ledger.Row314Shared32DirectPage0238
import Collatz.Community.Ledger.Row314Shared32DirectPage0260
import Collatz.Community.Ledger.Row314Shared32DirectPage0279
import Collatz.Community.Ledger.Row314Shared32DirectPage0292
import Collatz.Community.Ledger.Row314Shared32DirectPage0319
import Collatz.Community.Ledger.Row314Shared32DirectPage0341
import Collatz.Community.Ledger.Row314Shared32DirectPage0344
import Collatz.Community.Ledger.Row314Shared32DirectPage0355
import Collatz.Community.Ledger.Row314Shared32DirectPage0357
import Collatz.Community.Ledger.Row314Shared32DirectPage0407
import Collatz.Community.Ledger.Row314Shared32DirectPage0434
import Collatz.Community.Ledger.Row314Shared32DirectPage0440
import Collatz.Community.Ledger.Row314Shared32DirectPage0464
import Collatz.Community.Ledger.Row314Shared32DirectPage0468
import Collatz.Community.Ledger.Row314Shared32DirectPage0546
import Collatz.Community.Ledger.Row314Shared32DirectPage0551
import Collatz.Community.Ledger.Row314Shared32DirectPage0589
import Collatz.Community.Ledger.Row314Shared32DirectPage0640
import Collatz.Community.Ledger.Row314Shared32DirectPage0666
import Collatz.Community.Ledger.Row314Shared32DirectPage0722
import Collatz.Community.Ledger.Row314Shared32DirectPage0768
import Collatz.Community.Ledger.Row314Shared32DirectPage0779
import Collatz.Community.Ledger.Row314Shared32DirectPage0792
import Collatz.Community.Ledger.Row314Shared32DirectPage0813
import Collatz.Community.Ledger.Row314Shared32DirectPage0814
import Collatz.Community.Ledger.Row314Shared32DirectPage0827
import Collatz.Community.Ledger.Row314Shared32DirectPage0877
import Collatz.Community.Ledger.Row314Shared32DirectPage0881
import Collatz.Community.Ledger.Row314Shared32DirectPage0902
import Collatz.Community.Ledger.Row314Shared32DirectPage0957
import Collatz.Community.Ledger.Row314Shared32DirectPage1040

namespace CollatzConjecture.Row314Shared32DirectJoin36
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector36_729 : Span 36 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 36 729
    Row314Shared32DirectPage0792.sector36_2187 Row314Shared32DirectPage0440.sector765_2187 Row314Shared32DirectPage1040.sector1494_2187
private theorem sector279_729 : Span 279 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 279 729
    Row314Shared32DirectPage0589.sector279_2187 Row314Shared32DirectPage0957.sector1008_2187 Row314Shared32DirectPage0640.sector1737_2187
private theorem sector522_729 : Span 522 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 522 729
    Row314Shared32DirectPage0292.sector522_2187 Row314Shared32DirectPage0260.sector1251_2187 Row314Shared32DirectPage0722.sector1980_2187
private theorem sector36_243 : Span 36 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 36 243
    sector36_729 sector279_729 sector522_729
private theorem sector117_729 : Span 117 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 117 729
    Row314Shared32DirectPage0768.sector117_2187 Row314Shared32DirectPage0877.sector846_2187 Row314Shared32DirectPage0468.sector1575_2187
private theorem sector360_729 : Span 360 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 360 729
    Row314Shared32DirectPage0546.sector360_2187 Row314Shared32DirectPage0779.sector1089_2187 Row314Shared32DirectPage0238.sector1818_2187
private theorem sector603_729 : Span 603 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 603 729
    Row314Shared32DirectPage0357.sector603_2187 Row314Shared32DirectPage0881.sector1332_2187 Row314Shared32DirectPage0344.sector2061_2187
private theorem sector117_243 : Span 117 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 117 243
    sector117_729 sector360_729 sector603_729
private theorem sector198_2187 : Span 198 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 198 2187
    Row314Shared32DirectPage0813.sector198_6561 Row314Shared32DirectPage0814.sector2385_6561 Row314Shared32DirectPage0434.sector4572_6561
private theorem sector927_2187 : Span 927 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 927 2187
    Row314Shared32DirectPage0902.sector927_6561 Row314Shared32DirectPage0341.sector3114_6561 Row314Shared32DirectPage0666.sector5301_6561
private theorem sector198_729 : Span 198 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 198 729
    sector198_2187 sector927_2187 Row314Shared32DirectPage0319.sector1656_2187
private theorem sector441_729 : Span 441 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 441 729
    Row314Shared32DirectPage0551.sector441_2187 Row314Shared32DirectPage0355.sector1170_2187 Row314Shared32DirectPage0464.sector1899_2187
private theorem sector1413_2187 : Span 1413 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1413 2187
    Row314Shared32DirectPage0162.sector1413_6561 Row314Shared32DirectPage0279.sector3600_6561 Row314Shared32DirectPage0551.sector5787_6561
private theorem sector684_729 : Span 684 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 684 729
    Row314Shared32DirectPage0407.sector684_2187 sector1413_2187 Row314Shared32DirectPage0827.sector2142_2187
private theorem sector198_243 : Span 198 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 198 243
    sector198_729 sector441_729 sector684_729
theorem sector36_81 : Span 36 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 36 81
    sector36_243 sector117_243 sector198_243
#print axioms sector36_81
end CollatzConjecture.Row314Shared32DirectJoin36
