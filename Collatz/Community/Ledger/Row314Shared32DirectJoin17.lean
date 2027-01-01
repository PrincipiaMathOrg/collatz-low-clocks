import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0181
import Collatz.Community.Ledger.Row314Shared32DirectPage0255
import Collatz.Community.Ledger.Row314Shared32DirectPage0275
import Collatz.Community.Ledger.Row314Shared32DirectPage0308
import Collatz.Community.Ledger.Row314Shared32DirectPage0353
import Collatz.Community.Ledger.Row314Shared32DirectPage0368
import Collatz.Community.Ledger.Row314Shared32DirectPage0396
import Collatz.Community.Ledger.Row314Shared32DirectPage0423
import Collatz.Community.Ledger.Row314Shared32DirectPage0427
import Collatz.Community.Ledger.Row314Shared32DirectPage0457
import Collatz.Community.Ledger.Row314Shared32DirectPage0467
import Collatz.Community.Ledger.Row314Shared32DirectPage0487
import Collatz.Community.Ledger.Row314Shared32DirectPage0500
import Collatz.Community.Ledger.Row314Shared32DirectPage0570
import Collatz.Community.Ledger.Row314Shared32DirectPage0583
import Collatz.Community.Ledger.Row314Shared32DirectPage0608
import Collatz.Community.Ledger.Row314Shared32DirectPage0646
import Collatz.Community.Ledger.Row314Shared32DirectPage0668
import Collatz.Community.Ledger.Row314Shared32DirectPage0723
import Collatz.Community.Ledger.Row314Shared32DirectPage0763
import Collatz.Community.Ledger.Row314Shared32DirectPage0814
import Collatz.Community.Ledger.Row314Shared32DirectPage0842
import Collatz.Community.Ledger.Row314Shared32DirectPage0875
import Collatz.Community.Ledger.Row314Shared32DirectPage0935
import Collatz.Community.Ledger.Row314Shared32DirectPage0995
import Collatz.Community.Ledger.Row314Shared32DirectPage1018
import Collatz.Community.Ledger.Row314Shared32DirectPage1043
import Collatz.Community.Ledger.Row314Shared32DirectPage1067
import Collatz.Community.Ledger.Row314Shared32DirectPage1071
import Collatz.Community.Ledger.Row314Shared32DirectPage1072

namespace CollatzConjecture.Row314Shared32DirectJoin17
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector260_729 : Span 260 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 260 729
    Row314Shared32DirectPage1072.sector260_2187 Row314Shared32DirectPage0487.sector989_2187 Row314Shared32DirectPage0646.sector1718_2187
private theorem sector1232_2187 : Span 1232 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1232 2187
    Row314Shared32DirectPage0763.sector1232_6561 Row314Shared32DirectPage0995.sector3419_6561 Row314Shared32DirectPage0255.sector5606_6561
private theorem sector503_729 : Span 503 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 503 729
    Row314Shared32DirectPage0608.sector503_2187 sector1232_2187 Row314Shared32DirectPage0723.sector1961_2187
private theorem sector17_243 : Span 17 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 17 243
    Row314Shared32DirectPage0181.sector17_729 sector260_729 sector503_729
private theorem sector98_729 : Span 98 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 98 729
    Row314Shared32DirectPage1018.sector98_2187 Row314Shared32DirectPage0842.sector827_2187 Row314Shared32DirectPage0353.sector1556_2187
private theorem sector341_729 : Span 341 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 341 729
    Row314Shared32DirectPage0308.sector341_2187 Row314Shared32DirectPage0457.sector1070_2187 Row314Shared32DirectPage0427.sector1799_2187
private theorem sector2042_2187 : Span 2042 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 2042 2187
    Row314Shared32DirectPage0935.sector2042_6561 Row314Shared32DirectPage0467.sector4229_6561 Row314Shared32DirectPage0668.sector6416_6561
private theorem sector584_729 : Span 584 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 584 729
    Row314Shared32DirectPage0814.sector584_2187 Row314Shared32DirectPage0423.sector1313_2187 sector2042_2187
private theorem sector98_243 : Span 98 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 98 243
    sector98_729 sector341_729 sector584_729
private theorem sector179_729 : Span 179 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 179 729
    Row314Shared32DirectPage0500.sector179_2187 Row314Shared32DirectPage1067.sector908_2187 Row314Shared32DirectPage0275.sector1637_2187
private theorem sector1880_2187 : Span 1880 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1880 2187
    Row314Shared32DirectPage1071.sector1880_6561 Row314Shared32DirectPage0570.sector4067_6561 Row314Shared32DirectPage0875.sector6254_6561
private theorem sector422_729 : Span 422 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 422 729
    Row314Shared32DirectPage0368.sector422_2187 Row314Shared32DirectPage1043.sector1151_2187 sector1880_2187
private theorem sector665_729 : Span 665 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 665 729
    Row314Shared32DirectPage0875.sector665_2187 Row314Shared32DirectPage0583.sector1394_2187 Row314Shared32DirectPage0396.sector2123_2187
private theorem sector179_243 : Span 179 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 179 243
    sector179_729 sector422_729 sector665_729
theorem sector17_81 : Span 17 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 17 81
    sector17_243 sector98_243 sector179_243
#print axioms sector17_81
end CollatzConjecture.Row314Shared32DirectJoin17
