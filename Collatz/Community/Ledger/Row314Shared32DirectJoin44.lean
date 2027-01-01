import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0008
import Collatz.Community.Ledger.Row314Shared32DirectPage0015
import Collatz.Community.Ledger.Row314Shared32DirectPage0043
import Collatz.Community.Ledger.Row314Shared32DirectPage0138
import Collatz.Community.Ledger.Row314Shared32DirectPage0200
import Collatz.Community.Ledger.Row314Shared32DirectPage0201
import Collatz.Community.Ledger.Row314Shared32DirectPage0275
import Collatz.Community.Ledger.Row314Shared32DirectPage0303
import Collatz.Community.Ledger.Row314Shared32DirectPage0368
import Collatz.Community.Ledger.Row314Shared32DirectPage0399
import Collatz.Community.Ledger.Row314Shared32DirectPage0416
import Collatz.Community.Ledger.Row314Shared32DirectPage0419
import Collatz.Community.Ledger.Row314Shared32DirectPage0455
import Collatz.Community.Ledger.Row314Shared32DirectPage0458
import Collatz.Community.Ledger.Row314Shared32DirectPage0483
import Collatz.Community.Ledger.Row314Shared32DirectPage0588
import Collatz.Community.Ledger.Row314Shared32DirectPage0610
import Collatz.Community.Ledger.Row314Shared32DirectPage0631
import Collatz.Community.Ledger.Row314Shared32DirectPage0715
import Collatz.Community.Ledger.Row314Shared32DirectPage0767
import Collatz.Community.Ledger.Row314Shared32DirectPage0777
import Collatz.Community.Ledger.Row314Shared32DirectPage0798
import Collatz.Community.Ledger.Row314Shared32DirectPage0814
import Collatz.Community.Ledger.Row314Shared32DirectPage0832
import Collatz.Community.Ledger.Row314Shared32DirectPage0838
import Collatz.Community.Ledger.Row314Shared32DirectPage0869
import Collatz.Community.Ledger.Row314Shared32DirectPage0878
import Collatz.Community.Ledger.Row314Shared32DirectPage0920
import Collatz.Community.Ledger.Row314Shared32DirectPage1016
import Collatz.Community.Ledger.Row314Shared32DirectPage1034
import Collatz.Community.Ledger.Row314Shared32DirectPage1054

namespace CollatzConjecture.Row314Shared32DirectJoin44
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector44_729 : Span 44 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 44 729
    Row314Shared32DirectPage0015.sector44_2187 Row314Shared32DirectPage0303.sector773_2187 Row314Shared32DirectPage0458.sector1502_2187
private theorem sector1745_2187 : Span 1745 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1745 2187
    Row314Shared32DirectPage1054.sector1745_6561 Row314Shared32DirectPage0832.sector3932_6561 Row314Shared32DirectPage0814.sector6119_6561
private theorem sector287_729 : Span 287 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 287 729
    Row314Shared32DirectPage0588.sector287_2187 Row314Shared32DirectPage0455.sector1016_2187 sector1745_2187
private theorem sector530_729 : Span 530 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 530 729
    Row314Shared32DirectPage0399.sector530_2187 Row314Shared32DirectPage0777.sector1259_2187 Row314Shared32DirectPage1034.sector1988_2187
private theorem sector44_243 : Span 44 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 44 243
    sector44_729 sector287_729 sector530_729
private theorem sector611_2187 : Span 611 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 611 2187
    Row314Shared32DirectPage0483.sector611_6561 Row314Shared32DirectPage0200.sector2798_6561 Row314Shared32DirectPage0715.sector4985_6561
private theorem sector1340_2187 : Span 1340 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1340 2187
    Row314Shared32DirectPage0610.sector1340_6561 Row314Shared32DirectPage0275.sector3527_6561 Row314Shared32DirectPage0838.sector5714_6561
private theorem sector611_729 : Span 611 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 611 729
    sector611_2187 sector1340_2187 Row314Shared32DirectPage0767.sector2069_2187
private theorem sector125_243 : Span 125 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 125 243
    Row314Shared32DirectPage0869.sector125_729 Row314Shared32DirectPage0416.sector368_729 sector611_729
private theorem sector1664_2187 : Span 1664 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 1664 2187
    Row314Shared32DirectPage1016.sector1664_6561 Row314Shared32DirectPage0368.sector3851_6561 Row314Shared32DirectPage0878.sector6038_6561
private theorem sector206_729 : Span 206 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 206 729
    Row314Shared32DirectPage0920.sector206_2187 Row314Shared32DirectPage0138.sector935_2187 sector1664_2187
private theorem sector449_729 : Span 449 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 449 729
    Row314Shared32DirectPage0201.sector449_2187 Row314Shared32DirectPage0043.sector1178_2187 Row314Shared32DirectPage0008.sector1907_2187
private theorem sector692_729 : Span 692 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 692 729
    Row314Shared32DirectPage0419.sector692_2187 Row314Shared32DirectPage0798.sector1421_2187 Row314Shared32DirectPage0631.sector2150_2187
private theorem sector206_243 : Span 206 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 206 243
    sector206_729 sector449_729 sector692_729
theorem sector44_81 : Span 44 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 44 81
    sector44_243 sector125_243 sector206_243
#print axioms sector44_81
end CollatzConjecture.Row314Shared32DirectJoin44
