import Collatz.Community.Ledger.Row314NativeProgressionSplit
import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared32DirectPage0076
import Collatz.Community.Ledger.Row314Shared32DirectPage0131
import Collatz.Community.Ledger.Row314Shared32DirectPage0222
import Collatz.Community.Ledger.Row314Shared32DirectPage0266
import Collatz.Community.Ledger.Row314Shared32DirectPage0282
import Collatz.Community.Ledger.Row314Shared32DirectPage0286
import Collatz.Community.Ledger.Row314Shared32DirectPage0313
import Collatz.Community.Ledger.Row314Shared32DirectPage0339
import Collatz.Community.Ledger.Row314Shared32DirectPage0377
import Collatz.Community.Ledger.Row314Shared32DirectPage0393
import Collatz.Community.Ledger.Row314Shared32DirectPage0443
import Collatz.Community.Ledger.Row314Shared32DirectPage0492
import Collatz.Community.Ledger.Row314Shared32DirectPage0504
import Collatz.Community.Ledger.Row314Shared32DirectPage0650
import Collatz.Community.Ledger.Row314Shared32DirectPage0709
import Collatz.Community.Ledger.Row314Shared32DirectPage0713
import Collatz.Community.Ledger.Row314Shared32DirectPage0738
import Collatz.Community.Ledger.Row314Shared32DirectPage0750
import Collatz.Community.Ledger.Row314Shared32DirectPage0804
import Collatz.Community.Ledger.Row314Shared32DirectPage0828
import Collatz.Community.Ledger.Row314Shared32DirectPage0831
import Collatz.Community.Ledger.Row314Shared32DirectPage0908
import Collatz.Community.Ledger.Row314Shared32DirectPage0959
import Collatz.Community.Ledger.Row314Shared32DirectPage1002

namespace CollatzConjecture.Row314Shared32DirectJoin00
open Row314Shared32DirectBook (Span)
open Row314DirectAffineCoupons (Bought val)

private theorem sector729_2187 : Span 729 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 729 2187
    Row314Shared32DirectPage0831.sector729_6561 Row314Shared32DirectPage0504.sector2916_6561 Row314Shared32DirectPage0339.sector5103_6561
private theorem sector0_729 : Span 0 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 0 729
    Row314Shared32DirectPage0650.sector0_2187 sector729_2187 Row314Shared32DirectPage0959.sector1458_2187
private theorem sector486_729 : Span 486 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 486 729
    Row314Shared32DirectPage0266.sector486_2187 Row314Shared32DirectPage0709.sector1215_2187 Row314Shared32DirectPage0377.sector1944_2187
private theorem sector0_243 : Span 0 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 0 243
    sector0_729 Row314Shared32DirectPage0131.sector243_729 sector486_729
private theorem sector324_2187 : Span 324 2187 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 324 2187
    Row314Shared32DirectPage0286.sector324_6561 Row314Shared32DirectPage0804.sector2511_6561 Row314Shared32DirectPage0313.sector4698_6561
private theorem sector324_729 : Span 324 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 324 729
    sector324_2187 Row314Shared32DirectPage0222.sector1053_2187 Row314Shared32DirectPage0492.sector1782_2187
private theorem sector567_729 : Span 567 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 567 729
    Row314Shared32DirectPage0713.sector567_2187 Row314Shared32DirectPage0443.sector1296_2187 Row314Shared32DirectPage0908.sector2025_2187
private theorem sector81_243 : Span 81 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 81 243
    Row314Shared32DirectPage0282.sector81_729 sector324_729 sector567_729
private theorem sector162_729 : Span 162 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 162 729
    Row314Shared32DirectPage0738.sector162_2187 Row314Shared32DirectPage0393.sector891_2187 Row314Shared32DirectPage0831.sector1620_2187
private theorem sector648_729 : Span 648 729 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 648 729
    Row314Shared32DirectPage1002.sector648_2187 Row314Shared32DirectPage0750.sector1377_2187 Row314Shared32DirectPage0828.sector2106_2187
private theorem sector162_243 : Span 162 243 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 162 243
    sector162_729 Row314Shared32DirectPage0076.sector405_729 sector648_729
theorem sector0_81 : Span 0 81 :=
  Row314NativeProgressionSplit.join (P := fun n => Bought (val Row314Shared32DirectBook.source n)) 0 81
    sector0_243 sector81_243 sector162_243
#print axioms sector0_81
end CollatzConjecture.Row314Shared32DirectJoin00
